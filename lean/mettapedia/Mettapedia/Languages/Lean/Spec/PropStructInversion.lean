module

public import Mettapedia.Languages.Lean.Spec.InversionTransfer
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionFamily

/-!
# Conversion inversion for `Prop`-field structures and compositional `Iff.rec` elimination

This module builds on the generalized `PropStructTheory` engine of
`InertShapeInversion` and the `ConservativeRetraction` infrastructure of
`InversionTransfer` to establish:

1. **Compositional `Iff.rec` elimination (`HasIffRecElim.retraction`)**:
   For **any** `.v438` theory `t` extending a sub-theory `t⁻` solely by
   `Iff.rec`'s iota computation rule (with `Iff`, `Iff.intro`, `Iff.rec`
   installed and both `projections` and `eta` permitted on `Iff`), the
   syntax-directed translation `elimIffRec` mapping
   `Iff.rec.{u} ↦ fun (a b : Prop) (motive : Iff a b → Sort u) (h : ...) (s : Iff a b) => h (proj Iff 0 s) (proj Iff 1 s)`
   forms a `ConservativeRetraction t t⁻ U elimIffRec`.
   Consequently, sort inversion, product domain & codomain inversion, and
   `Sort` / `forallE` / constant-application disjointness transfer cleanly from
   `t⁻` to `t`, composing with any other families (`natSmall`, `largeNat`,
   `nonemptyNew`, standard axioms) without duplicating the shape model.
2. **Concrete positive controls**:
   - `iffSignature` (`Revision.signature Theory.empty iffRequest`, with both
     `projections = true` and `eta = true`, 0 equations) is a `PropStructTheory`.
   - `iffTheory` (`HistoryControls.admitted iffRequest`, definitionally equal to
     `admitted CanonicalGroupReplay.iffNew`, including `Iff.rec`'s real iota
     computation equation) satisfies full sort inversion, product domain &
     codomain inversion, and disjointness via `iffTheory_retraction`.
   - `andSignature` (`andDecl` with `projections = true` and `eta = true`,
     0 equations) is a `PropStructTheory`.
3. **Concrete negative control (`wrapProjTheory := admitted (wrap projecting)`)**:
   A `Type`-valued projection reduces `Wrap.mk.{2} (Sort 1) (Sort 0).0` to
   `Sort 0`, witnessing directly that `InertLE` `⊥`-erasure soundness fails as
   soon as a projecting structure has a non-`Prop` field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.PropStructInversion

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open Mettapedia.Languages.Lean.Spec.NatShapeLogRel
open Mettapedia.Languages.Lean.Spec.InertShapeInversion
open Mettapedia.Languages.Lean.Spec.InversionTransfer
open Revision (Theory Derives Grows)
open Revision.Controls (dataRecord)
open Revision.HistoryControls (admitted wrap projecting)
open Revision.Layout (Request data)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. Canonical `Iff` records, `iffRequest`, and `elimIffRec` -/

/-- Constructor record for `Iff.intro`. -/
def iffCtor : Constructor :=
  ⟨iffIntroName, [.sort .zero, .sort .zero],
    [⟨.forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 1), .zero, .nonrecursive⟩,
     ⟨.forallE (.bvar 1) (.bvar 3), .forallE (.bvar 1) (.bvar 3), .zero, .nonrecursive⟩],
    []⟩

/-- Canonical `.v438` request for `Iff` (`StdAxioms.iffDecl`) under `dataRecord`
(`large = true`, `projections = true`, `eta = true`). Definitionally equal to
`CanonicalGroupReplay.iffNew`. -/
def iffRequest : Request :=
  ⟨StdAxioms.iffDecl, false, some [dataRecord], data StdAxioms.iffDecl false,
    [(Recursors.declared dataRecord).record StdAxioms.iffDecl false 0]⟩

/-- The `Iff` inductive `ConstInfo` record. -/
def iffIndInfo : ConstInfo :=
  Block.typeInfo StdAxioms.iffDecl false
    (StdAxioms.iffDecl.types.head (by simp [StdAxioms.iffDecl]))

/-- The `Iff.intro` constructor `ConstInfo` record. -/
def iffIntroInfo : ConstInfo :=
  Block.ctorInfo StdAxioms.iffDecl false 0 iffCtor

/-- The `Iff.rec` recursor `ConstInfo` record under `dataRecord`. -/
def iffRecInfo : ConstInfo :=
  (Recursors.declared dataRecord).record StdAxioms.iffDecl false 0

/-- The `Iff.rec` iota computation equation under `dataRecord`. -/
def iffIotaEqn : Equation :=
  { (Recursors.declared dataRecord).equation StdAxioms.iffDecl 0 0 iffCtor with isUnsafe := false }

/-- The `Iff.rec` type template (with universe parameter `.param 0`). -/
def iffRecType : Expr := iffRecInfo.type

private theorem iffIndInfo_type_eq :
    iffIndInfo.type = .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)) := rfl

private theorem iffIntroInfo_type_eq :
    iffIntroInfo.type =
      .forallE (.sort .zero) (.forallE (.sort .zero)
        (.forallE (.forallE (.bvar 1) (.bvar 1))
          (.forallE (.forallE (.bvar 1) (.bvar 3))
            ((Expr.const iffName []).appN [.bvar 3, .bvar 2])))) := rfl

private theorem iffRecInfo_type_eq :
    iffRecInfo.type =
      .forallE (.sort .zero) (.forallE (.sort .zero)
        (.forallE (.forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort (.param 0)))
          (.forallE (.forallE (.forallE (.bvar 2) (.bvar 2))
            (.forallE (.forallE (.bvar 2) (.bvar 4))
              (.app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))))
            (.forallE ((Expr.const iffName []).appN [.bvar 3, .bvar 2])
              (.app (.bvar 2) (.bvar 0)))))) := rfl

private theorem iffIotaEqn_lhs_eq :
    iffIotaEqn.lhs =
      .lam (.sort .zero) (.lam (.sort .zero)
        (.lam (.forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort (.param 0)))
          (.lam (.forallE (.forallE (.bvar 2) (.bvar 2))
            (.forallE (.forallE (.bvar 2) (.bvar 4))
              (.app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))))
            (.lam (.forallE (.bvar 3) (.bvar 3)) (.lam (.forallE (.bvar 3) (.bvar 5))
              ((Expr.const (recName iffName) [.param 0]).appN
                [.bvar 5, .bvar 4, .bvar 3, .bvar 2,
                 (Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]])))))) := rfl

private theorem iffIotaEqn_rhs_eq :
    iffIotaEqn.rhs =
      .lam (.sort .zero) (.lam (.sort .zero)
        (.lam (.forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort (.param 0)))
          (.lam (.forallE (.forallE (.bvar 2) (.bvar 2))
            (.forallE (.forallE (.bvar 2) (.bvar 4))
              (.app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))))
            (.lam (.forallE (.bvar 3) (.bvar 3)) (.lam (.forallE (.bvar 3) (.bvar 5))
              (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))) := rfl

private theorem iffIotaEqn_type_eq :
    iffIotaEqn.type =
      .forallE (.sort .zero) (.forallE (.sort .zero)
        (.forallE (.forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort (.param 0)))
          (.forallE (.forallE (.forallE (.bvar 2) (.bvar 2))
            (.forallE (.forallE (.bvar 2) (.bvar 4))
              (.app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))))
            (.forallE (.forallE (.bvar 3) (.bvar 3)) (.forallE (.forallE (.bvar 3) (.bvar 5))
              (.app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]))))))) := rfl

private theorem iffIotaEqn_uvars_eq : iffIotaEqn.uvars = 1 := rfl

private theorem iffIotaEqn_lhs_wf : iffIotaEqn.lhs.LevelWF iffIotaEqn.uvars := by
  rw [iffIotaEqn_uvars_eq, iffIotaEqn_lhs_eq]
  simp [Expr.LevelWF, Expr.appN, VLevel.WF]

private theorem iffIotaEqn_rhs_wf : iffIotaEqn.rhs.LevelWF iffIotaEqn.uvars := by
  rw [iffIotaEqn_uvars_eq, iffIotaEqn_rhs_eq]
  simp [Expr.LevelWF, Expr.appN, VLevel.WF]

private theorem iffIotaEqn_type_wf : iffIotaEqn.type.LevelWF iffIotaEqn.uvars := by
  rw [iffIotaEqn_uvars_eq, iffIotaEqn_type_eq]
  simp [Expr.LevelWF, Expr.appN, VLevel.WF]

private theorem inst_liftN_succ (e x : Expr) {n k : Nat} (hk : k ≤ n) :
    (e.liftN (n + 1) 0).inst x k = e.liftN n 0 := by
  rw [← Expr.liftN_liftN_merge e n 1 0 k (Nat.zero_le k) (by omega), Expr.inst_lift_self]

/-- Explicit lambda implementation of `Iff.rec.{u}` using primitive projections
`.proj iffName 0` and `.proj iffName 1`. -/
def iffRecTerm (u : VLevel) : Expr :=
  let aTy : Expr := .sort .zero
  let bTy : Expr := .sort .zero
  let motiveTy : Expr := .forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort u)
  let mpTy : Expr := .forallE (.bvar 2) (.bvar 2)
  let mprTy : Expr := .forallE (.bvar 2) (.bvar 4)
  let hRet : Expr :=
    .app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0])
  let hTy : Expr := .forallE mpTy (.forallE mprTy hRet)
  let sTy : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
  let body : Expr :=
    .app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0))
  .lam aTy (.lam bTy (.lam motiveTy (.lam hTy (.lam sTy body))))

theorem iffRecTerm_closed (u : VLevel) : (iffRecTerm u).ClosedN 0 := by
  simp [iffRecTerm, Expr.ClosedN, Expr.appN]

theorem iffRecTerm_instL (u : VLevel) (ls : List VLevel) :
    (iffRecTerm u).instL ls = iffRecTerm (u.inst ls) := by
  simp [iffRecTerm, Expr.instL, VLevel.inst, Expr.appN]

theorem iffRecTerm_hasLooseBVar (u : VLevel) (d : Nat) :
    (iffRecTerm u).hasLooseBVar d = false := by
  simp [iffRecTerm, Expr.hasLooseBVar, Expr.appN]

/-- Syntax-directed translation eliminating `Iff.rec.{u}` in favor of `iffRecTerm u`,
leaving `Sort`, `forallE`, `Iff`, `Iff.intro`, and every other constant unchanged. -/
def elimIffRec : Expr → Expr
  | .const c [l] => if nameEqB c (recName iffName) then iffRecTerm l else .const c [l]
  | .const c ls => .const c ls
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .lit l => .lit l
  | .app f a => .app (elimIffRec f) (elimIffRec a)
  | .lam A b => .lam (elimIffRec A) (elimIffRec b)
  | .forallE A B => .forallE (elimIffRec A) (elimIffRec B)
  | .letE A v b => .letE (elimIffRec A) (elimIffRec v) (elimIffRec b)
  | .proj n i e => .proj n i (elimIffRec e)

theorem elimIffRec_const_ne {c : Name} (hne : c ≠ recName iffName) (ls : List VLevel) :
    elimIffRec (.const c ls) = .const c ls := by
  cases ls with
  | nil => rfl
  | cons l rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      have hf : nameEqB c (recName iffName) = false := by
        cases h : nameEqB c (recName iffName)
        · rfl
        · exact absurd (nameEqB_iff.mp h) hne
      simp [elimIffRec, hf]

theorem elimIffRec_iffRec (l : VLevel) :
    elimIffRec (.const (recName iffName) [l]) = iffRecTerm l := by
  simp [elimIffRec, nameEqB_iff.mpr rfl]

theorem elimIffRec_appN (f : Expr) (xs : List Expr) :
    elimIffRec (f.appN xs) = (elimIffRec f).appN (xs.map elimIffRec) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem elimIffRec_liftN (e : Expr) (n k : Nat) :
    elimIffRec (e.liftN n k) = (elimIffRec e).liftN n k := by
  induction e generalizing k with
  | bvar | sort | lit => rfl
  | const c ls =>
    cases ls with
    | nil => rfl
    | cons l rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        simp only [Expr.liftN, elimIffRec]
        split
        · exact ((iffRecTerm_closed l).liftN_eq (Nat.zero_le k)).symm
        · rfl
  | app _ _ ih1 ih2 => simp [Expr.liftN, elimIffRec, ih1, ih2]
  | lam _ _ ih1 ih2 => simp [Expr.liftN, elimIffRec, ih1, ih2]
  | forallE _ _ ih1 ih2 => simp [Expr.liftN, elimIffRec, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp [Expr.liftN, elimIffRec, ih1, ih2, ih3]
  | proj _ _ _ ih => simp [Expr.liftN, elimIffRec, ih]

theorem elimIffRec_lift (e : Expr) : elimIffRec e.lift = (elimIffRec e).lift :=
  elimIffRec_liftN e 1 0

theorem elimIffRec_inst (e a : Expr) (k : Nat) :
    elimIffRec (e.inst a k) = (elimIffRec e).inst (elimIffRec a) k := by
  induction e generalizing k with
  | bvar i =>
    simp only [Expr.inst, Expr.instVar, elimIffRec]
    split
    · rfl
    · split
      · exact elimIffRec_liftN a k 0
      · rfl
  | sort | lit => rfl
  | const c ls =>
    cases ls with
    | nil => rfl
    | cons l rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        simp only [Expr.inst, elimIffRec]
        split
        · exact ((iffRecTerm_closed l).inst_eq (Nat.zero_le k)).symm
        · rfl
  | app _ _ ih1 ih2 => simp [Expr.inst, elimIffRec, ih1, ih2]
  | lam _ _ ih1 ih2 => simp [Expr.inst, elimIffRec, ih1, ih2]
  | forallE _ _ ih1 ih2 => simp [Expr.inst, elimIffRec, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp [Expr.inst, elimIffRec, ih1, ih2, ih3]
  | proj _ _ _ ih => simp [Expr.inst, elimIffRec, ih]

theorem elimIffRec_instL (e : Expr) (ls : List VLevel) :
    elimIffRec (e.instL ls) = (elimIffRec e).instL ls := by
  induction e with
  | bvar | sort | lit => rfl
  | const c us =>
    cases us with
    | nil => rfl
    | cons l rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        simp only [Expr.instL, List.map_cons, List.map_nil, elimIffRec]
        split
        · exact (iffRecTerm_instL l ls).symm
        · rfl
  | app _ _ ih1 ih2 => simp [Expr.instL, elimIffRec, ih1, ih2]
  | lam _ _ ih1 ih2 => simp [Expr.instL, elimIffRec, ih1, ih2]
  | forallE _ _ ih1 ih2 => simp [Expr.instL, elimIffRec, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp [Expr.instL, elimIffRec, ih1, ih2, ih3]
  | proj _ _ _ ih => simp [Expr.instL, elimIffRec, ih]

theorem elimIffRec_hasLooseBVar (e : Expr) (d : Nat) :
    (elimIffRec e).hasLooseBVar d = e.hasLooseBVar d := by
  induction e generalizing d with
  | bvar | sort | lit => rfl
  | const c ls =>
    cases ls with
    | nil => rfl
    | cons l rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        simp only [elimIffRec]
        split
        · exact iffRecTerm_hasLooseBVar l d
        · rfl
  | app _ _ ih1 ih2 => simp [elimIffRec, Expr.hasLooseBVar, ih1, ih2]
  | lam _ _ ih1 ih2 => simp [elimIffRec, Expr.hasLooseBVar, ih1, ih2]
  | forallE _ _ ih1 ih2 => simp [elimIffRec, Expr.hasLooseBVar, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp [elimIffRec, Expr.hasLooseBVar, ih1, ih2, ih3]
  | proj _ _ _ ih => simp [elimIffRec, Expr.hasLooseBVar, ih]

theorem elimIffRec_getD (xs : List Expr) (k : Nat) :
    (xs.map elimIffRec).getD k (.sort .zero) = elimIffRec (xs.getD k (.sort .zero)) := by
  simp only [List.getD, List.getElem?_map]
  cases xs[k]? <;> rfl

theorem elimIffRec_projArgs (tn : Name) (params : List Expr) (k : Nat) (s : Expr) :
    (params ++ (List.range k).map fun j => Expr.proj tn j s).map elimIffRec =
      params.map elimIffRec ++ (List.range k).map fun j => Expr.proj tn j (elimIffRec s) := by
  simp [List.map_append, List.map_map, Function.comp_def, elimIffRec]

theorem elimIffRec_natLitToConstructor (n : Nat) :
    elimIffRec (natLitToConstructor n) = natLitToConstructor n := by
  cases n <;> rfl

theorem elimIffRec_eq_of_not_mentions {e : Expr}
    (h : e.mentions [recName iffName] = false) : elimIffRec e = e := by
  induction e with
  | bvar | sort | lit => rfl
  | const c ls =>
    have hne : c ≠ recName iffName := by
      intro heq
      subst heq
      simp [Expr.mentions, nameEqB_iff.mpr rfl] at h
    exact elimIffRec_const_ne hne ls
  | app _ _ ih1 ih2 =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at h
    simp [elimIffRec, ih1 h.1, ih2 h.2]
  | lam _ _ ih1 ih2 =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at h
    simp [elimIffRec, ih1 h.1, ih2 h.2]
  | forallE _ _ ih1 ih2 =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at h
    simp [elimIffRec, ih1 h.1, ih2 h.2]
  | letE _ _ _ ih1 ih2 ih3 =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at h
    simp [elimIffRec, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | proj _ _ _ ih => simp [elimIffRec, ih h]

theorem elimIffRec_iffRecType : elimIffRec iffRecType = iffRecType :=
  elimIffRec_eq_of_not_mentions (by decide)

/-! ## 2. Generic compositional criterion `HasIffRecElim` and `ConservativeRetraction` -/

/-- Compositional criterion for eliminating `Iff.rec`'s iota rule from any `.v438`
theory `t` onto the equation-reduced sub-theory `t⁻`:
`t` and `t⁻` share the same environment and feature permissions, have `Iff`
installed with `projections = true` and `eta = true`, and differ in equations
only by `iffIotaEqn` (while `t⁻`'s remaining equations do not mention `Iff.rec`). -/
structure HasIffRecElim (t tSub : Theory) : Prop where
  grows : Grows tSub t
  rev_t : t.revision = .v438
  rev_sub : tSub.revision = .v438
  same_env : t.env = tSub.env
  same_allow : ∀ feat n, t.allow feat n = tSub.allow feat n
  closed_t : EnvClosed t.visible t.equations
  closed_sub : EnvClosed tSub.visible tSub.equations
  no_delta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  const_types_no_iffRec : ∀ ⦃c ci⦄, t.visible.lookup c = some ci →
    elimIffRec ci.type = ci.type
  const_formed : ∀ ⦃c ci U ls⦄, t.visible.lookup c = some ci → constAllowed .safe ci →
    (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
    ∃ u, Derives t U .safe [] (ci.type.instL ls) (ci.type.instL ls) (.sort u)
  iff_proj : tSub.allow Features.projections iffName = true
  iff_eta : tSub.allow Features.eta iffName = true
  iff_ind : tSub.visible.lookup iffName = some iffIndInfo
  iff_intro : tSub.visible.lookup iffIntroName = some iffIntroInfo
  iff_rec : tSub.visible.lookup (recName iffName) = some iffRecInfo
  eqns_split : ∀ df, t.equations df → tSub.equations df ∨ df = iffIotaEqn
  sub_eqns_no_iffRec : ∀ df, tSub.equations df →
    elimIffRec df.lhs = df.lhs ∧ elimIffRec df.rhs = df.rhs ∧ elimIffRec df.type = df.type
  sub_eqns_products : ∀ ⦃df⦄, tSub.equations df → eqAllowed .safe df →
    ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      RevisionProducts.Parts t .safe U [] (df.lhs.instL ls) ∧
      RevisionProducts.Parts t .safe U [] (df.rhs.instL ls)
  sub_eqns_type_formed : ∀ ⦃df U ls⦄, tSub.equations df → eqAllowed .safe df →
    (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
    ∃ u, Derives t U .safe [] (df.type.instL ls) (df.type.instL ls) (.sort u)
  has_iff_eqn : t.equations iffIotaEqn

namespace HasIffRecElim

theorem same_visible {t tSub : Theory} (H : HasIffRecElim t tSub) :
    t.visible = tSub.visible := by
  simp only [Theory.visible, Revision.visible, H.rev_t, H.rev_sub, H.same_env]

theorem products {t tSub : Theory} (H : HasIffRecElim t tSub) :
    RevisionProducts.Signature t .safe where
  definition _ _ _ hit _ hval := by
    have hnone := H.no_delta hit
    rw [hval] at hnone; cases hnone
  equation df law hsafe U ls hwf hlen := by
    rcases H.eqns_split df law with hsub | rfl
    · exact H.sub_eqns_products hsub hsafe hwf hlen
    · constructor <;> intro _ _ h <;> cases h

/-! ### Helper derivations for `Iff` inside `tSub` (and `t`) -/

private theorem iff_const_typed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} :
    Derives tSub U .safe Γ (.const iffName []) (.const iffName [])
      (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) := by
  have h := Derives.constDF (t := tSub) (U := U) (safety := .safe) (Γ := Γ)
    H.iff_ind (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
  rw [iffIndInfo_type_eq] at h
  exact h

private theorem iffIntro_const_typed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} :
    Derives tSub U .safe Γ (.const iffIntroName []) (.const iffIntroName [])
      (.forallE (.sort .zero) (.forallE (.sort .zero)
        (.forallE (.forallE (.bvar 1) (.bvar 1))
          (.forallE (.forallE (.bvar 1) (.bvar 3))
            ((Expr.const iffName []).appN [.bvar 3, .bvar 2]))))) := by
  have h := Derives.constDF (t := tSub) (U := U) (safety := .safe) (Γ := Γ)
    H.iff_intro (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
  rw [iffIntroInfo_type_eq] at h
  exact h

private theorem iff_app_typed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {p p' q q' : Expr}
    (hp : Derives tSub U .safe Γ p p' (.sort .zero))
    (hq : Derives tSub U .safe Γ q q' (.sort .zero)) :
    Derives tSub U .safe Γ ((Expr.const iffName []).appN [p, q])
      ((Expr.const iffName []).appN [p', q']) (.sort .zero) := by
  have h1 : Derives tSub U .safe Γ (.app (.const iffName []) p) (.app (.const iffName []) p')
      (.forallE (.sort .zero) (.sort .zero)) := by
    simpa [Expr.inst] using Derives.appDF (H.iff_const_typed) hp
  simpa [Expr.appN, Expr.inst] using Derives.appDF h1 hq

private theorem arrow_prop_der {t : Theory} {U : Nat} {Γ : List LocalDecl} {A A' B B' : Expr}
    (hA : Derives t U .safe Γ A A' (.sort .zero))
    (hB : Derives t U .safe (.cdecl A :: Γ) B B' (.sort .zero)) :
    Derives t U .safe Γ (.forallE A B) (.forallE A' B') (.sort .zero) :=
  .defeqDF (.sortDF (l := .imax .zero .zero) (l' := .zero) ⟨trivial, trivial⟩ trivial VLevel.imax_zero)
    (.forallEDF hA hB)

private theorem iffIntro_app_typed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {p q mp mp' mpr mpr' : Expr}
    (hp : Derives tSub U .safe Γ p p (.sort .zero))
    (hq : Derives tSub U .safe Γ q q (.sort .zero))
    (hmp : Derives tSub U .safe Γ mp mp' (.forallE p q.lift))
    (hmpr : Derives tSub U .safe Γ mpr mpr' (.forallE q p.lift)) :
    Derives tSub U .safe Γ ((Expr.const iffIntroName []).appN [p, q, mp, mpr])
      ((Expr.const iffIntroName []).appN [p, q, mp', mpr'])
      ((Expr.const iffName []).appN [p, q]) := by
  have h1 := Derives.appDF (H.iffIntro_const_typed (U := U) (Γ := Γ)) hp
  have h2 := Derives.appDF h1 hq
  have h2' : Derives tSub U .safe Γ ((Expr.const iffIntroName []).appN [p, q])
      ((Expr.const iffIntroName []).appN [p, q])
      (.forallE (.forallE p q.lift)
        (.forallE (.forallE q.lift (p.liftN 2 0))
          ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0]))) := by
    simpa [Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
      Expr.liftN_liftN_merge, Expr.inst_lift_self, inst_liftN_succ p q (Nat.le_refl 2)] using h2
  have h3 := Derives.appDF h2' hmp
  have h3' : Derives tSub U .safe Γ ((Expr.const iffIntroName []).appN [p, q, mp])
      ((Expr.const iffIntroName []).appN [p, q, mp'])
      (.forallE (.forallE q p.lift)
        ((Expr.const iffName []).appN [p.lift, q.lift])) := by
    simpa [Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN,
      Expr.inst_lift_self, inst_liftN_succ p mp (Nat.le_refl 1), inst_liftN_succ q mp (Nat.le_refl 1)] using h3
  have h4 := Derives.appDF h3' hmpr
  simpa [Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.inst_lift_self] using h4

private theorem iff_proj0_typed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {p q s₁ s₂ : Expr}
    (hp : Derives tSub U .safe Γ p p (.sort .zero))
    (hq : Derives tSub U .safe Γ q q (.sort .zero))
    (hs : Derives tSub U .safe Γ s₁ s₂ ((Expr.const iffName []).appN [p, q])) :
    Derives tSub U .safe Γ (.proj iffName 0 s₁) (.proj iffName 0 s₂) (.forallE p q.lift) := by
  let ΔC : List Expr := [.sort .zero, .sort .zero,
    .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)]
  let BC : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
  have hI : tSub.visible.lookup iffName =
      some (.inductInfo iffName 0 (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)))
        2 0 0 [iffName] [iffIntroName] false false false) := H.iff_ind
  have hC : tSub.visible.lookup iffIntroName =
      some (.ctorInfo iffIntroName 0 (Expr.forallTel ΔC BC) iffName 0 2 2 false) := H.iff_intro
  have hSort : Derives tSub U .safe Γ ((Expr.const iffName []).appN [p, q])
      ((Expr.const iffName []).appN [p, q]) (.sort .zero) := H.iff_app_typed hp hq
  have hField : Derives tSub U .safe Γ (.forallE p q.lift) (.forallE p q.lift) (.sort .zero) :=
    arrow_prop_der hp (hq.weak H.closed_sub (.cdecl p))
  let r0 : Expr := Expr.forallTel ΔC BC
  let r1 : Expr := .forallE (.sort .zero)
    (.forallE (.forallE p.lift (.bvar 1))
      (.forallE (.forallE (.bvar 1) (p.liftN 3 0))
        ((Expr.const iffName []).appN [p.liftN 3 0, .bvar 2])))
  let r2 : Expr := .forallE (.forallE p q.lift)
    (.forallE (.forallE q.lift (p.liftN 2 0))
      ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0]))
  refine Derives.projLiteral (tn := iffName) (ΓT := [.sort .zero, .sort .zero])
    (ΔC := ΔC) (lT := .zero) (BC := BC) (ls := []) (params := [p, q]) (indices := [])
    (rTys := [r0, r1, r2])
    (stepDoms := [.sort .zero, .sort .zero])
    (stepBodies := [
      .forallE (.sort .zero) (.forallE (.forallE (.bvar 1) (.bvar 1))
        (.forallE (.forallE (.bvar 1) (.bvar 3)) ((Expr.const iffName []).appN [.bvar 3, .bvar 2]))),
      .forallE (.forallE p.lift (.bvar 1))
        (.forallE (.forallE (.bvar 1) (p.liftN 3 0))
          ((Expr.const iffName []).appN [p.liftN 3 0, .bvar 2]))])
    (finalBody := .forallE (.forallE q.lift (p.liftN 2 0))
      ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0]))
    (fieldLvl := .zero)
    H.iff_proj hI hC rfl rfl (by decide) rfl rfl rfl rfl (by intro _ hm; cases hm) (by decide)
    (by simpa [List.append_nil, VLevel.inst] using hSort)
    (by simpa [List.append_nil] using hs)
    rfl rfl rfl rfl ?_ ?_ ?_ rfl hField ?_
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · intro j
    match j with
    | ⟨0, _⟩ => simp [r1, Expr.inst, Expr.instVar, Expr.lift, Expr.appN]
    | ⟨1, _⟩ => simp [r2, Expr.inst, Expr.instVar, Expr.lift, Expr.appN,
        Expr.inst_lift_self, inst_liftN_succ p q (Nat.le_refl 2)]
  · intro j hge; omega
  · simp [Theory.fieldGuard, H.rev_sub, FieldGuard.Pointwise, VLevel.inst]

private theorem iff_proj1_typed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {p q s₁ s₂ : Expr}
    (hp : Derives tSub U .safe Γ p p (.sort .zero))
    (hq : Derives tSub U .safe Γ q q (.sort .zero))
    (hs : Derives tSub U .safe Γ s₁ s₂ ((Expr.const iffName []).appN [p, q])) :
    Derives tSub U .safe Γ (.proj iffName 1 s₁) (.proj iffName 1 s₂) (.forallE q p.lift) := by
  let ΔC : List Expr := [.sort .zero, .sort .zero,
    .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)]
  let BC : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
  have hI : tSub.visible.lookup iffName =
      some (.inductInfo iffName 0 (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)))
        2 0 0 [iffName] [iffIntroName] false false false) := H.iff_ind
  have hC : tSub.visible.lookup iffIntroName =
      some (.ctorInfo iffIntroName 0 (Expr.forallTel ΔC BC) iffName 0 2 2 false) := H.iff_intro
  have hSort : Derives tSub U .safe Γ ((Expr.const iffName []).appN [p, q])
      ((Expr.const iffName []).appN [p, q]) (.sort .zero) := H.iff_app_typed hp hq
  have hField : Derives tSub U .safe Γ (.forallE q p.lift) (.forallE q p.lift) (.sort .zero) :=
    arrow_prop_der hq (hp.weak H.closed_sub (.cdecl q))
  let r0 : Expr := Expr.forallTel ΔC BC
  let r1 : Expr := .forallE (.sort .zero)
    (.forallE (.forallE p.lift (.bvar 1))
      (.forallE (.forallE (.bvar 1) (p.liftN 3 0))
        ((Expr.const iffName []).appN [p.liftN 3 0, .bvar 2])))
  let r2 : Expr := .forallE (.forallE p q.lift)
    (.forallE (.forallE q.lift (p.liftN 2 0))
      ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0]))
  let r3 : Expr := .forallE (.forallE q p.lift)
    ((Expr.const iffName []).appN [p.lift, q.lift])
  refine Derives.projLiteral (tn := iffName) (ΓT := [.sort .zero, .sort .zero])
    (ΔC := ΔC) (lT := .zero) (BC := BC) (ls := []) (params := [p, q]) (indices := [])
    (rTys := [r0, r1, r2, r3])
    (stepDoms := [.sort .zero, .sort .zero, .forallE p q.lift])
    (stepBodies := [
      .forallE (.sort .zero) (.forallE (.forallE (.bvar 1) (.bvar 1))
        (.forallE (.forallE (.bvar 1) (.bvar 3)) ((Expr.const iffName []).appN [.bvar 3, .bvar 2]))),
      .forallE (.forallE p.lift (.bvar 1))
        (.forallE (.forallE (.bvar 1) (p.liftN 3 0))
          ((Expr.const iffName []).appN [p.liftN 3 0, .bvar 2])),
      .forallE (.forallE q.lift (p.liftN 2 0))
        ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0])])
    (finalBody := (Expr.const iffName []).appN [p.lift, q.lift])
    (fieldLvl := .zero)
    H.iff_proj hI hC rfl rfl (by decide) rfl rfl rfl rfl (by intro _ hm; cases hm) (by decide)
    (by simpa [List.append_nil, VLevel.inst] using hSort)
    (by simpa [List.append_nil] using hs)
    rfl rfl rfl rfl ?_ ?_ ?_ rfl hField ?_
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · intro j
    match j with
    | ⟨0, _⟩ => simp [r1, Expr.inst, Expr.instVar, Expr.lift, Expr.appN]
    | ⟨1, _⟩ => simp [r2, Expr.inst, Expr.instVar, Expr.lift, Expr.appN,
        Expr.inst_lift_self, inst_liftN_succ p q (Nat.le_refl 2)]
    | ⟨2, _⟩ => simp [r3, Expr.inst, Expr.lift, Expr.appN,
        Expr.inst_lift_self, inst_liftN_succ p _ (Nat.le_refl 1), inst_liftN_succ q _ (Nat.le_refl 1)]
  · rintro ⟨j, hj⟩ hge _ _
    match j with
    | 0 | 1 => simp at hge
    | 2 => exact arrow_prop_der hp (hq.weak H.closed_sub (.cdecl p))
  · simp [Theory.fieldGuard, H.rev_sub, FieldGuard.Pointwise, VLevel.inst]

private theorem iff_projBeta0 {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {p q mp mpr : Expr}
    (hp : Derives tSub U .safe Γ p p (.sort .zero))
    (hq : Derives tSub U .safe Γ q q (.sort .zero))
    (hmp : Derives tSub U .safe Γ mp mp (.forallE p q.lift))
    (hmpr : Derives tSub U .safe Γ mpr mpr (.forallE q p.lift)) :
    Derives tSub U .safe Γ
      (.proj iffName 0 ((Expr.const iffIntroName []).appN [p, q, mp, mpr]))
      mp (.forallE p q.lift) := by
  let ΔC : List Expr := [.sort .zero, .sort .zero,
    .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)]
  let BC : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
  let args : List Expr := [p, q, mp, mpr]
  let a0 : Expr := Expr.forallTel ΔC BC
  let a1 : Expr := .forallE (.sort .zero)
    (.forallE (.forallE p.lift (.bvar 1))
      (.forallE (.forallE (.bvar 1) (p.liftN 3 0))
        ((Expr.const iffName []).appN [p.liftN 3 0, .bvar 2])))
  let a2 : Expr := .forallE (.forallE p q.lift)
    (.forallE (.forallE q.lift (p.liftN 2 0))
      ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0]))
  let a3 : Expr := .forallE (.forallE q p.lift)
    ((Expr.const iffName []).appN [p.lift, q.lift])
  let a4 : Expr := (Expr.const iffName []).appN [p, q]
  refine Derives.projBeta (tn := iffName) (ΔC := ΔC) (BC := BC) (ls := []) (args := args)
    (aTys := [a0, a1, a2, a3, a4])
    (aDoms := [.sort .zero, .sort .zero, .forallE p q.lift, .forallE q p.lift])
    (aBodies := [
      .forallE (.sort .zero) (.forallE (.forallE (.bvar 1) (.bvar 1))
        (.forallE (.forallE (.bvar 1) (.bvar 3)) ((Expr.const iffName []).appN [.bvar 3, .bvar 2]))),
      .forallE (.forallE p.lift (.bvar 1))
        (.forallE (.forallE (.bvar 1) (p.liftN 3 0))
          ((Expr.const iffName []).appN [p.liftN 3 0, .bvar 2])),
      .forallE (.forallE q.lift (p.liftN 2 0))
        ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0]),
      (Expr.const iffName []).appN [p.lift, q.lift]])
    H.iff_proj H.iff_ind H.iff_intro rfl rfl (by decide) rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
    (H.iff_proj0_typed hp hq (H.iffIntro_app_typed hp hq hmp hmpr)) hmp
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  · intro j
    match j with
    | ⟨0, _⟩ => simp [a1, args, Expr.inst, Expr.instVar, Expr.lift, Expr.appN]
    | ⟨1, _⟩ => simp [a2, args, Expr.inst, Expr.instVar, Expr.lift, Expr.appN,
        Expr.inst_lift_self, inst_liftN_succ p q (Nat.le_refl 2)]
    | ⟨2, _⟩ => simp [a3, args, Expr.inst, Expr.lift, Expr.appN,
        Expr.inst_lift_self, inst_liftN_succ p mp (Nat.le_refl 1), inst_liftN_succ q mp (Nat.le_refl 1)]
    | ⟨3, _⟩ => simp [a4, args, Expr.inst, Expr.lift, Expr.appN, Expr.inst_lift_self]
  · intro j
    match j with
    | ⟨0, _⟩ => exact hp
    | ⟨1, _⟩ => exact hq
    | ⟨2, _⟩ => exact hmp
    | ⟨3, _⟩ => exact hmpr

private theorem iff_projBeta1 {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {p q mp mpr : Expr}
    (hp : Derives tSub U .safe Γ p p (.sort .zero))
    (hq : Derives tSub U .safe Γ q q (.sort .zero))
    (hmp : Derives tSub U .safe Γ mp mp (.forallE p q.lift))
    (hmpr : Derives tSub U .safe Γ mpr mpr (.forallE q p.lift)) :
    Derives tSub U .safe Γ
      (.proj iffName 1 ((Expr.const iffIntroName []).appN [p, q, mp, mpr]))
      mpr (.forallE q p.lift) := by
  let ΔC : List Expr := [.sort .zero, .sort .zero,
    .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)]
  let BC : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
  let args : List Expr := [p, q, mp, mpr]
  let a0 : Expr := Expr.forallTel ΔC BC
  let a1 : Expr := .forallE (.sort .zero)
    (.forallE (.forallE p.lift (.bvar 1))
      (.forallE (.forallE (.bvar 1) (p.liftN 3 0))
        ((Expr.const iffName []).appN [p.liftN 3 0, .bvar 2])))
  let a2 : Expr := .forallE (.forallE p q.lift)
    (.forallE (.forallE q.lift (p.liftN 2 0))
      ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0]))
  let a3 : Expr := .forallE (.forallE q p.lift)
    ((Expr.const iffName []).appN [p.lift, q.lift])
  let a4 : Expr := (Expr.const iffName []).appN [p, q]
  refine Derives.projBeta (tn := iffName) (ΔC := ΔC) (BC := BC) (ls := []) (args := args)
    (aTys := [a0, a1, a2, a3, a4])
    (aDoms := [.sort .zero, .sort .zero, .forallE p q.lift, .forallE q p.lift])
    (aBodies := [
      .forallE (.sort .zero) (.forallE (.forallE (.bvar 1) (.bvar 1))
        (.forallE (.forallE (.bvar 1) (.bvar 3)) ((Expr.const iffName []).appN [.bvar 3, .bvar 2]))),
      .forallE (.forallE p.lift (.bvar 1))
        (.forallE (.forallE (.bvar 1) (p.liftN 3 0))
          ((Expr.const iffName []).appN [p.liftN 3 0, .bvar 2])),
      .forallE (.forallE q.lift (p.liftN 2 0))
        ((Expr.const iffName []).appN [p.liftN 2 0, q.liftN 2 0]),
      (Expr.const iffName []).appN [p.lift, q.lift]])
    H.iff_proj H.iff_ind H.iff_intro rfl rfl (by decide) rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
    (H.iff_proj1_typed hp hq (H.iffIntro_app_typed hp hq hmp hmpr)) hmpr
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  · intro j
    match j with
    | ⟨0, _⟩ => simp [a1, args, Expr.inst, Expr.instVar, Expr.lift, Expr.appN]
    | ⟨1, _⟩ => simp [a2, args, Expr.inst, Expr.instVar, Expr.lift, Expr.appN,
        Expr.inst_lift_self, inst_liftN_succ p q (Nat.le_refl 2)]
    | ⟨2, _⟩ => simp [a3, args, Expr.inst, Expr.lift, Expr.appN,
        Expr.inst_lift_self, inst_liftN_succ p mp (Nat.le_refl 1), inst_liftN_succ q mp (Nat.le_refl 1)]
    | ⟨3, _⟩ => simp [a4, args, Expr.inst, Expr.lift, Expr.appN, Expr.inst_lift_self]
  · intro j
    match j with
    | ⟨0, _⟩ => exact hp
    | ⟨1, _⟩ => exact hq
    | ⟨2, _⟩ => exact hmp
    | ⟨3, _⟩ => exact hmpr

private theorem iff_structEta {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {p q s : Expr}
    (hp : Derives tSub U .safe Γ p p (.sort .zero))
    (hq : Derives tSub U .safe Γ q q (.sort .zero))
    (hs : Derives tSub U .safe Γ s s ((Expr.const iffName []).appN [p, q])) :
    Derives tSub U .safe Γ s
      ((Expr.const iffIntroName []).appN [p, q, .proj iffName 0 s, .proj iffName 1 s])
      ((Expr.const iffName []).appN [p, q]) := by
  let ΔC : List Expr := [.sort .zero, .sort .zero,
    .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)]
  let BC : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
  have hp0 := H.iff_proj0_typed hp hq hs
  have hp1 := H.iff_proj1_typed hp hq hs
  exact Derives.structEta (tn := iffName) (ΔC := ΔC) (BC := BC) (ls := []) (params := [p, q])
    H.iff_eta H.iff_ind H.iff_intro rfl rfl rfl hs (H.iffIntro_app_typed hp hq hp0 hp1)

private theorem iffRecTerm_congr {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {l₁ l₂ : VLevel}
    (hl₁ : l₁.WF U) (hl₂ : l₂.WF U) (heq : l₁ ≈ l₂) :
    Derives tSub U .safe Γ (iffRecTerm l₁) (iffRecTerm l₂) (iffRecType.instL [l₁]) := by
  let aTy : Expr := .sort .zero
  let bTy : Expr := .sort .zero
  let motiveTy (l : VLevel) : Expr := .forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort l)
  let mpTy : Expr := .forallE (.bvar 2) (.bvar 2)
  let mprTy : Expr := .forallE (.bvar 2) (.bvar 4)
  let hRet : Expr :=
    .app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0])
  let hTy : Expr := .forallE mpTy (.forallE mprTy hRet)
  let sTy : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
  let Γ₁ := LocalDecl.cdecl aTy :: Γ
  let Γ₂ := LocalDecl.cdecl bTy :: Γ₁
  let Γ₃ := LocalDecl.cdecl (motiveTy l₁) :: Γ₂
  let Γ₄ := LocalDecl.cdecl hTy :: Γ₃
  let Γ₅ := LocalDecl.cdecl sTy :: Γ₄
  have ha0 : Derives tSub U .safe Γ aTy aTy (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  have hb0 : Derives tSub U .safe Γ₁ bTy bTy (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  have hmotive : Derives tSub U .safe Γ₂ (motiveTy l₁) (motiveTy l₂)
      (.sort (.imax .zero (.succ l₁))) := by
    have ha₂ : Derives tSub U .safe Γ₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₂) (.succ .zeroC))
    have hb₂ : Derives tSub U .safe Γ₂ (.bvar 0) (.bvar 0) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₂) .zeroC)
    exact .forallEDF (H.iff_app_typed ha₂ hb₂) (.sortDF hl₁ hl₂ heq)
  have hhTy : Derives tSub U .safe Γ₃ hTy hTy (.sort (.imax .zero (.imax .zero l₁))) := by
    have ha₃ : Derives tSub U .safe Γ₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₃) (.succ (.succ .zeroC)))
    have hb₃ : Derives tSub U .safe Γ₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₃) (.succ .zeroC))
    have hmpTy : Derives tSub U .safe Γ₃ mpTy mpTy (.sort .zero) :=
      arrow_prop_der ha₃ (by simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl (.bvar 2)))
    let Γ₃mp := LocalDecl.cdecl mpTy :: Γ₃
    have ha₃' : Derives tSub U .safe Γ₃mp (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₃.weak H.closed_sub (.cdecl mpTy)
    have hb₃' : Derives tSub U .safe Γ₃mp (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl mpTy)
    have hmprTy : Derives tSub U .safe Γ₃mp mprTy mprTy (.sort .zero) :=
      arrow_prop_der hb₃' (by simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl (.bvar 2)))
    let Γ₃mpr := LocalDecl.cdecl mprTy :: Γ₃mp
    have ha₄ : Derives tSub U .safe Γ₃mpr (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl mprTy)
    have hb₄ : Derives tSub U .safe Γ₃mpr (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₃'.weak H.closed_sub (.cdecl mprTy)
    have hm₄ : Derives tSub U .safe Γ₃mpr (.bvar 2) (.bvar 2)
        (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l₁)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ (.succ .zeroC)))
    have hmp₄ : Derives tSub U .safe Γ₃mpr (.bvar 1) (.bvar 1) (.forallE (.bvar 4) (Expr.bvar 3).lift) := by
      simpa [mpTy, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ .zeroC))
    have hmpr₄ : Derives tSub U .safe Γ₃mpr (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 4).lift) := by
      simpa [mprTy, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) .zeroC)
    have hret : Derives tSub U .safe Γ₃mpr hRet hRet (.sort l₁) := by
      simpa [hRet, Expr.inst] using Derives.appDF hm₄ (H.iffIntro_app_typed ha₄ hb₄ hmp₄ hmpr₄)
    exact .forallEDF hmpTy (.forallEDF hmprTy hret)
  have hsTy : Derives tSub U .safe Γ₄ sTy sTy (.sort .zero) := by
    have ha₄ : Derives tSub U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₄) (.succ (.succ (.succ .zeroC))))
    have hb₄ : Derives tSub U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₄) (.succ (.succ .zeroC)))
    exact H.iff_app_typed ha₄ hb₄
  have hbody : Derives tSub U .safe Γ₅
      (.app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0)))
      (.app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0)))
      (.app (.bvar 2) (.bvar 0)) := by
    have ha₅ : Derives tSub U .safe Γ₅ (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₅) (.succ (.succ (.succ (.succ .zeroC)))))
    have hb₅ : Derives tSub U .safe Γ₅ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₅) (.succ (.succ (.succ .zeroC))))
    have hm₅ : Derives tSub U .safe Γ₅ (.bvar 2) (.bvar 2)
        (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l₁)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₅) (.succ (.succ .zeroC)))
    have hh₅ : Derives tSub U .safe Γ₅ (.bvar 1) (.bvar 1)
        (.forallE (.forallE (.bvar 4) (.bvar 4))
          (.forallE (.forallE (.bvar 4) (.bvar 6))
            (.app (.bvar 4) ((Expr.const iffIntroName []).appN [.bvar 6, .bvar 5, .bvar 1, .bvar 0])))) := by
      simpa [hTy, mpTy, mprTy, hRet, Expr.lift, Expr.liftN, Expr.appN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₅) (.succ .zeroC))
    have hs₅ : Derives tSub U .safe Γ₅ (.bvar 0) (.bvar 0)
        ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) := by
      simpa [sTy, Expr.lift, Expr.liftN, Expr.appN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₅) .zeroC)
    have hp0 : Derives tSub U .safe Γ₅ (.proj iffName 0 (.bvar 0)) (.proj iffName 0 (.bvar 0))
        (.forallE (.bvar 4) (.bvar 4)) := by
      simpa [Expr.lift, Expr.liftN] using H.iff_proj0_typed ha₅ hb₅ hs₅
    have hp1 : Derives tSub U .safe Γ₅ (.proj iffName 1 (.bvar 0)) (.proj iffName 1 (.bvar 0))
        (.forallE (.bvar 3) (.bvar 5)) := by
      simpa [Expr.lift, Expr.liftN] using H.iff_proj1_typed ha₅ hb₅ hs₅
    have happ1 := Derives.appDF hh₅ hp0
    have happ1' : Derives tSub U .safe Γ₅ (.app (.bvar 1) (.proj iffName 0 (.bvar 0)))
        (.app (.bvar 1) (.proj iffName 0 (.bvar 0)))
        (.forallE (.forallE (.bvar 3) (.bvar 5))
          (.app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, (Expr.proj iffName 0 (.bvar 0)).lift, .bvar 0]))) := by
      simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using happ1
    have happ2 := Derives.appDF happ1' hp1
    have happ2' : Derives tSub U .safe Γ₅
        (.app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0)))
        (.app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0)))
        (.app (.bvar 2) ((Expr.const iffIntroName []).appN
          [.bvar 4, .bvar 3, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])) := by
      simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN, Expr.inst_lift_self] using happ2
    have heta := H.iff_structEta ha₅ hb₅ hs₅
    have hm_eq : Derives tSub U .safe Γ₅ (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 2) ((Expr.const iffIntroName []).appN
          [.bvar 4, .bvar 3, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])) (.sort l₁) := by
      simpa [Expr.inst] using Derives.appDF hm₅ heta
    exact Derives.defeqDF hm_eq.symm happ2'
  have hlam := Derives.lamDF ha0 (Derives.lamDF hb0 (Derives.lamDF hmotive
    (Derives.lamDF hhTy (Derives.lamDF hsTy hbody))))
  simpa [iffRecTerm, iffRecType, iffRecInfo_type_eq, Expr.appN,
    Expr.instL, VLevel.inst, aTy, bTy, motiveTy, mpTy, mprTy, hRet, hTy, sTy] using hlam

private theorem iffIota_in_sub {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    Derives tSub U .safe Γ
      (elimIffRec (iffIotaEqn.lhs.instL [l]))
      (elimIffRec (iffIotaEqn.rhs.instL [l]))
      (elimIffRec (iffIotaEqn.type.instL [l])) := by
  let aTy : Expr := .sort .zero
  let bTy : Expr := .sort .zero
  let motiveTy : Expr := .forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort l)
  let mpTy : Expr := .forallE (.bvar 2) (.bvar 2)
  let mprTy : Expr := .forallE (.bvar 2) (.bvar 4)
  let hRet : Expr :=
    .app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0])
  let hTy : Expr := .forallE mpTy (.forallE mprTy hRet)
  let mpFieldTy : Expr := .forallE (.bvar 3) (.bvar 3)
  let mprFieldTy : Expr := .forallE (.bvar 3) (.bvar 5)
  let Γ₁ := LocalDecl.cdecl aTy :: Γ
  let Γ₂ := LocalDecl.cdecl bTy :: Γ₁
  let Γ₃ := LocalDecl.cdecl motiveTy :: Γ₂
  let Γ₄ := LocalDecl.cdecl hTy :: Γ₃
  let Γ₅ := LocalDecl.cdecl mpFieldTy :: Γ₄
  let Γ₆ := LocalDecl.cdecl mprFieldTy :: Γ₅
  have ha0 : Derives tSub U .safe Γ aTy aTy (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  have hb0 : Derives tSub U .safe Γ₁ bTy bTy (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  have ha₂ : Derives tSub U .safe Γ₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
    simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
      (Γ := Γ₂) (.succ .zeroC))
  have hb₂ : Derives tSub U .safe Γ₂ (.bvar 0) (.bvar 0) (.sort .zero) := by
    simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
      (Γ := Γ₂) .zeroC)
  have hmotive : Derives tSub U .safe Γ₂ motiveTy motiveTy (.sort (.imax .zero (.succ l))) :=
    .forallEDF (H.iff_app_typed ha₂ hb₂) (.sortDF hl hl rfl)
  have hhTy : Derives tSub U .safe Γ₃ hTy hTy (.sort (.imax .zero (.imax .zero l))) := by
    have ha₃ : Derives tSub U .safe Γ₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₂.weak H.closed_sub (.cdecl motiveTy)
    have hb₃ : Derives tSub U .safe Γ₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₂.weak H.closed_sub (.cdecl motiveTy)
    have hmpTy : Derives tSub U .safe Γ₃ mpTy mpTy (.sort .zero) :=
      arrow_prop_der ha₃ (by simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl (.bvar 2)))
    let Γ₃mp := LocalDecl.cdecl mpTy :: Γ₃
    have ha₃' : Derives tSub U .safe Γ₃mp (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₃.weak H.closed_sub (.cdecl mpTy)
    have hb₃' : Derives tSub U .safe Γ₃mp (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl mpTy)
    have hmprTy : Derives tSub U .safe Γ₃mp mprTy mprTy (.sort .zero) :=
      arrow_prop_der hb₃' (by simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl (.bvar 2)))
    let Γ₃mpr := LocalDecl.cdecl mprTy :: Γ₃mp
    have ha₄ : Derives tSub U .safe Γ₃mpr (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl mprTy)
    have hb₄ : Derives tSub U .safe Γ₃mpr (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₃'.weak H.closed_sub (.cdecl mprTy)
    have hm₄ : Derives tSub U .safe Γ₃mpr (.bvar 2) (.bvar 2)
        (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ (.succ .zeroC)))
    have hmp₄ : Derives tSub U .safe Γ₃mpr (.bvar 1) (.bvar 1) (.forallE (.bvar 4) (Expr.bvar 3).lift) := by
      simpa [mpTy, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ .zeroC))
    have hmpr₄ : Derives tSub U .safe Γ₃mpr (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 4).lift) := by
      simpa [mprTy, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) .zeroC)
    have hret : Derives tSub U .safe Γ₃mpr hRet hRet (.sort l) := by
      simpa [hRet, Expr.inst] using Derives.appDF hm₄ (H.iffIntro_app_typed ha₄ hb₄ hmp₄ hmpr₄)
    exact .forallEDF hmpTy (.forallEDF hmprTy hret)
  have hmpF : Derives tSub U .safe Γ₄ mpFieldTy mpFieldTy (.sort .zero) := by
    have ha₄ : Derives tSub U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₄) (.succ (.succ (.succ .zeroC))))
    have hb₄ : Derives tSub U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₄) (.succ (.succ .zeroC)))
    exact arrow_prop_der ha₄ (by simpa [Expr.lift, Expr.liftN] using hb₄.weak H.closed_sub (.cdecl (.bvar 3)))
  have hmprF : Derives tSub U .safe Γ₅ mprFieldTy mprFieldTy (.sort .zero) := by
    have ha₅ : Derives tSub U .safe Γ₅ (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₅) (.succ (.succ (.succ (.succ .zeroC)))))
    have hb₅ : Derives tSub U .safe Γ₅ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₅) (.succ (.succ (.succ .zeroC))))
    exact arrow_prop_der hb₅ (by simpa [Expr.lift, Expr.liftN] using ha₅.weak H.closed_sub (.cdecl (.bvar 3)))
  -- Inside Γ₆: [mpr=0, mp=1, h=2, motive=3, b=4, a=5]
  have hbody : Derives tSub U .safe Γ₆
      ((iffRecTerm l).appN [.bvar 5, .bvar 4, .bvar 3, .bvar 2,
        (Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]])
      (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
      (.app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0])) := by
    have ha₆ : Derives tSub U .safe Γ₆ (.bvar 5) (.bvar 5) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₆) (.succ (.succ (.succ (.succ (.succ .zeroC))))))
    have hb₆ : Derives tSub U .safe Γ₆ (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₆) (.succ (.succ (.succ (.succ .zeroC)))))
    have hm₆ : Derives tSub U .safe Γ₆ (.bvar 3) (.bvar 3)
        (.forallE ((Expr.const iffName []).appN [.bvar 5, .bvar 4]) (.sort l)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) (.succ (.succ (.succ .zeroC))))
    have hh₆ : Derives tSub U .safe Γ₆ (.bvar 2) (.bvar 2)
        (.forallE (.forallE (.bvar 5) (.bvar 5))
          (.forallE (.forallE (.bvar 5) (.bvar 7))
            (.app (.bvar 5) ((Expr.const iffIntroName []).appN [.bvar 7, .bvar 6, .bvar 1, .bvar 0])))) := by
      simpa [hTy, mpTy, mprTy, hRet, Expr.lift, Expr.liftN, Expr.appN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) (.succ (.succ .zeroC)))
    have hmp₆ : Derives tSub U .safe Γ₆ (.bvar 1) (.bvar 1) (.forallE (.bvar 5) (.bvar 5)) := by
      simpa [mpFieldTy, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) (.succ .zeroC))
    have hmpr₆ : Derives tSub U .safe Γ₆ (.bvar 0) (.bvar 0) (.forallE (.bvar 4) (.bvar 6)) := by
      simpa [mprFieldTy, Expr.lift, Expr.liftN] using
        (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) .zeroC)
    let ctorApp : Expr := (Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]
    have hctor : Derives tSub U .safe Γ₆ ctorApp ctorApp ((Expr.const iffName []).appN [.bvar 5, .bvar 4]) :=
      H.iffIntro_app_typed ha₆ hb₆ (by simpa [Expr.lift, Expr.liftN] using hmp₆)
        (by simpa [Expr.lift, Expr.liftN] using hmpr₆)
    -- Step 1: 5-step beta reduction of `(iffRecTerm l).appN [a, b, motive, h, ctorApp]`
    let body5 : Expr := .app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0))
    let body4 : Expr := .lam ((Expr.const iffName []).appN [.bvar 3, .bvar 2]) body5
    let body3 : Expr := .lam hTy body4
    let body2 : Expr := .lam motiveTy body3
    let body1 : Expr := .lam bTy body2
    have hlam5 : Derives tSub U .safe
        (.cdecl ((Expr.const iffName []).appN [.bvar 3, .bvar 2]) ::
         .cdecl hTy :: .cdecl motiveTy :: .cdecl bTy :: .cdecl aTy :: Γ₆)
        body5 body5 (.app (.bvar 2) (.bvar 0)) := by
      let G₁ := LocalDecl.cdecl aTy :: Γ₆
      let G₂ := LocalDecl.cdecl bTy :: G₁
      let G₃ := LocalDecl.cdecl motiveTy :: G₂
      let G₄ := LocalDecl.cdecl hTy :: G₃
      let G₅ := LocalDecl.cdecl ((Expr.const iffName []).appN [.bvar 3, .bvar 2]) :: G₄
      have ha' : Derives tSub U .safe G₅ (.bvar 4) (.bvar 4) (.sort .zero) := by
        simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
          (Γ := G₅) (.succ (.succ (.succ (.succ .zeroC)))))
      have hb' : Derives tSub U .safe G₅ (.bvar 3) (.bvar 3) (.sort .zero) := by
        simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
          (Γ := G₅) (.succ (.succ (.succ .zeroC))))
      have hm' : Derives tSub U .safe G₅ (.bvar 2) (.bvar 2)
          (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
        simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
          (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := G₅) (.succ (.succ .zeroC)))
      have hh' : Derives tSub U .safe G₅ (.bvar 1) (.bvar 1)
          (.forallE (.forallE (.bvar 4) (.bvar 4))
            (.forallE (.forallE (.bvar 4) (.bvar 6))
              (.app (.bvar 4) ((Expr.const iffIntroName []).appN [.bvar 6, .bvar 5, .bvar 1, .bvar 0])))) := by
        simpa [hTy, mpTy, mprTy, hRet, Expr.lift, Expr.liftN, Expr.appN] using
          (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := G₅) (.succ .zeroC))
      have hs' : Derives tSub U .safe G₅ (.bvar 0) (.bvar 0)
          ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) := by
        simpa [Expr.lift, Expr.liftN, Expr.appN] using
          (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := G₅) .zeroC)
      have hp0' : Derives tSub U .safe G₅ (.proj iffName 0 (.bvar 0)) (.proj iffName 0 (.bvar 0))
          (.forallE (.bvar 4) (.bvar 4)) := by simpa [Expr.lift, Expr.liftN] using H.iff_proj0_typed ha' hb' hs'
      have hp1' : Derives tSub U .safe G₅ (.proj iffName 1 (.bvar 0)) (.proj iffName 1 (.bvar 0))
          (.forallE (.bvar 3) (.bvar 5)) := by simpa [Expr.lift, Expr.liftN] using H.iff_proj1_typed ha' hb' hs'
      have hap1 : Derives tSub U .safe G₅ (.app (.bvar 1) (.proj iffName 0 (.bvar 0)))
          (.app (.bvar 1) (.proj iffName 0 (.bvar 0)))
          (.forallE (.forallE (.bvar 3) (.bvar 5))
            (.app (.bvar 3) ((Expr.const iffIntroName []).appN
              [.bvar 5, .bvar 4, (Expr.proj iffName 0 (.bvar 0)).lift, .bvar 0]))) := by
        simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using Derives.appDF hh' hp0'
      have hap2 : Derives tSub U .safe G₅ body5 body5
          (.app (.bvar 2) ((Expr.const iffIntroName []).appN
            [.bvar 4, .bvar 3, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])) := by
        simpa [body5, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN, Expr.inst_lift_self] using
          Derives.appDF hap1 hp1'
      have hm_eq : Derives tSub U .safe G₅ (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 2) ((Expr.const iffIntroName []).appN
            [.bvar 4, .bvar 3, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])) (.sort l) := by
        simpa [Expr.inst] using Derives.appDF hm' (H.iff_structEta ha' hb' hs')
      exact Derives.defeqDF hm_eq.symm hap2
    have hsTy' : Derives tSub U .safe (.cdecl hTy :: .cdecl motiveTy :: .cdecl bTy :: .cdecl aTy :: Γ₆)
        ((Expr.const iffName []).appN [.bvar 3, .bvar 2])
        ((Expr.const iffName []).appN [.bvar 3, .bvar 2]) (.sort .zero) := by
      have ha' : Derives tSub U .safe (.cdecl hTy :: .cdecl motiveTy :: .cdecl bTy :: .cdecl aTy :: Γ₆)
          (.bvar 3) (.bvar 3) (.sort .zero) := by
        simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
          (Γ := .cdecl hTy :: .cdecl motiveTy :: .cdecl bTy :: .cdecl aTy :: Γ₆) (.succ (.succ (.succ .zeroC))))
      have hb' : Derives tSub U .safe (.cdecl hTy :: .cdecl motiveTy :: .cdecl bTy :: .cdecl aTy :: Γ₆)
          (.bvar 2) (.bvar 2) (.sort .zero) := by
        simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
          (Γ := .cdecl hTy :: .cdecl motiveTy :: .cdecl bTy :: .cdecl aTy :: Γ₆) (.succ (.succ .zeroC)))
      exact H.iff_app_typed ha' hb'
    have hhTy' : Derives tSub U .safe (.cdecl motiveTy :: .cdecl bTy :: .cdecl aTy :: Γ₆)
        hTy hTy (.sort (.imax .zero (.imax .zero l))) := by
      let G₃ := LocalDecl.cdecl motiveTy :: LocalDecl.cdecl bTy :: LocalDecl.cdecl aTy :: Γ₆
      have ha₃ : Derives tSub U .safe G₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
        simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
          (Γ := G₃) (.succ (.succ .zeroC)))
      have hb₃ : Derives tSub U .safe G₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
        simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
          (Γ := G₃) (.succ .zeroC))
      have hmpTy : Derives tSub U .safe G₃ mpTy mpTy (.sort .zero) :=
        arrow_prop_der ha₃ (by simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl (.bvar 2)))
      let G₃mp := LocalDecl.cdecl mpTy :: G₃
      have ha₃' : Derives tSub U .safe G₃mp (.bvar 3) (.bvar 3) (.sort .zero) := by
        simpa [Expr.lift, Expr.liftN] using ha₃.weak H.closed_sub (.cdecl mpTy)
      have hb₃' : Derives tSub U .safe G₃mp (.bvar 2) (.bvar 2) (.sort .zero) := by
        simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl mpTy)
      have hmprTy : Derives tSub U .safe G₃mp mprTy mprTy (.sort .zero) :=
        arrow_prop_der hb₃' (by simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl (.bvar 2)))
      let G₃mpr := LocalDecl.cdecl mprTy :: G₃mp
      have ha₄ : Derives tSub U .safe G₃mpr (.bvar 4) (.bvar 4) (.sort .zero) := by
        simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl mprTy)
      have hb₄ : Derives tSub U .safe G₃mpr (.bvar 3) (.bvar 3) (.sort .zero) := by
        simpa [Expr.lift, Expr.liftN] using hb₃'.weak H.closed_sub (.cdecl mprTy)
      have hm₄ : Derives tSub U .safe G₃mpr (.bvar 2) (.bvar 2)
          (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
        simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
          (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := G₃mpr) (.succ (.succ .zeroC)))
      have hmp₄ : Derives tSub U .safe G₃mpr (.bvar 1) (.bvar 1) (.forallE (.bvar 4) (Expr.bvar 3).lift) := by
        simpa [mpTy, Expr.lift, Expr.liftN] using
          (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := G₃mpr) (.succ .zeroC))
      have hmpr₄ : Derives tSub U .safe G₃mpr (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 4).lift) := by
        simpa [mprTy, Expr.lift, Expr.liftN] using
          (Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := G₃mpr) .zeroC)
      exact .forallEDF hmpTy (.forallEDF hmprTy (by
        simpa [hRet, Expr.inst] using Derives.appDF hm₄ (H.iffIntro_app_typed ha₄ hb₄ hmp₄ hmpr₄)))
    have hmotive' : Derives tSub U .safe (.cdecl bTy :: .cdecl aTy :: Γ₆)
        motiveTy motiveTy (.sort (.imax .zero (.succ l))) := by
      have ha' : Derives tSub U .safe (.cdecl bTy :: .cdecl aTy :: Γ₆) (.bvar 1) (.bvar 1) (.sort .zero) := by
        simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
          (Γ := .cdecl bTy :: .cdecl aTy :: Γ₆) (.succ .zeroC))
      have hb' : Derives tSub U .safe (.cdecl bTy :: .cdecl aTy :: Γ₆) (.bvar 0) (.bvar 0) (.sort .zero) := by
        simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := tSub) (U := U) (safety := .safe)
          (Γ := .cdecl bTy :: .cdecl aTy :: Γ₆) .zeroC)
      exact .forallEDF (H.iff_app_typed ha' hb') (.sortDF hl hl rfl)
    have hlam4 := Derives.lamDF hsTy' hlam5
    have hlam3 := Derives.lamDF hhTy' hlam4
    have hlam2 := Derives.lamDF hmotive' hlam3
    have hlam1 := Derives.lamDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl) hlam2
    -- Beta 1: apply to a = .bvar 5
    have hbeta1 := Derives.beta hlam1 ha₆
    -- Beta 2: apply to b = .bvar 4
    have hlam2_a := hlam2.supply H.closed_sub (d := .cdecl aTy) ha₆ InstCtx.zero.succ
    simp only [body5, aTy, bTy, motiveTy, hTy, mpTy, mprTy, hRet,
      LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at hbeta1 hlam2_a
    have hstep1 := Derives.appDF hbeta1 hb₆
    have hbeta2 := Derives.beta hlam2_a hb₆
    have h12 := hstep1.trans hbeta2
    -- Beta 3: apply to motive = .bvar 3
    have hlam3_ab := (hlam3.supply H.closed_sub (d := .cdecl aTy) ha₆ InstCtx.zero.succ.succ).supply
      H.closed_sub (d := .cdecl (bTy.inst (.bvar 5) 0)) (by simpa [Revision.Supplies, bTy, Expr.inst] using hb₆) InstCtx.zero.succ
    simp only [motiveTy, hTy, mpTy, mprTy, hRet,
      LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at h12 hlam3_ab
    have hstep2 := Derives.appDF h12 hm₆
    have hbeta3 := Derives.beta hlam3_ab hm₆
    have h123 := hstep2.trans hbeta3
    -- Beta 4: apply to h = .bvar 2
    have hlam4_a := hlam4.supply H.closed_sub (d := .cdecl aTy) ha₆ InstCtx.zero.succ.succ.succ
    have hlam4_ab := hlam4_a.supply H.closed_sub (d := .cdecl (bTy.inst (.bvar 5) 0))
      (by simpa [Revision.Supplies, bTy, Expr.inst] using hb₆) InstCtx.zero.succ.succ
    have hlam4_abm := hlam4_ab.supply H.closed_sub
      (d := .cdecl ((motiveTy.inst (.bvar 5) 1).inst (.bvar 4) 0))
      (by simpa [Revision.Supplies, motiveTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using hm₆) InstCtx.zero.succ
    simp only [hTy, mpTy, mprTy, hRet,
      LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at h123 hlam4_abm
    have hstep3 := Derives.appDF h123 hh₆
    have hbeta4 := Derives.beta hlam4_abm hh₆
    have h1234 := hstep3.trans hbeta4
    -- Beta 5: apply to ctorApp
    have hlam5_a := hlam5.supply H.closed_sub (d := .cdecl aTy) ha₆ InstCtx.zero.succ.succ.succ.succ
    have hlam5_ab := hlam5_a.supply H.closed_sub (d := .cdecl (bTy.inst (.bvar 5) 0))
      (by simpa [Revision.Supplies, bTy, Expr.inst] using hb₆) InstCtx.zero.succ.succ.succ
    have hlam5_abm := hlam5_ab.supply H.closed_sub
      (d := .cdecl ((motiveTy.inst (.bvar 5) 1).inst (.bvar 4) 0))
      (by simpa [Revision.Supplies, motiveTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using hm₆) InstCtx.zero.succ.succ
    have hlam5_abmh := hlam5_abm.supply H.closed_sub
      (d := .cdecl (((hTy.inst (.bvar 5) 2).inst (.bvar 4) 1).inst (.bvar 3) 0))
      (by simpa [Revision.Supplies, hTy, mpTy, mprTy, hRet, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using hh₆) InstCtx.zero.succ
    simp only [body5, LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at h1234 hlam5_abmh
    have hstep4 := Derives.appDF h1234 hctor
    have hbeta5 := Derives.beta hlam5_abmh hctor
    have h12345 : Derives tSub U .safe Γ₆
        ((iffRecTerm l).appN [.bvar 5, .bvar 4, .bvar 3, .bvar 2, ctorApp])
        (.app (.app (.bvar 2) (.proj iffName 0 ctorApp)) (.proj iffName 1 ctorApp))
        (.app (.bvar 3) ctorApp) := by
      simpa [iffRecTerm, body1, body2, body3, body4, body5, Expr.appN, Expr.inst, Expr.instVar,
        Expr.lift, Expr.liftN, Expr.liftN_zero] using hstep4.trans hbeta5
    -- Step 2: 2x `projBeta` reduces `h (proj 0 ctorApp) (proj 1 ctorApp)` to `h mp mpr`!
    have hpb0 : Derives tSub U .safe Γ₆ (.proj iffName 0 ctorApp) (.bvar 1) (.forallE (.bvar 5) (.bvar 5)) := by
      simpa [ctorApp, Expr.lift, Expr.liftN] using
        H.iff_projBeta0 ha₆ hb₆ (by simpa [Expr.lift, Expr.liftN] using hmp₆)
          (by simpa [Expr.lift, Expr.liftN] using hmpr₆)
    have hpb1 : Derives tSub U .safe Γ₆ (.proj iffName 1 ctorApp) (.bvar 0) (.forallE (.bvar 4) (.bvar 6)) := by
      simpa [ctorApp, Expr.lift, Expr.liftN] using
        H.iff_projBeta1 ha₆ hb₆ (by simpa [Expr.lift, Expr.liftN] using hmp₆)
          (by simpa [Expr.lift, Expr.liftN] using hmpr₆)
    have happ_pb1 := Derives.appDF hh₆ hpb0
    have happ_pb1' : Derives tSub U .safe Γ₆ (.app (.bvar 2) (.proj iffName 0 ctorApp))
        (.app (.bvar 2) (.bvar 1))
        (.forallE (.forallE (.bvar 4) (.bvar 6))
          (.app (.bvar 4) ((Expr.const iffIntroName []).appN
            [.bvar 6, .bvar 5, (Expr.proj iffName 0 ctorApp).lift, .bvar 0]))) := by
      simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using happ_pb1
    have happ_pb2 := Derives.appDF happ_pb1' hpb1
    have happ_pb2' : Derives tSub U .safe Γ₆
        (.app (.app (.bvar 2) (.proj iffName 0 ctorApp)) (.proj iffName 1 ctorApp))
        (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.bvar 3) ((Expr.const iffIntroName []).appN
          [.bvar 5, .bvar 4, .proj iffName 0 ctorApp, .proj iffName 1 ctorApp])) := by
      simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.liftN_zero, Expr.appN, Expr.inst_lift_self] using happ_pb2
    have hctor_eq : Derives tSub U .safe Γ₆
        ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .proj iffName 0 ctorApp, .proj iffName 1 ctorApp])
        ctorApp ((Expr.const iffName []).appN [.bvar 5, .bvar 4]) :=
      H.iffIntro_app_typed ha₆ hb₆ (by simpa [Expr.lift, Expr.liftN] using hpb0)
        (by simpa [Expr.lift, Expr.liftN] using hpb1)
    have hm_eq : Derives tSub U .safe Γ₆
        (.app (.bvar 3) ((Expr.const iffIntroName []).appN
          [.bvar 5, .bvar 4, .proj iffName 0 ctorApp, .proj iffName 1 ctorApp]))
        (.app (.bvar 3) ctorApp) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm₆ hctor_eq
    exact h12345.trans (Derives.defeqDF hm_eq happ_pb2')
  have hlam := Derives.lamDF ha0 (Derives.lamDF hb0 (Derives.lamDF hmotive
    (Derives.lamDF hhTy (Derives.lamDF hmpF (Derives.lamDF hmprF hbody)))))
  rw [iffIotaEqn_lhs_eq, iffIotaEqn_rhs_eq, iffIotaEqn_type_eq]
  simpa [Expr.appN, Expr.instL, VLevel.inst, elimIffRec, nameEqB_iff.mpr rfl,
    aTy, bTy, motiveTy, mpTy, mprTy, hRet, hTy, mpFieldTy, mprFieldTy] using hlam

/-! ### Forward `SortMorphism` `t → tSub` via `elimIffRec` -/

theorem forward {t tSub : Theory} (H : HasIffRecElim t tSub) (U : Nat) :
    SortMorphism t tSub U elimIffRec where
  map_sort _ := rfl
  map_forallE _ _ := rfl
  map_derives := by
    intro Γ x y T h
    have hvis := H.same_visible
    induction h with
    | @bvar Γ i A hv =>
      have h' : LocalTyLookup (mapCtx elimIffRec Γ) i (elimIffRec A) := by
        induction hv with
        | zeroC => rw [elimIffRec_lift]; exact .zeroC
        | zeroL => rw [elimIffRec_lift]; exact .zeroL
        | succ _ ih =>
          rw [elimIffRec_lift]
          cases ‹LocalDecl› <;> exact .succ ih
      exact .bvar h'
    | @bvarZeta Γ i val ty hv =>
      have h' : LocalValLookup (mapCtx elimIffRec Γ) i (elimIffRec val) (elimIffRec ty) := by
        induction hv with
        | zero => rw [elimIffRec_lift, elimIffRec_lift]; exact .zero
        | succ _ ih =>
          rw [elimIffRec_lift, elimIffRec_lift]
          cases ‹LocalDecl› <;> exact .succ ih
      exact .bvarZeta h'
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | sortDF wf1 wf2 heq => exact .sortDF wf1 wf2 heq
    | @constDF Γ c ci ls₁ ls₂ hit hsafe htywf hwf1 hwf2 hlen heq =>
      have hit_sub : tSub.visible.lookup c = some ci := hvis ▸ hit
      have hty_fix : elimIffRec (ci.type.instL ls₁) = ci.type.instL ls₁ := by
        rw [elimIffRec_instL, H.const_types_no_iffRec hit]
      by_cases hc : c = recName iffName
      · subst hc
        have hci : ci = iffRecInfo := Option.some.inj (hit_sub.symm.trans H.iff_rec)
        subst hci
        cases ls₁ with
        | nil => cases hlen
        | cons l₁ r₁ =>
          cases r₁ with
          | cons _ _ => cases hlen
          | nil =>
            cases ls₂ with
            | nil => cases heq
            | cons l₂ r₂ =>
              cases r₂ with
              | cons _ _ => cases heq with | cons _ htail => cases htail
              | nil =>
                cases heq with
                | cons hl _ =>
                  rw [elimIffRec_iffRec, elimIffRec_iffRec, hty_fix]
                  exact H.iffRecTerm_congr (hwf1 l₁ (List.Mem.head _)) (hwf2 l₂ (List.Mem.head _)) hl
      · rw [elimIffRec_const_ne hc ls₁, elimIffRec_const_ne hc ls₂, hty_fix]
        exact .constDF hit_sub hsafe htywf hwf1 hwf2 hlen heq
    | appDF _ _ ihf iha =>
      rw [elimIffRec_inst]
      exact .appDF ihf iha
    | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
    | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
    | defeqDF _ _ ihT ihe => exact .defeqDF ihT ihe
    | beta _ _ ihb iha =>
      rw [elimIffRec_inst, elimIffRec_inst]
      exact .beta ihb iha
    | eta _ ih =>
      simpa [elimIffRec, elimIffRec_lift] using Derives.eta ih
    | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
    | delta hit _ hval =>
      have hnone := H.no_delta hit
      rw [hval] at hnone; cases hnone
    | @extra Γ df ls law hsafe hlhswf hrhswf htywf hwf hlen =>
      rcases H.eqns_split df law with hsub | rfl
      · obtain ⟨hlhs, hrhs, hty⟩ := H.sub_eqns_no_iffRec df hsub
        rw [elimIffRec_instL, elimIffRec_instL, elimIffRec_instL, hlhs, hrhs, hty]
        exact .extra hsub hsafe hlhswf hrhswf htywf hwf hlen
      · cases ls with
        | nil => cases hlen
        | cons l rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil => exact H.iffIota_in_sub (hwf l (List.Mem.head _))
    | letDF _ _ _ ihA ihv ihb =>
      rw [elimIffRec_inst]
      exact .letDF ihA ihv ihb
    | zeta _ _ ihv ihb =>
      rw [elimIffRec_inst, elimIffRec_inst]
      exact .zeta ihv ihb
    | natLitDF hit _ ih =>
      have hit_sub : tSub.visible.lookup natName = some _ := hvis ▸ hit
      rw [elimIffRec_natLitToConstructor]
      exact .natLitDF hit_sub (by simpa [elimIffRec, elimIffRec_natLitToConstructor] using ih)
    | strLitDF rev => rw [H.rev_t] at rev; cases rev
    | @projDF Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
        i ls params indices s₁ s₂ fieldLvl fieldTy ΓT ΔC lT vT BC rTys stepDoms stepBodies finalBody
        grant hl hlc arity _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
        hrTys hDoms hBodies hr0 hsteps hnext _ hfinal _ hguard ihHead ihSort ihObj ihDep ihField =>
      have hl_sub : tSub.visible.lookup tn = some _ := hvis ▸ hl
      have hlc_sub : tSub.visible.lookup ctorNm = some _ := hvis ▸ hlc
      have hgrant_sub : tSub.allow Features.projections tn = true := H.same_allow _ _ ▸ grant
      have htn_ne : tn ≠ recName iffName := by
        intro heq; subst heq
        have h := Option.some.inj (hl_sub.symm.trans H.iff_rec); cases h
      have hT_fix : elimIffRec T = T := H.const_types_no_iffRec hl
      have hC_fix : elimIffRec (Expr.forallTel ΔC BC) = Expr.forallTel ΔC BC :=
        H.const_types_no_iffRec hlc
      have hAr_map : T.ArityForm indU (nP + nI) (ΓT.map elimIffRec) lT := by
        refine ⟨by simpa using arity.length, ?_⟩
        rcases arity.form with hlit | ⟨hnone, hcl, hlwf⟩
        · left
          have hft : ∀ (Δ : List Expr) (B : Expr),
              elimIffRec (Expr.forallTel Δ B) = Expr.forallTel (Δ.map elimIffRec) (elimIffRec B) := by
            intro Δ B; induction Δ with
            | nil => rfl
            | cons d tl ih => simp [Expr.forallTel_cons, elimIffRec, ih]
          rw [← hT_fix, hlit, hft]; rfl
        · right
          have hft : ∀ (Δ : List Expr) (B : Expr),
              elimIffRec (Expr.forallTel Δ B) = Expr.forallTel (Δ.map elimIffRec) (elimIffRec B) := by
            intro Δ B; induction Δ with
            | nil => rfl
            | cons d tl ih => simp [Expr.forallTel_cons, elimIffRec, ih]
          have hcl_e : ∀ {e : Expr} {k : Nat}, e.ClosedN k → (elimIffRec e).ClosedN k := by
            intro e
            induction e with
            | bvar | sort | lit => intro _ hc; exact hc
            | const c ls =>
              intro k _
              cases ls with
              | nil => trivial
              | cons l r =>
                cases r with
                | cons _ _ => trivial
                | nil =>
                  simp only [elimIffRec]
                  split
                  · exact (iffRecTerm_closed l).mono (Nat.zero_le k)
                  · trivial
            | app _ _ ih1 ih2 => intro _ hc; exact ⟨ih1 hc.1, ih2 hc.2⟩
            | lam _ _ ih1 ih2 => intro _ hc; exact ⟨ih1 hc.1, ih2 hc.2⟩
            | forallE _ _ ih1 ih2 => intro _ hc; exact ⟨ih1 hc.1, ih2 hc.2⟩
            | letE _ _ _ ih1 ih2 ih3 => intro _ hc; exact ⟨ih1 hc.1, ih2 hc.2.1, ih3 hc.2.2⟩
            | proj _ _ _ ih => intro _ hc; exact ih hc
          have hlwf_e : ∀ {e : Expr} {V : Nat}, e.LevelWF V → (elimIffRec e).LevelWF V := by
            intro e
            induction e with
            | bvar | lit => intro _ _; trivial
            | sort => intro _ hw; exact hw
            | const c ls =>
              intro V hw
              cases ls with
              | nil => exact hw
              | cons l r =>
                cases r with
                | cons _ _ => exact hw
                | nil =>
                  simp only [elimIffRec]
                  split
                  · have hlV : l.WF V := hw l (List.Mem.head _)
                    simp [iffRecTerm, Expr.LevelWF, Expr.appN, VLevel.WF, hlV]
                  · exact hw
            | app _ _ ih1 ih2 => intro _ hw; exact ⟨ih1 hw.1, ih2 hw.2⟩
            | lam _ _ ih1 ih2 => intro _ hw; exact ⟨ih1 hw.1, ih2 hw.2⟩
            | forallE _ _ ih1 ih2 => intro _ hw; exact ⟨ih1 hw.1, ih2 hw.2⟩
            | letE _ _ _ ih1 ih2 ih3 => intro _ hw; exact ⟨ih1 hw.1, ih2 hw.2.1, ih3 hw.2.2⟩
            | proj _ _ _ ih => intro _ hw; exact ih hw
          have heq_ft : Expr.forallTel (ΓT.map elimIffRec) (.sort lT) =
              elimIffRec (Expr.forallTel ΓT (.sort lT)) := (hft ΓT (.sort lT)).symm
          rw [heq_ft]
          exact ⟨hnone, hcl_e hcl, hlwf_e hlwf⟩
      have hft_map : ∀ (Δ : List Expr) (B : Expr),
          elimIffRec (Expr.forallTel Δ B) = Expr.forallTel (Δ.map elimIffRec) (elimIffRec B) := by
        intro Δ B; induction Δ with
        | nil => rfl
        | cons d tl ih => simp [Expr.forallTel_cons, elimIffRec, ih]
      simp only [elimIffRec_appN, elimIffRec_const_ne htn_ne, elimIffRec, List.map_append] at ihSort ihObj ⊢
      refine Derives.projDF (vT := vT) (ΓT := ΓT.map elimIffRec)
        (rTys := rTys.map elimIffRec) (stepDoms := stepDoms.map elimIffRec)
        (stepBodies := stepBodies.map elimIffRec) (finalBody := elimIffRec finalBody)
        hgrant_sub hl_sub hlc_sub hAr_map ?_ hΔC hi (by simpa using hparams)
        (by simpa using hindices) hls1 hls2 hlsScope hctorScope ihSort ihObj
        (by simpa using hrTys) (by simpa using hDoms) (by simpa using hBodies)
        ?_ ?_ ?_ ?_ ?_ ihField ?_
      · intro hidden
        have proof := ihHead hidden
        rw [elimIffRec_instL, hT_fix, elimIffRec_instL, hft_map] at proof
        exact proof
      · rw [List.getElem?_map, hr0, Option.map_some, elimIffRec_instL, hC_fix]
      · intro j
        rw [List.getElem?_map, hsteps j, Option.map_some, elimIffRec, elimIffRec_getD, elimIffRec_getD]
      · intro j
        rw [List.getElem?_map, hnext j, Option.map_some, elimIffRec_inst, elimIffRec_getD,
          ← elimIffRec_projArgs tn params i s₁, elimIffRec_getD]
      · intro j before guard uses
        rw [elimIffRec_getD, elimIffRec_hasLooseBVar] at uses
        rw [elimIffRec_getD]
        have hguard_t : ¬ projStructNeverProp t.guard (VLevel.inst ls lT) := by
          simpa [Theory.guard, H.rev_t, H.rev_sub] using guard
        exact ihDep j before hguard_t uses
      · rw [List.getElem?_map, hfinal, Option.map_some, elimIffRec]
      · simpa [Theory.fieldGuard, H.rev_t, H.rev_sub] using hguard
    | @projBeta Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
        i ls args fieldTy val ΔC BC aTys aDoms aBodies
        grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext _ _ _
        ihArgs ihProj ihVal =>
      have hl_sub : tSub.visible.lookup tn = some _ := hvis ▸ hl
      have hlc_sub : tSub.visible.lookup ctorNm = some _ := hvis ▸ hlc
      have hgrant_sub : tSub.allow Features.projections tn = true := H.same_allow _ _ ▸ grant
      have hctor_ne : ctorNm ≠ recName iffName := by
        intro heq; subst heq
        have h := Option.some.inj (hlc_sub.symm.trans H.iff_rec); cases h
      have hC_fix : elimIffRec (Expr.forallTel ΔC BC) = Expr.forallTel ΔC BC :=
        H.const_types_no_iffRec hlc
      simp only [elimIffRec, elimIffRec_appN, elimIffRec_const_ne hctor_ne] at ihProj ⊢
      refine Derives.projBeta (aTys := aTys.map elimIffRec) (aDoms := aDoms.map elimIffRec)
        (aBodies := aBodies.map elimIffRec) hgrant_sub hl_sub hlc_sub hΔC hls hi
        (by simpa using hargs) ?_ (by simpa using haTys) (by simpa using haDoms)
        (by simpa using haBodies) ?_ ?_ ?_ ?_ ihProj ihVal
      · rw [List.getElem?_map, hval, Option.map_some]
      · rw [List.getElem?_map, ha0, Option.map_some, elimIffRec_instL, hC_fix]
      · intro j
        rw [List.getElem?_map, hasteps j, Option.map_some, elimIffRec, elimIffRec_getD, elimIffRec_getD]
      · intro j
        rw [List.getElem?_map, hanext j, Option.map_some, elimIffRec_inst, elimIffRec_getD, elimIffRec_getD]
      · intro j
        rw [elimIffRec_getD, elimIffRec_getD]
        exact ihArgs j
    | @structEta Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e
        ΔC BC grant hl hlc hΔC hls hparams _ _ ihObj ihFields =>
      have hl_sub : tSub.visible.lookup tn = some _ := hvis ▸ hl
      have hlc_sub : tSub.visible.lookup ctorNm = some _ := hvis ▸ hlc
      have hgrant_sub : tSub.allow Features.eta tn = true := H.same_allow _ _ ▸ grant
      have htn_ne : tn ≠ recName iffName := by
        intro heq; subst heq
        have h := Option.some.inj (hl_sub.symm.trans H.iff_rec); cases h
      have hctor_ne : ctorNm ≠ recName iffName := by
        intro heq; subst heq
        have h := Option.some.inj (hlc_sub.symm.trans H.iff_rec); cases h
      simp only [elimIffRec_appN, elimIffRec_const_ne htn_ne, elimIffRec_const_ne hctor_ne,
        elimIffRec_projArgs] at ihObj ihFields ⊢
      exact Derives.structEta hgrant_sub hl_sub hlc_sub hΔC hls (by simpa using hparams) ihObj ihFields
    | unique rev _ _ _ ihx ihy ihg =>
      rw [H.rev_t] at rev
      exact Derives.unique (by rw [H.rev_sub]) ihx ihy
        (by simpa [GenericPair.context, mapCtx_cdecl, elimIffRec, elimIffRec_lift, elimIffRec_liftN, Expr.lift] using ihg)

/-! ### Retraction equation `t ⊢ Iff.rec.{l} ≡ iffRecTerm l` -/

theorem iffRec_eq_term {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    Derives t U .safe Γ (.const (recName iffName) [l]) (iffRecTerm l) (iffRecType.instL [l]) := by
  let aTy : Expr := .sort .zero
  let bTy : Expr := .sort .zero
  let motiveTy : Expr := .forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort l)
  let mpTy : Expr := .forallE (.bvar 2) (.bvar 2)
  let mprTy : Expr := .forallE (.bvar 2) (.bvar 4)
  let hRet : Expr :=
    .app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0])
  let hTy : Expr := .forallE mpTy (.forallE mprTy hRet)
  let sTy : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
  let Γ₁ := LocalDecl.cdecl aTy :: Γ
  let Γ₂ := LocalDecl.cdecl bTy :: Γ₁
  let Γ₃ := LocalDecl.cdecl motiveTy :: Γ₂
  let Γ₄ := LocalDecl.cdecl hTy :: Γ₃
  let Γ₅ := LocalDecl.cdecl sTy :: Γ₄
  have hl_wf : ∀ u ∈ [l], u.WF U := fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact hl
  have hrec_hit : t.visible.lookup (recName iffName) = some iffRecInfo := H.same_visible ▸ H.iff_rec
  have hrec_at : ∀ (Δ : List LocalDecl),
      Derives t U .safe Δ (.const (recName iffName) [l]) (.const (recName iffName) [l])
        (iffRecType.instL [l]) := fun Δ =>
    Derives.constDF hrec_hit (by decide) (by decide) hl_wf hl_wf rfl (.cons rfl .nil)
  have hrecT_eq : iffRecType.instL [l] =
      .forallE aTy (.forallE bTy (.forallE motiveTy (.forallE hTy (.forallE sTy (.app (.bvar 2) (.bvar 0)))))) := by
    rw [iffRecType, iffRecInfo_type_eq]
    simp [Expr.appN, Expr.instL, VLevel.inst, aTy, bTy, motiveTy, mpTy, mprTy, hRet, hTy, sTy]
  have ha0 : Derives t U .safe Γ aTy aTy (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  have hb0 : Derives t U .safe Γ₁ bTy bTy (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  have ha₂ : Derives t U .safe Γ₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
    simpa [aTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₂) (.succ .zeroC))
  have hb₂ : Derives t U .safe Γ₂ (.bvar 0) (.bvar 0) (.sort .zero) := by
    simpa [bTy, Expr.lift, Expr.liftN] using (Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₂) .zeroC)
  have hmotive : Derives t U .safe Γ₂ motiveTy motiveTy (.sort (.imax .zero (.succ l))) :=
    .forallEDF ((H.iff_app_typed (U := U) (Γ := Γ₂)
      (by simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₂) (.succ .zeroC))
      (by simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₂) .zeroC)).weakenTheory H.grows)
      (.sortDF hl hl rfl)
  have hhTy : Derives t U .safe Γ₃ hTy hTy (.sort (.imax .zero (.imax .zero l))) := by
    have ha₃ : Derives tSub U .safe Γ₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃) (.succ (.succ .zeroC))
    have hb₃ : Derives tSub U .safe Γ₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃) (.succ .zeroC)
    have hmpTy : Derives tSub U .safe Γ₃ mpTy mpTy (.sort .zero) :=
      arrow_prop_der ha₃ (by simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl (.bvar 2)))
    let Γ₃mp := LocalDecl.cdecl mpTy :: Γ₃
    have ha₃' : Derives tSub U .safe Γ₃mp (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₃.weak H.closed_sub (.cdecl mpTy)
    have hb₃' : Derives tSub U .safe Γ₃mp (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl mpTy)
    have hmprTy : Derives tSub U .safe Γ₃mp mprTy mprTy (.sort .zero) :=
      arrow_prop_der hb₃' (by simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl (.bvar 2)))
    let Γ₃mpr := LocalDecl.cdecl mprTy :: Γ₃mp
    have ha₄ : Derives tSub U .safe Γ₃mpr (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl mprTy)
    have hb₄ : Derives tSub U .safe Γ₃mpr (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₃'.weak H.closed_sub (.cdecl mprTy)
    have hm₄ : Derives tSub U .safe Γ₃mpr (.bvar 2) (.bvar 2)
        (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ (.succ .zeroC))
    have hmp₄ : Derives tSub U .safe Γ₃mpr (.bvar 1) (.bvar 1) (.forallE (.bvar 4) (Expr.bvar 3).lift) := by
      simpa [mpTy, Expr.lift, Expr.liftN] using
        Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ .zeroC)
    have hmpr₄ : Derives tSub U .safe Γ₃mpr (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 4).lift) := by
      simpa [mprTy, Expr.lift, Expr.liftN] using
        Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) .zeroC
    exact (Derives.forallEDF hmpTy (.forallEDF hmprTy (by
      simpa [hRet, Expr.inst] using Derives.appDF hm₄ (H.iffIntro_app_typed ha₄ hb₄ hmp₄ hmpr₄)))).weakenTheory H.grows
  have hsTy : Derives t U .safe Γ₄ sTy sTy (.sort .zero) := by
    have ha₄ : Derives tSub U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ (.succ .zeroC)))
    have hb₄ : Derives tSub U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ .zeroC))
    exact (H.iff_app_typed ha₄ hb₄).weakenTheory H.grows
  -- Step A: Show `Iff.rec [l] a b motive h s ≡ h (proj 0 s) (proj 1 s)` in `Γ₅`!
  have hbody_eq : Derives t U .safe Γ₅
      ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])
      (.app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0)))
      (.app (.bvar 2) (.bvar 0)) := by
    have ha₅_sub : Derives tSub U .safe Γ₅ (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₅) (.succ (.succ (.succ (.succ .zeroC))))
    have hb₅_sub : Derives tSub U .safe Γ₅ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe)
        (Γ := Γ₅) (.succ (.succ (.succ .zeroC)))
    have hm₅ : Derives t U .safe Γ₅ (.bvar 2) (.bvar 2)
        (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₅) (.succ (.succ .zeroC))
    have hh₅ : Derives t U .safe Γ₅ (.bvar 1) (.bvar 1)
        (.forallE (.forallE (.bvar 4) (.bvar 4))
          (.forallE (.forallE (.bvar 4) (.bvar 6))
            (.app (.bvar 4) ((Expr.const iffIntroName []).appN [.bvar 6, .bvar 5, .bvar 1, .bvar 0])))) := by
      simpa [hTy, mpTy, mprTy, hRet, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₅) (.succ .zeroC)
    have hs₅_sub : Derives tSub U .safe Γ₅ (.bvar 0) (.bvar 0)
        ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) := by
      simpa [sTy, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₅) .zeroC
    have ha₅ := ha₅_sub.weakenTheory H.grows
    have hb₅ := hb₅_sub.weakenTheory H.grows
    have hp0 : Derives t U .safe Γ₅ (.proj iffName 0 (.bvar 0)) (.proj iffName 0 (.bvar 0))
        (.forallE (.bvar 4) (.bvar 4)) := by
      simpa [Expr.lift, Expr.liftN] using (H.iff_proj0_typed ha₅_sub hb₅_sub hs₅_sub).weakenTheory H.grows
    have hp1 : Derives t U .safe Γ₅ (.proj iffName 1 (.bvar 0)) (.proj iffName 1 (.bvar 0))
        (.forallE (.bvar 3) (.bvar 5)) := by
      simpa [Expr.lift, Expr.liftN] using (H.iff_proj1_typed ha₅_sub hb₅_sub hs₅_sub).weakenTheory H.grows
    let sEta : Expr := (Expr.const iffIntroName []).appN
      [.bvar 4, .bvar 3, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)]
    have heta : Derives t U .safe Γ₅ (.bvar 0) sEta ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) :=
      (H.iff_structEta ha₅_sub hb₅_sub hs₅_sub).weakenTheory H.grows
    -- Build `Iff.rec [l] a b motive h : ∀ s : Iff a b, motive s` in Γ₅
    have hr0 := hrec_at Γ₅
    rw [hrecT_eq] at hr0
    have hr1 := Derives.appDF hr0 ha₅
    simp only [bTy, motiveTy, hTy, mpTy, mprTy, hRet, sTy, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at hr1
    have hr2 := Derives.appDF hr1 hb₅
    simp only [Expr.inst] at hr2
    have hr3 := Derives.appDF hr2 hm₅
    simp only [Expr.inst] at hr3
    have hr4 : Derives t U .safe Γ₅
        ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1])
        ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1])
        (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.app (.bvar 3) (.bvar 0))) := by
      simpa [Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN] using Derives.appDF hr3 hh₅
    have hstep_eta : Derives t U .safe Γ₅
        ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])
        ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, sEta])
        (.app (.bvar 2) (.bvar 0)) := by
      simpa [Expr.appN, Expr.inst, Expr.instVar, Expr.liftN_zero] using Derives.appDF hr4 heta
    -- Apply `iffIotaEqn` to `[a, b, motive, h, p0, p1]` in `Γ₅`!
    have heqn_raw : Derives t U .safe Γ₅ (iffIotaEqn.lhs.instL [l]) (iffIotaEqn.rhs.instL [l])
        (iffIotaEqn.type.instL [l]) :=
      Derives.extra H.has_iff_eqn (by decide) iffIotaEqn_lhs_wf iffIotaEqn_rhs_wf iffIotaEqn_type_wf hl_wf rfl
    rw [iffIotaEqn_type_eq] at heqn_raw
    simp only [Expr.instL, VLevel.inst, Expr.appN] at heqn_raw
    have heqn_a := Derives.appDF heqn_raw ha₅
    simp only [Expr.inst, Expr.instVar, Expr.liftN] at heqn_a
    have heqn_ab := Derives.appDF heqn_a hb₅
    simp only [Expr.inst] at heqn_ab
    have heqn_abm := Derives.appDF heqn_ab hm₅
    simp only [Expr.inst] at heqn_abm
    have heqn_abmh := Derives.appDF heqn_abm hh₅
    simp only [Expr.inst] at heqn_abmh
    have heqn_abmhp0 := Derives.appDF heqn_abmh hp0
    simp only [Expr.inst] at heqn_abmhp0
    have heqn_applied : Derives t U .safe Γ₅
        ((iffIotaEqn.lhs.instL [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])
        ((iffIotaEqn.rhs.instL [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])
        (.app (.bvar 2) sEta) := by
      simpa [sEta, Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.inst_lift_self] using
        Derives.appDF heqn_abmhp0 hp1
    let mpF : Expr := .forallE (.bvar 3) (.bvar 3)
    let mprF : Expr := .forallE (.bvar 3) (.bvar 5)
    let E₁ := LocalDecl.cdecl aTy :: Γ₅
    let E₂ := LocalDecl.cdecl bTy :: E₁
    let E₃ := LocalDecl.cdecl motiveTy :: E₂
    let E₄ := LocalDecl.cdecl hTy :: E₃
    let E₅ := LocalDecl.cdecl mpF :: E₄
    let E₆ := LocalDecl.cdecl mprF :: E₅
    have hE6_lhs : Derives t U .safe E₆
        ((Expr.const (recName iffName) [l]).appN [.bvar 5, .bvar 4, .bvar 3, .bvar 2,
          (Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]])
        ((Expr.const (recName iffName) [l]).appN [.bvar 5, .bvar 4, .bvar 3, .bvar 2,
          (Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]])
        (.app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0])) := by
      have haE_s : Derives tSub U .safe E₆ (.bvar 5) (.bvar 5) (.sort .zero) := by
        simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₆)
          (.succ (.succ (.succ (.succ (.succ .zeroC)))))
      have hbE_s : Derives tSub U .safe E₆ (.bvar 4) (.bvar 4) (.sort .zero) := by
        simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₆)
          (.succ (.succ (.succ (.succ .zeroC))))
      have hmE : Derives t U .safe E₆ (.bvar 3) (.bvar 3)
          (.forallE ((Expr.const iffName []).appN [.bvar 5, .bvar 4]) (.sort l)) := by
        simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
          Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := E₆) (.succ (.succ (.succ .zeroC)))
      have hhE : Derives t U .safe E₆ (.bvar 2) (.bvar 2)
          (.forallE (.forallE (.bvar 5) (.bvar 5))
            (.forallE (.forallE (.bvar 5) (.bvar 7))
              (.app (.bvar 5) ((Expr.const iffIntroName []).appN [.bvar 7, .bvar 6, .bvar 1, .bvar 0])))) := by
        simpa [hTy, mpTy, mprTy, hRet, Expr.lift, Expr.liftN, Expr.appN] using
          Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := E₆) (.succ (.succ .zeroC))
      have hmpE_s : Derives tSub U .safe E₆ (.bvar 1) (.bvar 1) (.forallE (.bvar 5) (Expr.bvar 4).lift) := by
        simpa [mpF, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₆) (.succ .zeroC)
      have hmprE_s : Derives tSub U .safe E₆ (.bvar 0) (.bvar 0) (.forallE (.bvar 4) (Expr.bvar 5).lift) := by
        simpa [mprF, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₆) .zeroC
      have hctorE := (H.iffIntro_app_typed haE_s hbE_s hmpE_s hmprE_s).weakenTheory H.grows
      have hr := hrec_at E₆; rw [hrecT_eq] at hr
      have r1 := Derives.appDF hr (haE_s.weakenTheory H.grows)
      simp only [bTy, motiveTy, hTy, mpTy, mprTy, hRet, sTy, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at r1
      have r2 := Derives.appDF r1 (hbE_s.weakenTheory H.grows)
      simp only [Expr.inst] at r2
      have r3 := Derives.appDF r2 hmE
      simp only [Expr.inst] at r3
      have r4 := Derives.appDF r3 hhE
      simp only [Expr.inst] at r4
      simpa [Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN] using Derives.appDF r4 hctorE
    have hE6_rhs : Derives t U .safe E₆
        (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0])) := by
      have hhE : Derives t U .safe E₆ (.bvar 2) (.bvar 2)
          (.forallE (.forallE (.bvar 5) (.bvar 5))
            (.forallE (.forallE (.bvar 5) (.bvar 7))
              (.app (.bvar 5) ((Expr.const iffIntroName []).appN [.bvar 7, .bvar 6, .bvar 1, .bvar 0])))) := by
        simpa [hTy, mpTy, mprTy, hRet, Expr.lift, Expr.liftN, Expr.appN] using
          Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := E₆) (.succ (.succ .zeroC))
      have hmpE : Derives t U .safe E₆ (.bvar 1) (.bvar 1) (.forallE (.bvar 5) (.bvar 5)) := by
        simpa [mpF, Expr.lift, Expr.liftN] using Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := E₆) (.succ .zeroC)
      have hmprE : Derives t U .safe E₆ (.bvar 0) (.bvar 0) (.forallE (.bvar 4) (.bvar 6)) := by
        simpa [mprF, Expr.lift, Expr.liftN] using Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := E₆) .zeroC
      have r1 := Derives.appDF hhE hmpE
      simp only [Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at r1
      simpa [Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using Derives.appDF r1 hmprE
    -- Helper: 6-step beta reduction of a 6-lambda term applied to 6 arguments
    have beta6 : ∀ {B_inner T_inner : Expr},
        Derives t U .safe E₆ B_inner B_inner T_inner →
        Derives t U .safe Γ₅
          ((Expr.lam aTy (.lam bTy (.lam motiveTy (.lam hTy (.lam mpF (.lam mprF B_inner)))))).appN
            [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])
          ((((((B_inner.inst (.bvar 4) 5).inst (.bvar 3) 4).inst (.bvar 2) 3).inst (.bvar 1) 2).inst
            (.proj iffName 0 (.bvar 0)) 1).inst (.proj iffName 1 (.bvar 0)) 0)
          ((((((T_inner.inst (.bvar 4) 5).inst (.bvar 3) 4).inst (.bvar 2) 3).inst (.bvar 1) 2).inst
            (.proj iffName 0 (.bvar 0)) 1).inst (.proj iffName 1 (.bvar 0)) 0) := by
      intro B_inner T_inner hB6
      have hE_mprF : Derives t U .safe E₅ mprF mprF (.sort .zero) := by
        have ha' : Derives tSub U .safe E₅ (.bvar 4) (.bvar 4) (.sort .zero) := by
          simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₅) (.succ (.succ (.succ (.succ .zeroC))))
        have hb' : Derives tSub U .safe E₅ (.bvar 3) (.bvar 3) (.sort .zero) := by
          simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₅) (.succ (.succ (.succ .zeroC)))
        exact (arrow_prop_der hb' (by simpa [Expr.lift, Expr.liftN] using ha'.weak H.closed_sub (.cdecl (.bvar 3)))).weakenTheory H.grows
      have hE_mpF : Derives t U .safe E₄ mpF mpF (.sort .zero) := by
        have ha' : Derives tSub U .safe E₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
          simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₄) (.succ (.succ (.succ .zeroC)))
        have hb' : Derives tSub U .safe E₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
          simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₄) (.succ (.succ .zeroC))
        exact (arrow_prop_der ha' (by simpa [Expr.lift, Expr.liftN] using hb'.weak H.closed_sub (.cdecl (.bvar 3)))).weakenTheory H.grows
      have hE_hTy : Derives t U .safe E₃ hTy hTy (.sort (.imax .zero (.imax .zero l))) := by
        have ha' : Derives tSub U .safe E₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
          simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₃) (.succ (.succ .zeroC))
        have hb' : Derives tSub U .safe E₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
          simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₃) (.succ .zeroC)
        have hmpTy' : Derives tSub U .safe E₃ mpTy mpTy (.sort .zero) :=
          arrow_prop_der ha' (by simpa [Expr.lift, Expr.liftN] using hb'.weak H.closed_sub (.cdecl (.bvar 2)))
        let E₃mp := LocalDecl.cdecl mpTy :: E₃
        have ha'' : Derives tSub U .safe E₃mp (.bvar 3) (.bvar 3) (.sort .zero) := by
          simpa [Expr.lift, Expr.liftN] using ha'.weak H.closed_sub (.cdecl mpTy)
        have hb'' : Derives tSub U .safe E₃mp (.bvar 2) (.bvar 2) (.sort .zero) := by
          simpa [Expr.lift, Expr.liftN] using hb'.weak H.closed_sub (.cdecl mpTy)
        have hmprTy' : Derives tSub U .safe E₃mp mprTy mprTy (.sort .zero) :=
          arrow_prop_der hb'' (by simpa [Expr.lift, Expr.liftN] using ha''.weak H.closed_sub (.cdecl (.bvar 2)))
        let E₃mpr := LocalDecl.cdecl mprTy :: E₃mp
        have ha4 : Derives tSub U .safe E₃mpr (.bvar 4) (.bvar 4) (.sort .zero) := by
          simpa [Expr.lift, Expr.liftN] using ha''.weak H.closed_sub (.cdecl mprTy)
        have hb4 : Derives tSub U .safe E₃mpr (.bvar 3) (.bvar 3) (.sort .zero) := by
          simpa [Expr.lift, Expr.liftN] using hb''.weak H.closed_sub (.cdecl mprTy)
        have hm4 : Derives tSub U .safe E₃mpr (.bvar 2) (.bvar 2)
            (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
          simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
            Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₃mpr) (.succ (.succ .zeroC))
        have hmp4 : Derives tSub U .safe E₃mpr (.bvar 1) (.bvar 1) (.forallE (.bvar 4) (Expr.bvar 3).lift) := by
          simpa [mpTy, Expr.lift, Expr.liftN] using
            Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₃mpr) (.succ .zeroC)
        have hmpr4 : Derives tSub U .safe E₃mpr (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 4).lift) := by
          simpa [mprTy, Expr.lift, Expr.liftN] using
            Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₃mpr) .zeroC
        exact (Derives.forallEDF hmpTy' (.forallEDF hmprTy' (by
          simpa [hRet, Expr.inst] using Derives.appDF hm4 (H.iffIntro_app_typed ha4 hb4 hmp4 hmpr4)))).weakenTheory H.grows
      have hE_motive : Derives t U .safe E₂ motiveTy motiveTy (.sort (.imax .zero (.succ l))) := by
        have ha' : Derives tSub U .safe E₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
          simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₂) (.succ .zeroC)
        have hb' : Derives tSub U .safe E₂ (.bvar 0) (.bvar 0) (.sort .zero) := by
          simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := E₂) .zeroC
        exact .forallEDF ((H.iff_app_typed ha' hb').weakenTheory H.grows) (.sortDF hl hl rfl)
      have hL5 := Derives.lamDF hE_mprF hB6
      have hL4 := Derives.lamDF hE_mpF hL5
      have hL3 := Derives.lamDF hE_hTy hL4
      have hL2 := Derives.lamDF hE_motive hL3
      have hL1 := Derives.lamDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl) hL2
      -- Peel 6 betas via `supply`
      have b1 := Derives.beta hL1 ha₅
      have hL2_1 := hL2.supply H.closed_t (d := .cdecl aTy) ha₅ InstCtx.zero.succ
      simp only [aTy, bTy, motiveTy, hTy, mpTy, mprTy, hRet, mpF, mprF,
        LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at b1 hL2_1
      have b2 := (Derives.appDF b1 hb₅).trans (Derives.beta hL2_1 hb₅)
      have hL3_1 := (hL3.supply H.closed_t (d := .cdecl aTy) ha₅ InstCtx.zero.succ.succ).supply
        H.closed_t (d := .cdecl (bTy.inst (.bvar 4) 0)) (by simpa [Revision.Supplies, bTy, Expr.inst] using hb₅) InstCtx.zero.succ
      simp only [motiveTy, hTy, mpTy, mprTy, hRet, mpF, mprF,
        LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at b2 hL3_1
      have b3 := (Derives.appDF b2 hm₅).trans (Derives.beta hL3_1 hm₅)
      have hL4_1 := ((hL4.supply H.closed_t (d := .cdecl aTy) ha₅ InstCtx.zero.succ.succ.succ).supply
        H.closed_t (d := .cdecl (bTy.inst (.bvar 4) 0)) (by simpa [Revision.Supplies, bTy, Expr.inst] using hb₅) InstCtx.zero.succ.succ).supply
        H.closed_t (d := .cdecl ((motiveTy.inst (.bvar 4) 1).inst (.bvar 3) 0))
        (by simpa [Revision.Supplies, motiveTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using hm₅) InstCtx.zero.succ
      simp only [hTy, mpTy, mprTy, hRet, mpF, mprF,
        LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at b3 hL4_1
      have b4 := (Derives.appDF b3 hh₅).trans (Derives.beta hL4_1 hh₅)
      have hL5_1 := (((hL5.supply H.closed_t (d := .cdecl aTy) ha₅ InstCtx.zero.succ.succ.succ.succ).supply
        H.closed_t (d := .cdecl (bTy.inst (.bvar 4) 0)) (by simpa [Revision.Supplies, bTy, Expr.inst] using hb₅) InstCtx.zero.succ.succ.succ).supply
        H.closed_t (d := .cdecl ((motiveTy.inst (.bvar 4) 1).inst (.bvar 3) 0))
        (by simpa [Revision.Supplies, motiveTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using hm₅) InstCtx.zero.succ.succ).supply
        H.closed_t (d := .cdecl (((hTy.inst (.bvar 4) 2).inst (.bvar 3) 1).inst (.bvar 2) 0))
        (by simpa [Revision.Supplies, hTy, mpTy, mprTy, hRet, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using hh₅) InstCtx.zero.succ
      simp only [mpF, mprF, LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN] at b4 hL5_1
      have b5 := (Derives.appDF b4 hp0).trans (Derives.beta hL5_1 hp0)
      have hB6_1 := ((((hB6.supply H.closed_t (d := .cdecl aTy) ha₅ InstCtx.zero.succ.succ.succ.succ.succ).supply
        H.closed_t (d := .cdecl (bTy.inst (.bvar 4) 0)) (by simpa [Revision.Supplies, bTy, Expr.inst] using hb₅) InstCtx.zero.succ.succ.succ.succ).supply
        H.closed_t (d := .cdecl ((motiveTy.inst (.bvar 4) 1).inst (.bvar 3) 0))
        (by simpa [Revision.Supplies, motiveTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using hm₅) InstCtx.zero.succ.succ.succ).supply
        H.closed_t (d := .cdecl (((hTy.inst (.bvar 4) 2).inst (.bvar 3) 1).inst (.bvar 2) 0))
        (by simpa [Revision.Supplies, hTy, mpTy, mprTy, hRet, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using hh₅) InstCtx.zero.succ.succ).supply
        H.closed_t (d := .cdecl ((((mpF.inst (.bvar 4) 3).inst (.bvar 3) 2).inst (.bvar 2) 1).inst (.bvar 1) 0))
        (by simpa [Revision.Supplies, mpF, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN] using hp0) InstCtx.zero.succ
      simp only [mprF, LocalDecl.inst, Expr.inst, Expr.instVar, Expr.liftN] at b5 hB6_1
      have b6 := (Derives.appDF b5 hp1).trans (Derives.beta hB6_1 hp1)
      simpa [aTy, bTy, motiveTy, hTy, mpTy, mprTy, hRet, mpF, mprF,
        Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN] using b6
    have hlhs_red : Derives t U .safe Γ₅
        ((iffIotaEqn.lhs.instL [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])
        ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, sEta])
        (.app (.bvar 2) sEta) := by
      rw [iffIotaEqn_lhs_eq]
      simpa [sEta, Expr.appN, Expr.instL, VLevel.inst,
        Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.inst_lift_self,
        aTy, bTy, motiveTy, mpTy, mprTy, hRet, hTy, mpF, mprF] using beta6 hE6_lhs
    have hrhs_red : Derives t U .safe Γ₅
        ((iffIotaEqn.rhs.instL [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .proj iffName 0 (.bvar 0), .proj iffName 1 (.bvar 0)])
        (.app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0)))
        (.app (.bvar 2) sEta) := by
      rw [iffIotaEqn_rhs_eq]
      simpa [sEta, Expr.appN, Expr.instL, VLevel.inst,
        Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.inst_lift_self,
        aTy, bTy, motiveTy, mpTy, mprTy, hRet, hTy, mpF, mprF] using beta6 hE6_rhs
    have hiota_sEta : Derives t U .safe Γ₅
        ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, sEta])
        (.app (.app (.bvar 1) (.proj iffName 0 (.bvar 0))) (.proj iffName 1 (.bvar 0)))
        (.app (.bvar 2) sEta) :=
      hlhs_red.symm.trans (heqn_applied.trans hrhs_red)
    have hm_eq : Derives t U .safe Γ₅ (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) sEta) (.sort l) := by
      simpa [Expr.inst] using Derives.appDF hm₅ heta
    exact hstep_eta.trans (Derives.defeqDF hm_eq.symm hiota_sEta)
  -- Step B: Wrap with 5 `lamDF` and collapse 5-fold `eta` on `.const (recName iffName) [l]`!
  have h5 : Derives t U .safe Γ
      (.lam aTy (.lam bTy (.lam motiveTy (.lam hTy (.lam sTy
        ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))
      (iffRecTerm l) (iffRecType.instL [l]) := by
    rw [hrecT_eq]
    exact Derives.lamDF ha0 (Derives.lamDF hb0 (Derives.lamDF hmotive (Derives.lamDF hhTy (Derives.lamDF hsTy hbody_eq))))
  -- 5-step eta expansion of `Iff.rec [l]`
  have hr0 := hrec_at Γ; rw [hrecT_eq] at hr0
  have heta1 := (Derives.eta hr0).symm
  have hr1 : Derives t U .safe Γ₁ (.app (.const (recName iffName) [l]) (.bvar 0))
      (.app (.const (recName iffName) [l]) (.bvar 0))
      (.forallE bTy (.forallE motiveTy (.forallE hTy (.forallE sTy (.app (.bvar 2) (.bvar 0)))))) := by
    have hr := hrec_at Γ₁; rw [hrecT_eq] at hr
    have ha₁ : Derives t U .safe Γ₁ (.bvar 0) (.bvar 0) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₁) .zeroC
    have r1 := Derives.appDF hr ha₁
    simp only [bTy, motiveTy, hTy, mpTy, mprTy, hRet, sTy,
      Expr.inst, Expr.instVar, Expr.liftN_bvar, Expr.appN] at r1 ⊢
    exact r1
  have heta2 := (Derives.eta hr1).symm
  have hr2 : Derives t U .safe Γ₂ ((Expr.const (recName iffName) [l]).appN [.bvar 1, .bvar 0])
      ((Expr.const (recName iffName) [l]).appN [.bvar 1, .bvar 0])
      (.forallE motiveTy (.forallE hTy (.forallE sTy (.app (.bvar 2) (.bvar 0))))) := by
    have hr := hrec_at Γ₂; rw [hrecT_eq] at hr
    have r1 := Derives.appDF hr ha₂
    simp only [bTy, motiveTy, hTy, mpTy, mprTy, hRet, sTy, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at r1
    simpa [bTy, motiveTy, hTy, mpTy, mprTy, hRet, sTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using
      Derives.appDF r1 hb₂
  have heta3 := (Derives.eta hr2).symm
  have hr3 : Derives t U .safe Γ₃ ((Expr.const (recName iffName) [l]).appN [.bvar 2, .bvar 1, .bvar 0])
      ((Expr.const (recName iffName) [l]).appN [.bvar 2, .bvar 1, .bvar 0])
      (.forallE hTy (.forallE sTy (.app (.bvar 2) (.bvar 0)))) := by
    have hr := hrec_at Γ₃; rw [hrecT_eq] at hr
    have ha₃ : Derives t U .safe Γ₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₃) (.succ (.succ .zeroC))
    have hb₃ : Derives t U .safe Γ₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₃) (.succ .zeroC)
    have hm₃ : Derives t U .safe Γ₃ (.bvar 0) (.bvar 0)
        (.forallE ((Expr.const iffName []).appN [.bvar 2, .bvar 1]) (.sort l)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₃) .zeroC
    have r1 := Derives.appDF hr ha₃
    simp only [bTy, motiveTy, hTy, mpTy, mprTy, hRet, sTy, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at r1
    have r2 := Derives.appDF r1 hb₃
    simp only [Expr.inst] at r2
    simpa [motiveTy, hTy, mpTy, mprTy, hRet, sTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using
      Derives.appDF r2 hm₃
  have heta4 := (Derives.eta hr3).symm
  have hr4 : Derives t U .safe Γ₄ ((Expr.const (recName iffName) [l]).appN [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
      ((Expr.const (recName iffName) [l]).appN [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
      (.forallE sTy (.app (.bvar 2) (.bvar 0))) := by
    have hr := hrec_at Γ₄; rw [hrecT_eq] at hr
    have ha₄ : Derives t U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ (.succ .zeroC)))
    have hb₄ : Derives t U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ .zeroC))
    have hm₄ : Derives t U .safe Γ₄ (.bvar 1) (.bvar 1)
        (.forallE ((Expr.const iffName []).appN [.bvar 3, .bvar 2]) (.sort l)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₄) (.succ .zeroC)
    have hh₄ : Derives t U .safe Γ₄ (.bvar 0) (.bvar 0)
        (.forallE (.forallE (.bvar 3) (.bvar 3))
          (.forallE (.forallE (.bvar 3) (.bvar 5))
            (.app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0])))) := by
      simpa [hTy, mpTy, mprTy, hRet, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := t) (U := U) (safety := .safe) (Γ := Γ₄) .zeroC
    have r1 := Derives.appDF hr ha₄
    simp only [bTy, motiveTy, hTy, mpTy, mprTy, hRet, sTy, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at r1
    have r2 := Derives.appDF r1 hb₄
    simp only [Expr.inst] at r2
    have r3 := Derives.appDF r2 hm₄
    simp only [Expr.inst] at r3
    simpa [hTy, mpTy, mprTy, hRet, sTy, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN, Expr.appN] using
      Derives.appDF r3 hh₄
  have heta5 := (Derives.eta hr4).symm
  have heta_all : Derives t U .safe Γ (.const (recName iffName) [l])
      (.lam aTy (.lam bTy (.lam motiveTy (.lam hTy (.lam sTy
        ((Expr.const (recName iffName) [l]).appN [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))))
      (iffRecType.instL [l]) := by
    rw [hrecT_eq]
    have s5 := Derives.lamDF ha0 (Derives.lamDF hb0 (Derives.lamDF hmotive (Derives.lamDF hhTy
      (by simpa [Expr.lift, Expr.liftN, Expr.appN] using heta5))))
    have s4 := Derives.lamDF ha0 (Derives.lamDF hb0 (Derives.lamDF hmotive
      (by simpa [Expr.lift, Expr.liftN, Expr.appN] using heta4)))
    have s3 := Derives.lamDF ha0 (Derives.lamDF hb0 (by simpa [Expr.lift, Expr.liftN, Expr.appN] using heta3))
    have s2 := Derives.lamDF ha0 (by simpa [Expr.lift, Expr.liftN, Expr.appN] using heta2)
    refine Derives.trans ?_ (s2.trans (s3.trans (s4.trans s5)))
    simpa [Expr.lift, Expr.liftN] using heta1
  exact heta_all.trans h5

/-! ### Simultaneous substitution, endpoint retraction, and `ConservativeRetraction` -/

private def liftK : Nat → Subst → Subst
  | 0, σ => σ
  | k + 1, σ => (liftK k σ).lift

private theorem liftK_lt {k i : Nat} (σ : Subst) (h : i < k) : liftK k σ i = .bvar i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j => simp [liftK, Subst.lift, ih (Nat.lt_of_succ_lt_succ h), Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm]

private theorem liftK_ge {k i : Nat} (σ : Subst) (h : k ≤ i) :
    liftK k σ i = (σ (i - k)).liftN k 0 := by
  induction k generalizing i with
  | zero => simp [liftK, Expr.liftN_zero]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ j =>
      have hk : k ≤ j := Nat.le_of_succ_le_succ h
      simp only [liftK, Subst.lift, ih hk, Expr.lift]
      rw [Expr.liftN_liftN_merge _ k 1 0 0 (Nat.zero_le _) (Nat.zero_le _), Nat.succ_sub_succ]

private theorem esubst_liftK_hasLooseBVar (e : Expr) :
    ∀ (σ : Subst) (d : Nat), (esubst (liftK (d + 1) σ) e).hasLooseBVar d = e.hasLooseBVar d := by
  induction e with
  | bvar i =>
    intro σ d
    by_cases hlt : i < d + 1
    · rw [esubst, liftK_lt σ hlt]
    · have hge : d + 1 ≤ i := Nat.le_of_not_lt hlt
      rw [esubst, liftK_ge σ hge]
      rw [Expr.hasLooseBVar_liftN_gap _ (Nat.zero_le d) (by omega)]
      have hne : i ≠ d := by omega
      simp [Expr.hasLooseBVar, hne]
  | sort | const | lit => intro _ _; rfl
  | app _ _ ih1 ih2 => intro σ d; simp [esubst, Expr.hasLooseBVar, ih1, ih2]
  | lam A _ ih1 ih2 =>
    intro σ d
    simp only [esubst, Expr.hasLooseBVar, ih1]
    simpa [liftK] using congrArg (A.hasLooseBVar d || ·) (ih2 σ (d + 1))
  | forallE A _ ih1 ih2 =>
    intro σ d
    simp only [esubst, Expr.hasLooseBVar, ih1]
    simpa [liftK] using congrArg (A.hasLooseBVar d || ·) (ih2 σ (d + 1))
  | letE A v _ ih1 ih2 ih3 =>
    intro σ d
    simp only [esubst, Expr.hasLooseBVar, ih1, ih2]
    simpa [liftK] using congrArg ((A.hasLooseBVar d || v.hasLooseBVar d) || ·) (ih3 σ (d + 1))
  | proj _ _ _ ih => intro σ d; simp [esubst, Expr.hasLooseBVar, ih]

private theorem esubst_appN (σ : Subst) (f : Expr) (xs : List Expr) :
    esubst σ (f.appN xs) = (esubst σ f).appN (xs.map (esubst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem esubst_getD (σ : Subst) (xs : List Expr) (k : Nat) :
    (xs.map (esubst σ)).getD k (.sort .zero) = esubst σ (xs.getD k (.sort .zero)) := by
  simp only [List.getD, List.getElem?_map]; cases xs[k]? <;> rfl

private theorem esubst_projArgs (σ : Subst) (tn : Name) (params : List Expr) (k : Nat) (s : Expr) :
    (params ++ (List.range k).map fun j => Expr.proj tn j s).map (esubst σ) =
      params.map (esubst σ) ++ (List.range k).map fun j => Expr.proj tn j (esubst σ s) := by
  simp [List.map_append, List.map_map, Function.comp_def, esubst]

private theorem subst_self {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {x y T : Expr}
    (h : Derives t U .safe Γ x y T) (S : InertSubstSelf t U Γ₀ σ Γ) :
    Derives t U .safe Γ₀ (esubst σ x) (esubst σ y) (esubst σ T) := by
  induction h generalizing Γ₀ σ with
  | bvar hv => exact S.bvar hv
  | symm _ ih => exact (ih S).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)
  | sortDF wf₁ wf₂ heq => exact .sortDF wf₁ wf₂ heq
  | constDF hit hsafe htywf wfl₁ wfl₂ len heq =>
    rw [closedN_esubst_zero ((H.closed_t.type_closed hit).instL _)]
    exact .constDF hit hsafe htywf wfl₁ wfl₂ len heq
  | appDF _ _ ihf iha => rw [esubst_inst]; exact .appDF (ihf S) (iha S)
  | lamDF _ _ ihA ihb => exact .lamDF (ihA S) (ihb (S.lift_cdecl H.closed_t))
  | forallEDF _ _ ihA ihB => exact .forallEDF (ihA S) (ihB (S.lift_cdecl H.closed_t))
  | defeqDF _ _ ihT ihe => exact .defeqDF (ihT S) (ihe S)
  | beta _ _ ihb iha => rw [esubst_inst, esubst_inst]; exact .beta (ihb (S.lift_cdecl H.closed_t)) (iha S)
  | eta _ ih => simp only [esubst, lift_esubst]; exact .eta (ih S)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel (ihp S) (ih₁ S) (ih₂ S)
  | delta hit _ hval => have hnone := H.no_delta hit; rw [hval] at hnone; cases hnone
  | extra law hsafe hlhswf hrhswf htywf wfl len =>
    obtain ⟨hlhs, hrhs, hty⟩ := H.closed_t.eqn_closed law
    rw [closedN_esubst_zero (hlhs.instL _), closedN_esubst_zero (hrhs.instL _),
      closedN_esubst_zero (hty.instL _)]
    exact .extra law hsafe hlhswf hrhswf htywf wfl len
  | bvarZeta hv => exact S.bvarZeta hv
  | letDF _ _ _ ihA ihv ihb => rw [esubst_inst]; exact .letDF (ihA S) (ihv S) (ihb (S.lift_ldecl H.closed_t))
  | zeta _ _ ihv ihb => rw [esubst_inst, esubst_inst]; exact .zeta (ihv S) (ihb (S.lift_ldecl H.closed_t))
  | natLitDF hit _ ih =>
    rw [closedN_esubst_zero (natLitToConstructor_closed _ 0)]
    exact .natLitDF hit (by simpa [esubst, closedN_esubst_zero (natLitToConstructor_closed _ 0)] using ih S)
  | strLitDF rev => rw [H.rev_t] at rev; cases rev
  | @projDF Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
      i ls params indices s₁ s₂ fieldLvl fieldTy ΓT ΔC lT vT BC rTys stepDoms stepBodies finalBody
      grant hl hlc arity _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hDoms hBodies hr0 hsteps hnext _ hfinal _ hguard ihHead ihSort ihObj ihDep ihField =>
    have hObj := ihObj S
    have hSort := ihSort S
    have hFld := ihField S
    simp only [esubst_appN, esubst, List.map_append] at hObj hSort ⊢
    refine .projDF (vT := vT) (rTys := rTys.map (esubst σ)) (stepDoms := stepDoms.map (esubst σ))
      (stepBodies := stepBodies.map (esubst σ.lift)) (finalBody := esubst σ.lift finalBody)
      grant hl hlc arity ?_ hΔC hi (by simpa using hparams) (by simpa using hindices)
      hls1 hls2 hlsScope hctorScope hSort hObj (by simpa using hrTys) (by simpa using hDoms)
      (by simpa using hBodies) ?_ ?_ ?_ ?_ ?_ hFld hguard
    · intro hidden
      have proof := ihHead hidden S
      have hTcl : T.ClosedN 0 := H.closed_t.type_closed hl
      have hArcl : (Expr.forallTel ΓT (.sort lT)).ClosedN 0 := arity.closed hTcl
      rw [closedN_esubst_zero (hTcl.instL ls), closedN_esubst_zero (hArcl.instL ls), esubst] at proof
      exact proof
    · rw [List.getElem?_map, hr0, Option.map_some]
      have hCcl : (Expr.forallTel ΔC BC).ClosedN 0 := H.closed_t.type_closed hlc
      exact congrArg some (closedN_esubst_zero (hCcl.instL ls) σ)
    · intro j; rw [List.getElem?_map, hsteps j, Option.map_some, esubst, esubst_getD, esubst_getD]
    · intro j
      rw [List.getElem?_map, hnext j, Option.map_some, esubst_inst, esubst_getD,
        ← esubst_projArgs σ tn params i s₁, esubst_getD]
    · intro j before guard uses
      rw [esubst_getD] at uses
      change (esubst (liftK 1 σ) _).hasLooseBVar 0 = true at uses
      rw [esubst_liftK_hasLooseBVar _ σ 0] at uses
      rw [esubst_getD]
      exact ihDep j before guard uses S
    · rw [List.getElem?_map, hfinal, Option.map_some, esubst]
  | @projBeta Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
      i ls args fieldTy val ΔC BC aTys aDoms aBodies
      grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext _ _ _
      ihArgs ihProj ihVal =>
    have hP := ihProj S
    simp only [esubst, esubst_appN] at hP ⊢
    refine .projBeta (aTys := aTys.map (esubst σ)) (aDoms := aDoms.map (esubst σ))
      (aBodies := aBodies.map (esubst σ.lift)) grant hl hlc hΔC hls hi (by simpa using hargs)
      ?_ (by simpa using haTys) (by simpa using haDoms) (by simpa using haBodies)
      ?_ ?_ ?_ ?_ hP (ihVal S)
    · rw [List.getElem?_map, hval, Option.map_some]
    · rw [List.getElem?_map, ha0, Option.map_some]
      have hCcl : (Expr.forallTel ΔC BC).ClosedN 0 := H.closed_t.type_closed hlc
      exact congrArg some (closedN_esubst_zero (hCcl.instL ls) σ)
    · intro j; rw [List.getElem?_map, hasteps j, Option.map_some, esubst, esubst_getD, esubst_getD]
    · intro j; rw [List.getElem?_map, hanext j, Option.map_some, esubst_inst, esubst_getD, esubst_getD]
    · intro j; rw [esubst_getD, esubst_getD]; exact ihArgs j S
  | @structEta Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e
      ΔC BC grant hl hlc hΔC hls hparams _ _ ihObj ihFields =>
    have hO := ihObj S
    have hF := ihFields S
    simp only [esubst_appN, esubst, esubst_projArgs] at hO hF ⊢
    exact .structEta grant hl hlc hΔC hls (by simpa using hparams) hO hF
  | unique rev _ _ _ ihx ihy ihg =>
    have hg := ihg ((S.lift_cdecl H.closed_t).lift_cdecl H.closed_t)
    simp only [lift_esubst] at hg
    have hl2 : ∀ (e : Expr), esubst σ.lift.lift (e.liftN 2) = (esubst σ e).liftN 2 := by
      intro e
      have h1 := lift_esubst e σ
      have h2 := lift_esubst e.lift σ.lift
      simpa [Expr.lift, Expr.liftN_liftN_merge] using h2.trans (congrArg Expr.lift h1)
    rw [hl2] at hg
    exact .unique rev (ihx S) (ihy S) hg

private theorem change_ldecl {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ : List LocalDecl} {A A' v v' x y T : Expr} {u : VLevel}
    (hAA' : Derives t U .safe Γ A A' (.sort u))
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A' v' :: Γ) x y T := by
  have S : InertSubstSelf t U (.ldecl A' v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb
      rw [esubst_id]
      cases hb with
      | zeroL => exact .defeqDF (hAA'.symm.weak H.closed_t _) (.bvar .zeroL)
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak H.closed_t (.ldecl A' v')
    bvarZeta := by
      intro i w B hv
      rw [esubst_id, esubst_id]
      cases hv with
      | zero =>
        exact (Derives.defeqDF (hAA'.symm.weak H.closed_t _) (.bvarZeta .zero)).trans
          (hvv'.symm.weak H.closed_t _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak H.closed_t (.ldecl A' v')
  }
  simpa [esubst_id] using H.subst_self h S

private theorem change_ldecl_val {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ : List LocalDecl} {A v v' x y T : Expr}
    (hvv' : Derives t U .safe Γ v v' A)
    (h : Derives t U .safe (.ldecl A v :: Γ) x y T) :
    Derives t U .safe (.ldecl A v' :: Γ) x y T := by
  have S : InertSubstSelf t U (.ldecl A v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb
      rw [esubst_id]
      cases hb with
      | zeroL => exact .bvar .zeroL
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak H.closed_t (.ldecl A v')
    bvarZeta := by
      intro i w B hv
      rw [esubst_id, esubst_id]
      cases hv with
      | zero => exact (Derives.bvarZeta .zero).trans (hvv'.symm.weak H.closed_t _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak H.closed_t (.ldecl A v')
  }
  simpa [esubst_id] using H.subst_self h S

private theorem inst_congr_type_ldecl {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ : List LocalDecl} {A v v' B : Expr} {u w : VLevel}
    (hA : Derives t U .safe Γ A A (.sort u))
    (hv : Derives t U .safe Γ v v' A)
    (hB : Derives t U .safe (.ldecl A v :: Γ) B B (.sort w)) :
    Derives t U .safe Γ (B.inst v) (B.inst v') (.sort w) := by
  have hz1 : Derives t U .safe Γ (.letE A v B) (B.inst v) (.sort w) := by
    simpa [Expr.inst] using Derives.zeta (hv.trans hv.symm) hB
  have hlet : Derives t U .safe Γ (.letE A v B) (.letE A v' B) (.sort w) := by
    simpa [Expr.inst] using Derives.letDF hA hv hB
  have hz2 : Derives t U .safe Γ (.letE A v' B) (B.inst v') (.sort w) := by
    simpa [Expr.inst] using Derives.zeta (hv.symm.trans hv) (H.change_ldecl_val hv hB)
  exact hz1.symm.trans (hlet.trans hz2)

private theorem ctx_values {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    RevisionProducts.Values t .safe U Γ := by
  induction hctx with
  | nil => intro _ _ _ h; cases h
  | cdecl _ _ ih => exact ih.extend H.closed_t _ (by nofun)
  | ldecl _ _ hv ih =>
    exact ih.extend H.closed_t _ (by
      intro _ _ eq; cases eq
      exact (RevisionProducts.endpoints H.closed_t H.products hv ih).1)

private theorem ctx_lookup_formed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ)
    {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) :
    ∃ u, Derives t U .safe Γ A A (.sort u) := by
  induction hctx generalizing i A with
  | nil => cases h
  | cdecl _ hA ih =>
    cases h with
    | zeroC => exact ⟨_, hA.weak H.closed_t _⟩
    | succ h' => obtain ⟨u, hu⟩ := ih h'; exact ⟨u, hu.weak H.closed_t _⟩
  | ldecl _ hA _ ih =>
    cases h with
    | zeroL => exact ⟨_, hA.weak H.closed_t _⟩
    | succ h' => obtain ⟨u, hu⟩ := ih h'; exact ⟨u, hu.weak H.closed_t _⟩

private theorem iffIota_type_formed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    ∃ u, Derives t U .safe Γ (iffIotaEqn.type.instL [l]) (iffIotaEqn.type.instL [l]) (.sort u) := by
  let aTy : Expr := .sort .zero
  let bTy : Expr := .sort .zero
  let motiveTy : Expr := .forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort l)
  let mpTy : Expr := .forallE (.bvar 2) (.bvar 2)
  let mprTy : Expr := .forallE (.bvar 2) (.bvar 4)
  let hRet : Expr :=
    .app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0])
  let hTy : Expr := .forallE mpTy (.forallE mprTy hRet)
  let mpF : Expr := .forallE (.bvar 3) (.bvar 3)
  let mprF : Expr := .forallE (.bvar 3) (.bvar 5)
  let Γ₁ := LocalDecl.cdecl aTy :: Γ
  let Γ₂ := LocalDecl.cdecl bTy :: Γ₁
  let Γ₃ := LocalDecl.cdecl motiveTy :: Γ₂
  let Γ₄ := LocalDecl.cdecl hTy :: Γ₃
  let Γ₅ := LocalDecl.cdecl mpF :: Γ₄
  let Γ₆ := LocalDecl.cdecl mprF :: Γ₅
  have ha0 : Derives tSub U .safe Γ aTy aTy (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  have hb0 : Derives tSub U .safe Γ₁ bTy bTy (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  have ha₂ : Derives tSub U .safe Γ₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
    simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₂) (.succ .zeroC)
  have hb₂ : Derives tSub U .safe Γ₂ (.bvar 0) (.bvar 0) (.sort .zero) := by
    simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₂) .zeroC
  have hmotive : Derives tSub U .safe Γ₂ motiveTy motiveTy (.sort (.imax .zero (.succ l))) :=
    .forallEDF (H.iff_app_typed ha₂ hb₂) (.sortDF hl hl rfl)
  have hhTy : Derives tSub U .safe Γ₃ hTy hTy (.sort (.imax .zero (.imax .zero l))) := by
    have ha₃ : Derives tSub U .safe Γ₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₂.weak H.closed_sub (.cdecl motiveTy)
    have hb₃ : Derives tSub U .safe Γ₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₂.weak H.closed_sub (.cdecl motiveTy)
    have hmpTy : Derives tSub U .safe Γ₃ mpTy mpTy (.sort .zero) :=
      arrow_prop_der ha₃ (by simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl (.bvar 2)))
    let Γ₃mp := LocalDecl.cdecl mpTy :: Γ₃
    have ha₃' : Derives tSub U .safe Γ₃mp (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₃.weak H.closed_sub (.cdecl mpTy)
    have hb₃' : Derives tSub U .safe Γ₃mp (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₃.weak H.closed_sub (.cdecl mpTy)
    have hmprTy : Derives tSub U .safe Γ₃mp mprTy mprTy (.sort .zero) :=
      arrow_prop_der hb₃' (by simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl (.bvar 2)))
    let Γ₃mpr := LocalDecl.cdecl mprTy :: Γ₃mp
    have ha₄ : Derives tSub U .safe Γ₃mpr (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using ha₃'.weak H.closed_sub (.cdecl mprTy)
    have hb₄ : Derives tSub U .safe Γ₃mpr (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [Expr.lift, Expr.liftN] using hb₃'.weak H.closed_sub (.cdecl mprTy)
    have hm₄ : Derives tSub U .safe Γ₃mpr (.bvar 2) (.bvar 2)
        (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ (.succ .zeroC))
    have hmp₄ : Derives tSub U .safe Γ₃mpr (.bvar 1) (.bvar 1) (.forallE (.bvar 4) (Expr.bvar 3).lift) := by
      simpa [mpTy, Expr.lift, Expr.liftN] using
        Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ .zeroC)
    have hmpr₄ : Derives tSub U .safe Γ₃mpr (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (Expr.bvar 4).lift) := by
      simpa [mprTy, Expr.lift, Expr.liftN] using
        Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₃mpr) .zeroC
    exact .forallEDF hmpTy (.forallEDF hmprTy (by
      simpa [hRet, Expr.inst] using Derives.appDF hm₄ (H.iffIntro_app_typed ha₄ hb₄ hmp₄ hmpr₄)))
  have hmpF : Derives tSub U .safe Γ₄ mpF mpF (.sort .zero) := by
    have ha₄ : Derives tSub U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ (.succ .zeroC)))
    have hb₄ : Derives tSub U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ .zeroC))
    exact arrow_prop_der ha₄ (by simpa [Expr.lift, Expr.liftN] using hb₄.weak H.closed_sub (.cdecl (.bvar 3)))
  have hmprF : Derives tSub U .safe Γ₅ mprF mprF (.sort .zero) := by
    have ha₅ : Derives tSub U .safe Γ₅ (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₅) (.succ (.succ (.succ (.succ .zeroC))))
    have hb₅ : Derives tSub U .safe Γ₅ (.bvar 3) (.bvar 3) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₅) (.succ (.succ (.succ .zeroC)))
    exact arrow_prop_der hb₅ (by simpa [Expr.lift, Expr.liftN] using ha₅.weak H.closed_sub (.cdecl (.bvar 3)))
  have hret6 : Derives tSub U .safe Γ₆
      (.app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]))
      (.app (.bvar 3) ((Expr.const iffIntroName []).appN [.bvar 5, .bvar 4, .bvar 1, .bvar 0]))
      (.sort l) := by
    have ha₆ : Derives tSub U .safe Γ₆ (.bvar 5) (.bvar 5) (.sort .zero) := by
      simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) (.succ (.succ (.succ (.succ (.succ .zeroC)))))
    have hb₆ : Derives tSub U .safe Γ₆ (.bvar 4) (.bvar 4) (.sort .zero) := by
      simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) (.succ (.succ (.succ (.succ .zeroC))))
    have hm₆ : Derives tSub U .safe Γ₆ (.bvar 3) (.bvar 3)
        (.forallE ((Expr.const iffName []).appN [.bvar 5, .bvar 4]) (.sort l)) := by
      simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
        Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) (.succ (.succ (.succ .zeroC)))
    have hmp₆ : Derives tSub U .safe Γ₆ (.bvar 1) (.bvar 1) (.forallE (.bvar 5) (Expr.bvar 4).lift) := by
      simpa [mpF, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) (.succ .zeroC)
    have hmpr₆ : Derives tSub U .safe Γ₆ (.bvar 0) (.bvar 0) (.forallE (.bvar 4) (Expr.bvar 5).lift) := by
      simpa [mprF, Expr.lift, Expr.liftN] using Derives.bvar (t := tSub) (U := U) (safety := .safe) (Γ := Γ₆) .zeroC
    simpa [Expr.inst] using Derives.appDF hm₆ (H.iffIntro_app_typed ha₆ hb₆ hmp₆ hmpr₆)
  rw [iffIotaEqn_type_eq]
  refine ⟨_, by
    simpa [Expr.instL, VLevel.inst, Expr.appN, aTy, bTy, motiveTy, mpTy, mprTy, hRet, hTy, mpF, mprF] using
      (Derives.forallEDF ha0 (Derives.forallEDF hb0 (Derives.forallEDF hmotive
        (Derives.forallEDF hhTy (Derives.forallEDF hmpF (Derives.forallEDF hmprF hret6)))))).weakenTheory H.grows⟩

private theorem weakMany {t : Theory} (hcl : EnvClosed t.visible t.equations)
    {U : Nat} {s : DefinitionSafety} {x y T : Expr}
    (h : Derives t U s [] x y T) (Γ : List LocalDecl) :
    Derives t U s Γ (x.liftN Γ.length 0) (y.liftN Γ.length 0) (T.liftN Γ.length 0) := by
  induction Γ with
  | nil => simpa [Expr.liftN_zero] using h
  | cons d Δ ih =>
    have hw := ih.weak hcl d
    simp only [Expr.lift, List.length_cons] at hw ⊢
    rwa [Expr.liftN_liftN_merge x Δ.length 1 0 0 (Nat.zero_le _) (Nat.zero_le _),
         Expr.liftN_liftN_merge y Δ.length 1 0 0 (Nat.zero_le _) (Nat.zero_le _),
         Expr.liftN_liftN_merge T Δ.length 1 0 0 (Nat.zero_le _) (Nat.zero_le _)] at hw

private theorem ctx_levelWF {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    ∀ d ∈ Γ, LocalDecl.LevelWF U d := by
  induction hctx with
  | nil => intro _ hm; cases hm
  | cdecl _ hA ih =>
    exact List.forall_mem_cons.mpr ⟨((hA.forget (fun _ => H.closed_t)).levelScope ih).1, ih⟩
  | ldecl _ _ hv ih =>
    have hwf := (hv.forget (fun _ => H.closed_t)).levelScope ih
    exact List.forall_mem_cons.mpr ⟨⟨hwf.2.2, hwf.1⟩, ih⟩

private theorem validity {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ : List LocalDecl} {x y A : Expr}
    (h : Derives t U .safe Γ x y A) (hctx : InertCtx t U Γ) :
    ∃ u, Derives t U .safe Γ A A (.sort u) := by
  induction h with
  | bvar hv => exact H.ctx_lookup_formed hctx hv
  | bvarZeta hv => exact H.ctx_lookup_formed hctx (LocalValLookup.toTyLookup hv)
  | symm _ ih | eta _ ih => exact ih hctx
  | trans _ _ ih₁ _ => exact ih₁ hctx
  | sortDF wf _ _ => exact ⟨_, .sortDF wf wf rfl⟩
  | @constDF Γ c ci ls₁ ls₂ hit hsafe _ wfl _ len _ =>
    obtain ⟨u, hu⟩ := H.const_formed hit hsafe wfl len
    exact ⟨u, by
      simpa [Expr.liftN, ((H.closed_t.type_closed hit).instL _).liftN_eq (Nat.zero_le _)] using
        (weakMany H.closed_t hu Γ)⟩
  | appDF _ arg ihf _ =>
    obtain ⟨_, hPi⟩ := ihf hctx
    obtain ⟨_, _, hcod⟩ :=
      (RevisionProducts.endpoints H.closed_t H.products hPi (H.ctx_values hctx)).1 _ _ rfl
    exact ⟨_, hcod.inst_cdecl H.closed_t (arg.trans arg.symm)⟩
  | lamDF dom _ _ ihb =>
    have hA := dom.trans dom.symm
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, .forallEDF hA hB⟩
  | forallEDF dom body _ _ =>
    have hA := dom.trans dom.symm
    have hB := body.trans body.symm
    have hctx_wf := H.ctx_levelWF hctx
    have hdom := (hA.forget (fun _ => H.closed_t)).levelScope hctx_wf
    have hbod := (hB.forget (fun _ => H.closed_t)).levelScope (List.forall_mem_cons.mpr ⟨hdom.1, hctx_wf⟩)
    exact ⟨_, .sortDF ⟨hdom.2.2, hbod.2.2⟩ ⟨hdom.2.2, hbod.2.2⟩ rfl⟩
  | defeqDF hAB _ _ _ => exact ⟨_, hAB.symm.trans hAB⟩
  | beta _ arg ihb iha =>
    obtain ⟨_, hA⟩ := iha hctx
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, hB.inst_cdecl H.closed_t arg⟩
  | proofIrrel hP _ _ _ _ _ => exact ⟨_, hP⟩
  | delta hit _ hval => have hnone := H.no_delta hit; rw [hval] at hnone; cases hnone
  | @extra Γ df ls law hsafe _ _ _ wfl len =>
    rcases H.eqns_split df law with hsub | rfl
    · obtain ⟨u, hu⟩ := H.sub_eqns_type_formed hsub hsafe wfl len
      exact ⟨u, by
        simpa [Expr.liftN, ((H.closed_t.eqn_closed law).2.2.instL _).liftN_eq (Nat.zero_le _)] using
          (weakMany H.closed_t hu Γ)⟩
    · cases ls with
      | nil => cases len
      | cons l rest =>
        cases rest with
        | cons _ _ => cases len
        | nil => exact H.iffIota_type_formed (wfl l (List.Mem.head _))
  | letDF dom val _ _ _ ihb =>
    have hA := dom.trans dom.symm; have hv := val.trans val.symm
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA hv)
    exact ⟨_, hB.inst_ldecl H.closed_t hv⟩
  | zeta val _ ihv ihb =>
    obtain ⟨_, hA⟩ := ihv hctx
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA val)
    exact ⟨_, hB.inst_ldecl H.closed_t val⟩
  | natLitDF _ _ ih => exact ih hctx
  | strLitDF rev => rw [H.rev_t] at rev; cases rev
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfield _ _ _ _ _ _ => exact ⟨_, hfield⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihval => exact ihval hctx
  | structEta _ _ _ _ _ _ _ _ ihe _ => exact ihe hctx
  | unique _ _ _ _ ihx _ _ => exact ihx hctx

private theorem subst_congr_of_self {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ : Subst} (hctx : InertCtx t U Γ)
    (S : InertSubstSelf t U Γ₀ σ Γ) : InertSubstCongr t U Γ₀ σ σ Γ where
  ctx := hctx
  left := S
  right := S
  congr h := H.subst_self h S

private theorem subst_congr_weak {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} (d : LocalDecl)
    (S : InertSubstCongr t U Γ₀ σ σ' Γ) :
    InertSubstCongr t U (d :: Γ₀) (fun i => (σ i).lift) (fun i => (σ' i).lift) Γ where
  ctx := S.ctx
  left := {
    bvar h := by
      have hfn : ∀ e : Expr, esubst (fun i => (σ i).lift) e = (esubst σ e).lift := fun e => by
        rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
        apply esubst_congr; intro i; rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
      rw [hfn]; exact (S.left.bvar h).weak H.closed_t d
    bvarZeta h := by
      have hfn : ∀ e : Expr, esubst (fun i => (σ i).lift) e = (esubst σ e).lift := fun e => by
        rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
        apply esubst_congr; intro i; rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
      rw [hfn, hfn]; exact (S.left.bvarZeta h).weak H.closed_t d
  }
  right := {
    bvar h := by
      have hfn : ∀ e : Expr, esubst (fun i => (σ' i).lift) e = (esubst σ' e).lift := fun e => by
        rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
        apply esubst_congr; intro i; rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
      rw [hfn]; exact (S.right.bvar h).weak H.closed_t d
    bvarZeta h := by
      have hfn : ∀ e : Expr, esubst (fun i => (σ' i).lift) e = (esubst σ' e).lift := fun e => by
        rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
        apply esubst_congr; intro i; rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
      rw [hfn, hfn]; exact (S.right.bvarZeta h).weak H.closed_t d
  }
  congr h := by
    have hfn : ∀ (τ : Subst) (e : Expr), esubst (fun i => (τ i).lift) e = (esubst τ e).lift := fun τ e => by
      rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
      apply esubst_congr; intro i; rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
    rw [hfn, hfn, hfn]; exact (S.congr h).weak H.closed_t d

private theorem subst_congr_cons_cdecl {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {A a a' : Expr} {u : VLevel}
    (S : InertSubstCongr t U Γ₀ σ σ' Γ)
    (hA : Derives t U .safe Γ A A (.sort u))
    (ha : Derives t U .safe Γ₀ a a' (esubst σ A)) :
    InertSubstCongr t U Γ₀ (σ.cons a) (σ'.cons a') (.cdecl A :: Γ) := by
  have hctx' : InertCtx t U (.cdecl A :: Γ) := .cdecl S.ctx hA
  have hA_eq := S.congr hA
  have Sl' := S.left.cons_cdecl (ha.trans ha.symm)
  have Sr' := S.right.cons_cdecl (Derives.defeqDF hA_eq (ha.symm.trans ha))
  refine ⟨hctx', Sl', Sr', fun {e₁ e₂ T} h => ?_⟩
  obtain ⟨v, hT⟩ := H.validity h hctx'
  have h1 := H.subst_self h Sl'
  have he₂_l := H.subst_self (h.symm.trans h) (S.left.lift_cdecl H.closed_t)
  have he₂_r := H.subst_self (h.symm.trans h) (S.right.lift_cdecl H.closed_t)
  have hT_l := H.subst_self hT (S.left.lift_cdecl H.closed_t)
  have h2 : Derives t U .safe Γ₀ (esubst (σ.cons a) e₂) (esubst (σ.cons a') e₂)
      (esubst (σ.cons a) T) := by
    rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
    exact InertDerives.inst_congr (hA_eq.trans hA_eq.symm) ha he₂_l hT_l
  have hT_a_a' := InertDerives.inst_congr_type (hA_eq.trans hA_eq.symm) ha hT_l
  have ha'_l := ha.symm.trans ha
  have ha'_r := Derives.defeqDF hA_eq ha'_l
  have hT_lam := S.congr (Derives.lamDF hA hT)
  have hT_a'_eq : Derives t U .safe Γ₀ ((esubst σ.lift T).inst a') ((esubst σ'.lift T).inst a') (.sort v) := by
    have happ : Derives t U .safe Γ₀ (.app (.lam (esubst σ A) (esubst σ.lift T)) a')
        (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.appDF hT_lam ha'_l
    have hb1 : Derives t U .safe Γ₀ (.app (.lam (esubst σ A) (esubst σ.lift T)) a')
        ((esubst σ.lift T).inst a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.beta hT_l ha'_l
    have hb2 : Derives t U .safe Γ₀ (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a')
        ((esubst σ'.lift T).inst a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.beta (H.subst_self hT (S.right.lift_cdecl H.closed_t)) ha'_r
    exact hb1.symm.trans (happ.trans hb2)
  have he₂_lam := S.congr (Derives.lamDF hA (h.symm.trans h))
  have h3 : Derives t U .safe Γ₀ ((esubst σ.lift e₂).inst a') ((esubst σ'.lift e₂).inst a')
      ((esubst σ.lift T).inst a') := by
    have happ := Derives.appDF he₂_lam ha'_l
    have hb1 := Derives.beta he₂_l ha'_l
    have hb2 := Derives.defeqDF hT_a'_eq.symm (Derives.beta he₂_r ha'_r)
    exact hb1.symm.trans (happ.trans hb2)
  have h3' : Derives t U .safe Γ₀ (esubst (σ.cons a') e₂) (esubst (σ'.cons a') e₂)
      (esubst (σ.cons a) T) := by
    rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
    exact Derives.defeqDF hT_a_a'.symm h3
  exact h1.trans (h2.trans h3')

private theorem subst_congr_lift_cdecl {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ₀ Γ : List LocalDecl} {σ σ' : Subst} {A : Expr} {u : VLevel}
    (S : InertSubstCongr t U Γ₀ σ σ' Γ) (hA : Derives t U .safe Γ A A (.sort u)) :
    InertSubstCongr t U (.cdecl (esubst σ A) :: Γ₀) σ.lift σ'.lift (.cdecl A :: Γ) := by
  have Sw := H.subst_congr_weak (.cdecl (esubst σ A)) S
  have h0 : Derives t U .safe (.cdecl (esubst σ A) :: Γ₀) (.bvar 0) (.bvar 0)
      (esubst (fun i => (σ i).lift) A) := by
    have hfn : esubst (fun i => (σ i).lift) A = (esubst σ A).lift := by
      rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
      apply esubst_congr; intro i; rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
    rw [hfn]; exact .bvar .zeroC
  have h := H.subst_congr_cons_cdecl Sw hA h0
  have hl : ∀ τ : Subst, Subst.cons (fun i => (τ i).lift) (.bvar 0) = τ.lift := fun τ => by
    funext i; cases i <;> rfl
  rwa [hl σ, hl σ'] at h

private theorem subst_congr_cons_ldecl_id {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ : List LocalDecl} {A v v' : Expr} {u : VLevel}
    (hctx : InertCtx t U Γ) (hA : Derives t U .safe Γ A A (.sort u))
    (hv : Derives t U .safe Γ v v' A) :
    InertSubstCongr t U Γ (Subst.cons Subst.id v) (Subst.cons Subst.id v') (.ldecl A v :: Γ) := by
  have hctx' : InertCtx t U (.ldecl A v :: Γ) := .ldecl hctx hA (hv.trans hv.symm)
  have Sl : InertSubstSelf t U Γ (Subst.cons Subst.id v) (.ldecl A v :: Γ) :=
    InertSubstSelf.id.cons_ldecl (by simpa [esubst_id] using hv.trans hv.symm)
  have Sr : InertSubstSelf t U Γ (Subst.cons Subst.id v') (.ldecl A v :: Γ) :=
    InertSubstSelf.id.cons_ldecl (by simpa [esubst_id] using hv.symm)
  refine ⟨hctx', Sl, Sr, fun {e₁ e₂ T} h => ?_⟩
  obtain ⟨w, hT⟩ := H.validity h hctx'
  have heq_v : ∀ e : Expr, esubst (Subst.cons Subst.id v) e = e.inst v := fun e => by
    rw [inst_eq_esubst, Subst.liftAt_zero]
  have heq_v' : ∀ e : Expr, esubst (Subst.cons Subst.id v') e = e.inst v' := fun e => by
    rw [inst_eq_esubst, Subst.liftAt_zero]
  rw [heq_v, heq_v', heq_v]
  have h1 := h.inst_ldecl H.closed_t (hv.trans hv.symm)
  have he2 := h.symm.trans h
  have hl := Derives.letDF hA hv he2
  have hz1 := Derives.zeta (hv.trans hv.symm) he2
  have hz2 := Derives.defeqDF (H.inst_congr_type_ldecl hA hv hT).symm
    (Derives.zeta (hv.symm.trans hv) (H.change_ldecl_val hv he2))
  exact h1.trans (hz1.symm.trans (hl.trans hz2))

private theorem elimIffRec_esubst (e : Expr) (σ : Subst) :
    elimIffRec (esubst σ e) = esubst (fun i => elimIffRec (σ i)) (elimIffRec e) := by
  induction e generalizing σ with
  | bvar | sort | lit => rfl
  | const c ls =>
    cases ls with
    | nil => rfl
    | cons l r =>
      cases r with
      | cons _ _ => rfl
      | nil =>
        simp only [esubst, elimIffRec]
        split
        · exact (closedN_esubst_zero (iffRecTerm_closed l) _).symm
        · rfl
  | app _ _ ih1 ih2 => simp [esubst, elimIffRec, ih1, ih2]
  | lam _ _ ih1 ih2 =>
    simp only [esubst, elimIffRec, ih1]
    congr 1; rw [ih2]; apply esubst_congr; intro i; cases i with
    | zero => rfl
    | succ j => exact elimIffRec_lift (σ j)
  | forallE _ _ ih1 ih2 =>
    simp only [esubst, elimIffRec, ih1]
    congr 1; rw [ih2]; apply esubst_congr; intro i; cases i with
    | zero => rfl
    | succ j => exact elimIffRec_lift (σ j)
  | letE _ _ _ ih1 ih2 ih3 =>
    simp only [esubst, elimIffRec, ih1, ih2]
    congr 1; rw [ih3]; apply esubst_congr; intro i; cases i with
    | zero => rfl
    | succ j => exact elimIffRec_lift (σ j)
  | proj _ _ _ ih => simp [esubst, elimIffRec, ih]

private def RetractEndpoints (t : Theory) (U : Nat) (Γ : List LocalDecl) : Expr → Prop
  | .forallE A B =>
      (∃ u, Derives t U .safe Γ A (elimIffRec A) (.sort u)) ∧
      RetractEndpoints t U Γ A ∧
      (∃ v, Derives t U .safe (.cdecl A :: Γ) B (elimIffRec B) (.sort v)) ∧
      RetractEndpoints t U (.cdecl A :: Γ) B
  | _ => True

private theorem RetractEndpoints.of_fixed {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {e : Expr} {u : VLevel}
    (hctx : InertCtx t U Γ) (he : Derives t U .safe Γ e e (.sort u)) (hfix : elimIffRec e = e) :
    RetractEndpoints t U Γ e := by
  induction e generalizing Γ u with
  | forallE A B ihA ihB =>
    have hfixA : elimIffRec A = A := by injection hfix
    have hfixB : elimIffRec B = B := by injection hfix
    obtain ⟨⟨uA, hA⟩, ⟨vB, hB⟩⟩ :=
      (RevisionProducts.endpoints H.closed_t H.products he (H.ctx_values hctx)).1 A B rfl
    refine ⟨⟨uA, by rw [hfixA]; exact hA⟩, ihA hctx hA hfixA,
      ⟨vB, by rw [hfixB]; exact hB⟩, ihB (.cdecl hctx hA) hB hfixB⟩
  | _ => trivial

private theorem RetractEndpoints.of_fixed_parts {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {e : Expr}
    (hctx : InertCtx t U Γ) (hparts : RevisionProducts.Parts t .safe U Γ e)
    (hfix : elimIffRec e = e) :
    RetractEndpoints t U Γ e := by
  cases e with
  | forallE A B =>
    have hfixA : elimIffRec A = A := by injection hfix
    have hfixB : elimIffRec B = B := by injection hfix
    obtain ⟨⟨uA, hA⟩, ⟨vB, hB⟩⟩ := hparts A B rfl
    exact ⟨⟨uA, by rw [hfixA]; exact hA⟩, RetractEndpoints.of_fixed H hctx hA hfixA,
      ⟨vB, by rw [hfixB]; exact hB⟩, RetractEndpoints.of_fixed H (.cdecl hctx hA) hB hfixB⟩
  | _ => trivial

private theorem RetractEndpoints.subst_bvar {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {e : Expr} :
    ∀ {Γ₀ Γ : List LocalDecl} {σ : Subst},
      (∀ i, ∃ j, σ i = .bvar j) →
      InertSubstCongr t U Γ₀ σ σ Γ →
      RetractEndpoints t U Γ e →
      RetractEndpoints t U Γ₀ (esubst σ e) := by
  induction e with
  | bvar i =>
    intro Γ₀ Γ σ hbv _ _
    obtain ⟨j, hj⟩ := hbv i
    simp [esubst, hj, RetractEndpoints]
  | forallE A B ihA ihB =>
    intro Γ₀ Γ σ hbv S ⟨⟨u, hA_r⟩, hA_ep, ⟨v, hB_r⟩, hB_ep⟩
    have hσ_col : (fun i => elimIffRec (σ i)) = σ := by
      funext i; obtain ⟨j, hj⟩ := hbv i; rw [hj]; rfl
    have hbv_lift : ∀ i, ∃ j, σ.lift i = .bvar j := by
      intro i; cases i with
      | zero => exact ⟨0, rfl⟩
      | succ k => obtain ⟨j, hj⟩ := hbv k; exact ⟨j + 1, by simp [Subst.lift, hj, Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm]⟩
    have hA' : Derives t U .safe Γ₀ (esubst σ A) (elimIffRec (esubst σ A)) (.sort u) := by
      rw [elimIffRec_esubst, hσ_col]; exact S.congr hA_r
    have S' := H.subst_congr_lift_cdecl S (hA_r.trans hA_r.symm)
    have hσl_col : (fun i => elimIffRec (σ.lift i)) = σ.lift := by
      funext i; obtain ⟨j, hj⟩ := hbv_lift i; rw [hj]; rfl
    have hB' : Derives t U .safe (.cdecl (esubst σ A) :: Γ₀)
        (esubst σ.lift B) (elimIffRec (esubst σ.lift B)) (.sort v) := by
      rw [elimIffRec_esubst, hσl_col]; exact S'.congr hB_r
    exact ⟨⟨u, hA'⟩, ihA hbv S hA_ep, ⟨v, hB'⟩, ihB hbv_lift S' hB_ep⟩
  | sort | const | app | lam | letE | lit | proj => intro _ _ _ _ _ _; trivial

private theorem RetractEndpoints.weak {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {e : Expr}
    (hctx : InertCtx t U Γ) (h : RetractEndpoints t U Γ e) (d : LocalDecl) :
    RetractEndpoints t U (d :: Γ) e.lift := by
  let σ : Subst := fun i => .bvar (i + 1)
  have hσ : ∀ x : Expr, esubst σ x = x.lift := fun x => by
    rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
    apply esubst_congr; intro i; simp [σ, Subst.shift]
  have S : InertSubstSelf t U (d :: Γ) σ Γ := {
    bvar := fun hb => by
      rw [hσ]
      simpa [σ, Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm] using
        (Derives.bvar hb).weak H.closed_t d
    bvarZeta := fun hv => by
      rw [hσ, hσ]
      simpa [σ, Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm] using
        (Derives.bvarZeta hv).weak H.closed_t d
  }
  rw [← hσ]
  exact RetractEndpoints.subst_bvar H (fun i => ⟨i + 1, rfl⟩) (H.subst_congr_of_self hctx S) h

private theorem RetractEndpoints.change_cdecl {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {A A' e : Expr} {u : VLevel}
    (hctx : InertCtx t U Γ) (hAA' : Derives t U .safe Γ A A' (.sort u))
    (h : RetractEndpoints t U (.cdecl A :: Γ) e) : RetractEndpoints t U (.cdecl A' :: Γ) e := by
  have S : InertSubstSelf t U (.cdecl A' :: Γ) Subst.id (.cdecl A :: Γ) := {
    bvar := by
      intro i C hb; rw [esubst_id]
      cases hb with
      | zeroC => exact Derives.defeqDF (hAA'.symm.weak H.closed_t _) (.bvar .zeroC)
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak H.closed_t (.cdecl A')
    bvarZeta := by
      intro i w C hv; rw [esubst_id, esubst_id]
      cases hv with
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak H.closed_t (.cdecl A')
  }
  have h' := RetractEndpoints.subst_bvar H (fun i => ⟨i, rfl⟩)
    (H.subst_congr_of_self (.cdecl hctx (hAA'.trans hAA'.symm)) S) h
  change RetractEndpoints t U (.cdecl A' :: Γ) (esubst Subst.id e) at h'
  rwa [esubst_id] at h'

private theorem RetractEndpoints.subst {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {e : Expr} :
    ∀ {Γ₀ Γ : List LocalDecl} {σ : Subst},
      InertCtx t U Γ₀ →
      InertSubstCongr t U Γ₀ σ (fun i => elimIffRec (σ i)) Γ →
      (∀ i, RetractEndpoints t U Γ₀ (σ i)) →
      RetractEndpoints t U Γ e →
      RetractEndpoints t U Γ₀ (esubst σ e) := by
  induction e with
  | bvar i => intro _ _ _ _ _ hσ_ep _; exact hσ_ep i
  | forallE A B ihA ihB =>
    intro Γ₀ Γ σ hctx₀ S hσ_ep ⟨⟨u, hA_r⟩, hA_ep, ⟨v, hB_r⟩, hB_ep⟩
    have hA' : Derives t U .safe Γ₀ (esubst σ A) (elimIffRec (esubst σ A)) (.sort u) := by
      rw [elimIffRec_esubst]; exact S.congr hA_r
    have hσ_lift_col : (fun i => elimIffRec (σ.lift i)) = Subst.lift (fun i => elimIffRec (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j => exact elimIffRec_lift (σ j)
    have S' : InertSubstCongr t U (.cdecl (esubst σ A) :: Γ₀)
        σ.lift (fun i => elimIffRec (σ.lift i)) (.cdecl A :: Γ) := by
      rw [hσ_lift_col]; exact H.subst_congr_lift_cdecl S (hA_r.trans hA_r.symm)
    have hB' : Derives t U .safe (.cdecl (esubst σ A) :: Γ₀)
        (esubst σ.lift B) (elimIffRec (esubst σ.lift B)) (.sort v) := by
      rw [elimIffRec_esubst]; exact S'.congr hB_r
    have hσ_lift_ep : ∀ i, RetractEndpoints t U (.cdecl (esubst σ A) :: Γ₀) (σ.lift i) := by
      intro i; cases i with
      | zero => trivial
      | succ j => exact (hσ_ep j).weak H hctx₀ (.cdecl (esubst σ A))
    exact ⟨⟨u, hA'⟩, ihA hctx₀ S hσ_ep hA_ep, ⟨v, hB'⟩,
      ihB (.cdecl hctx₀ (hA'.trans hA'.symm)) S' hσ_lift_ep hB_ep⟩
  | sort | const | app | lam | letE | lit | proj => intro _ _ _ _ _ _ _; trivial

private theorem RetractEndpoints.inst_cdecl {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {A a b : Expr} {uA : VLevel}
    (hctx : InertCtx t U Γ) (hA : Derives t U .safe Γ A A (.sort uA))
    (ha1 : Derives t U .safe Γ a (elimIffRec a) A)
    (ha_ep : RetractEndpoints t U Γ a) (hb_ep : RetractEndpoints t U (.cdecl A :: Γ) b) :
    RetractEndpoints t U Γ (b.inst a) := by
  have S0 := H.subst_congr_of_self hctx (InertSubstSelf.id (t := t) (U := U) (Γ := Γ))
  have S1 := H.subst_congr_cons_cdecl S0 hA (by simpa [esubst_id] using ha1)
  have hcol : (fun i => elimIffRec (Subst.cons Subst.id a i)) = Subst.cons Subst.id (elimIffRec a) := by
    funext i; cases i <;> rfl
  have hσ_ep : ∀ i, RetractEndpoints t U Γ (Subst.cons Subst.id a i) := by
    intro i; cases i with | zero => exact ha_ep | succ _ => trivial
  rw [inst_eq_esubst, Subst.liftAt_zero]
  exact RetractEndpoints.subst H hctx (hcol ▸ S1) hσ_ep hb_ep

private theorem RetractEndpoints.inst_ldecl {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {A v b : Expr} {uA : VLevel}
    (hctx : InertCtx t U Γ) (hA : Derives t U .safe Γ A A (.sort uA))
    (hv1 : Derives t U .safe Γ v (elimIffRec v) A)
    (hv_ep : RetractEndpoints t U Γ v) (hb_ep : RetractEndpoints t U (.ldecl A v :: Γ) b) :
    RetractEndpoints t U Γ (b.inst v) := by
  have S1 := H.subst_congr_cons_ldecl_id hctx hA hv1
  have hcol : (fun i => elimIffRec (Subst.cons Subst.id v i)) = Subst.cons Subst.id (elimIffRec v) := by
    funext i; cases i <;> rfl
  have hσ_ep : ∀ i, RetractEndpoints t U Γ (Subst.cons Subst.id v i) := by
    intro i; cases i with | zero => exact hv_ep | succ _ => trivial
  rw [inst_eq_esubst, Subst.liftAt_zero]
  exact RetractEndpoints.subst H hctx (hcol ▸ S1) hσ_ep hb_ep

private theorem lift1_inst0 (B : Expr) : (B.liftN 1 1).inst (.bvar 0) 0 = B := by
  have go : ∀ (e : Expr) (k : Nat), (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
    intro e; induction e with
    | bvar i =>
      intro k; simp only [Expr.liftN, Lean4Lean.liftVar, Expr.inst, Expr.instVar]
      by_cases h1 : i < k + 1
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i < k
        · simp [h2]
        · have hik : i = k := by omega
          subst hik; simp
      · simp only [h1, ↓reduceIte]
        have hlt : ¬ (1 + i < k) := by omega
        have hne : 1 + i ≠ k := by omega
        simp [hlt, hne]
    | sort | const | lit => intro _; rfl
    | app _ _ ih1 ih2 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2]
    | lam _ _ ih1 ih2 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2]
    | forallE _ _ ih1 ih2 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2]
    | letE _ _ _ ih1 ih2 ih3 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2, ih3]
    | proj _ _ _ ih => intro k; simp [Expr.liftN, Expr.inst, ih]
  exact go B 0

private theorem RetractEndpoints.appN_not_forallE {t : Theory} {U : Nat} {Γ : List LocalDecl}
    (f : Expr) (xs : List Expr) (hf : ∀ A B, f ≠ .forallE A B) :
    RetractEndpoints t U Γ (f.appN xs) := by
  induction xs generalizing f with
  | nil => cases f <;> first | trivial | exact (hf _ _ rfl).elim
  | cons x xs ih => exact ih (.app f x) (fun _ _ h => by cases h)

private theorem retract_aux {t tSub : Theory} (H : HasIffRecElim t tSub) {U : Nat}
    {Γ : List LocalDecl} {x y T : Expr} (h : Derives t U .safe Γ x y T) :
    InertCtx t U Γ →
    (∀ {i A}, LocalTyLookup Γ i A →
      (∃ u, Derives t U .safe Γ A (elimIffRec A) (.sort u)) ∧ RetractEndpoints t U Γ A) →
    (∀ {i v A}, LocalValLookup Γ i v A →
      Derives t U .safe Γ v (elimIffRec v) A ∧ RetractEndpoints t U Γ v) →
    Derives t U .safe Γ x (elimIffRec x) T ∧
    Derives t U .safe Γ y (elimIffRec y) T ∧
    RetractEndpoints t U Γ x ∧
    RetractEndpoints t U Γ y ∧
    (∃ u, Derives t U .safe Γ T (elimIffRec T) (.sort u)) ∧
    RetractEndpoints t U Γ T := by
  induction h with
  | bvar hv =>
    intro _ hty _
    obtain ⟨hTr, hTep⟩ := hty hv
    exact ⟨.bvar hv, .bvar hv, trivial, trivial, hTr, hTep⟩
  | bvarZeta hv =>
    intro _ hty hval
    obtain ⟨hTr, hTep⟩ := hty (LocalValLookup.toTyLookup hv)
    obtain ⟨hvr, hvep⟩ := hval hv
    exact ⟨(Derives.bvarZeta hv).trans (Derives.bvarZeta hv).symm, hvr, trivial, hvep, hTr, hTep⟩
  | symm _ ih =>
    intro hctx hty hval
    obtain ⟨h1, h2, e1, e2, hTr, hTep⟩ := ih hctx hty hval
    exact ⟨h2, h1, e2, e1, hTr, hTep⟩
  | trans _ _ ih₁ ih₂ =>
    intro hctx hty hval
    obtain ⟨h1, _, e1, _, hTr, hTep⟩ := ih₁ hctx hty hval
    obtain ⟨_, h2, _, e2, _, _⟩ := ih₂ hctx hty hval
    exact ⟨h1, h2, e1, e2, hTr, hTep⟩
  | @sortDF Γ l₁ l₂ wf₁ wf₂ eq =>
    intro _ _ _
    have hsucc_eq : Derives t U .safe Γ (.sort l₂.succ) (.sort l₁.succ) (.sort l₂.succ.succ) :=
      Derives.sortDF wf₂ wf₁ (funext fun e => congrArg Nat.succ (congrFun eq.symm e))
    exact ⟨.sortDF wf₁ wf₁ rfl, Derives.defeqDF hsucc_eq (.sortDF wf₂ wf₂ rfl),
      trivial, trivial, ⟨_, .sortDF wf₁ wf₁ rfl⟩, trivial⟩
  | @constDF Γ c ci ls₁ ls₂ hit hsafe htywf wfl₁ wfl₂ len heq =>
    intro hctx _ _
    have hty_fix : elimIffRec (ci.type.instL ls₁) = ci.type.instL ls₁ := by
      rw [elimIffRec_instL, H.const_types_no_iffRec hit]
    obtain ⟨uT, hTy0⟩ := H.const_formed hit hsafe wfl₁ len
    have hTy : Derives t U .safe Γ (ci.type.instL ls₁) (ci.type.instL ls₁) (.sort uT) := by
      simpa [Expr.liftN, ((H.closed_t.type_closed hit).instL _).liftN_eq (Nat.zero_le _)] using
        (weakMany H.closed_t hTy0 Γ)
    have hTep := RetractEndpoints.of_fixed H hctx hTy hty_fix
    by_cases hc : c = recName iffName
    · subst hc
      have hci : ci = iffRecInfo := Option.some.inj ((H.same_visible ▸ hit).symm.trans H.iff_rec)
      subst hci
      cases ls₁ with
      | nil => cases len
      | cons l₁ r₁ =>
        cases r₁ with
        | cons _ _ => cases len
        | nil =>
          cases ls₂ with
          | nil => cases heq
          | cons l₂ r₂ =>
            cases r₂ with
            | cons _ _ => cases heq with | cons _ htail => cases htail
            | nil =>
              cases heq with
              | cons hl _ =>
                have h1 := H.iffRec_eq_term (U := U) (Γ := Γ) (wfl₁ l₁ (List.Mem.head _))
                have hconst := Derives.constDF (Γ := Γ) hit hsafe htywf wfl₁ wfl₂ len (.cons hl .nil)
                have h2_term : Derives t U .safe Γ (iffRecTerm l₁) (iffRecTerm l₂) (iffRecType.instL [l₁]) :=
                  (H.iffRecTerm_congr (wfl₁ l₁ (List.Mem.head _)) (wfl₂ l₂ (List.Mem.head _)) hl).weakenTheory H.grows
                have h2 := hconst.symm.trans (h1.trans h2_term)
                rw [elimIffRec_iffRec, elimIffRec_iffRec]
                exact ⟨h1, h2, trivial, trivial, ⟨uT, by rw [hty_fix]; exact hTy⟩, hTep⟩
    · rw [elimIffRec_const_ne hc ls₁, elimIffRec_const_ne hc ls₂]
      have hconst := Derives.constDF (Γ := Γ) hit hsafe htywf wfl₁ wfl₂ len heq
      exact ⟨hconst.trans hconst.symm, hconst.symm.trans hconst, trivial, trivial,
        ⟨uT, by rw [hty_fix]; exact hTy⟩, hTep⟩
  | @appDF Γ f f' a a' A B hf ha ihf iha =>
    intro hctx hty hval
    obtain ⟨hf1, hf2, _, _, _, hPi_ep⟩ := ihf hctx hty hval
    obtain ⟨ha1, ha2, ha_ep, _, _, _⟩ := iha hctx hty hval
    obtain ⟨⟨uA, hA_r⟩, _, ⟨vB, hB_r⟩, hB_ep⟩ := hPi_ep
    have hA := hA_r.trans hA_r.symm
    have hB := hB_r.trans hB_r.symm
    have hBa : Derives t U .safe Γ (B.inst a) (B.inst a') (.sort vB) :=
      InertDerives.inst_congr_type hA ha hB
    have hBa_r : Derives t U .safe Γ (B.inst a) (elimIffRec (B.inst a)) (.sort vB) := by
      rw [elimIffRec_inst]
      exact (hB_r.inst_cdecl H.closed_t (ha.trans ha.symm)).trans
        (InertDerives.inst_congr_type hA ha1 (hB_r.symm.trans hB_r))
    exact ⟨Derives.appDF hf1 ha1, Derives.defeqDF hBa.symm (Derives.appDF hf2 ha2),
      trivial, trivial, ⟨vB, hBa_r⟩, RetractEndpoints.inst_cdecl H hctx hA ha1 ha_ep hB_ep⟩
  | @lamDF Γ A A' u b b' B hA hb ihA ihb =>
    intro hctx hty hval
    obtain ⟨hA1, hA2, hA_ep, _, _, _⟩ := ihA hctx hty hval
    have hAl := hA.trans hA.symm
    have hctxA : InertCtx t U (.cdecl A :: Γ) := .cdecl hctx hAl
    have htyA : ∀ {i T}, LocalTyLookup (.cdecl A :: Γ) i T →
        (∃ w, Derives t U .safe (.cdecl A :: Γ) T (elimIffRec T) (.sort w)) ∧
        RetractEndpoints t U (.cdecl A :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroC => exact ⟨⟨u, by rw [elimIffRec_lift]; exact hA1.weak H.closed_t _⟩, hA_ep.weak H hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [elimIffRec_lift]; exact hw.weak H.closed_t _⟩, hep.weak H hctx _⟩
    have hvalA : ∀ {i v T}, LocalValLookup (.cdecl A :: Γ) i v T →
        Derives t U .safe (.cdecl A :: Γ) v (elimIffRec v) T ∧ RetractEndpoints t U (.cdecl A :: Γ) v := by
      intro i v T hv; cases hv with
      | succ hv' =>
        obtain ⟨h1, hep⟩ := hval hv'
        exact ⟨by rw [elimIffRec_lift]; exact h1.weak H.closed_t _, hep.weak H hctx _⟩
    obtain ⟨hb1, hb2, _, _, ⟨vB, hB_r⟩, hB_ep⟩ := ihb hctxA htyA hvalA
    have hlam2 := Derives.lamDF hA2 ((TypePath.one hA).change_cdecl H.closed_t hb2)
    have hPi_eq : Derives t U .safe Γ (.forallE A' B) (.forallE A B) (.sort (u.imax vB)) :=
      Derives.forallEDF hA.symm ((TypePath.one hA).change_cdecl H.closed_t (hB_r.trans hB_r.symm))
    exact ⟨Derives.lamDF hA1 hb1, Derives.defeqDF hPi_eq hlam2,
      trivial, trivial, ⟨_, Derives.forallEDF hA1 hB_r⟩, ⟨⟨u, hA1⟩, hA_ep, ⟨vB, hB_r⟩, hB_ep⟩⟩
  | @forallEDF Γ A A' u B B' v hA hB ihA ihB =>
    intro hctx hty hval
    obtain ⟨hA1, hA2, hA_ep, hA'_ep, _, _⟩ := ihA hctx hty hval
    have hAl := hA.trans hA.symm
    have hctxA : InertCtx t U (.cdecl A :: Γ) := .cdecl hctx hAl
    have htyA : ∀ {i T}, LocalTyLookup (.cdecl A :: Γ) i T →
        (∃ w, Derives t U .safe (.cdecl A :: Γ) T (elimIffRec T) (.sort w)) ∧
        RetractEndpoints t U (.cdecl A :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroC => exact ⟨⟨u, by rw [elimIffRec_lift]; exact hA1.weak H.closed_t _⟩, hA_ep.weak H hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [elimIffRec_lift]; exact hw.weak H.closed_t _⟩, hep.weak H hctx _⟩
    have hvalA : ∀ {i v' T}, LocalValLookup (.cdecl A :: Γ) i v' T →
        Derives t U .safe (.cdecl A :: Γ) v' (elimIffRec v') T ∧ RetractEndpoints t U (.cdecl A :: Γ) v' := by
      intro i v' T hv; cases hv with
      | succ hv' =>
        obtain ⟨h1, hep⟩ := hval hv'
        exact ⟨by rw [elimIffRec_lift]; exact h1.weak H.closed_t _, hep.weak H hctx _⟩
    obtain ⟨hB1, hB2, hB_ep, hB'_ep, _, _⟩ := ihB hctxA htyA hvalA
    have hB2' := (TypePath.one hA).change_cdecl H.closed_t hB2
    have hB'_ep' := hB'_ep.change_cdecl H hctx hA
    have ⟨_, hSort⟩ := H.validity (Derives.forallEDF hA hB) hctx
    exact ⟨Derives.forallEDF hA1 hB1, Derives.forallEDF hA2 hB2',
      ⟨⟨u, hA1⟩, hA_ep, ⟨v, hB1⟩, hB_ep⟩, ⟨⟨u, hA2⟩, hA'_ep, ⟨v, hB2'⟩, hB'_ep'⟩,
      ⟨_, hSort⟩, trivial⟩
  | defeqDF hAB _ ihAB ihe =>
    intro hctx hty hval
    obtain ⟨_, hB_r, _, hB_ep, _, _⟩ := ihAB hctx hty hval
    obtain ⟨hx1, hy1, ex1, ey1, _, _⟩ := ihe hctx hty hval
    exact ⟨Derives.defeqDF hAB hx1, Derives.defeqDF hAB hy1, ex1, ey1, ⟨_, hB_r⟩, hB_ep⟩
  | @beta Γ A b a B hb ha ihb iha =>
    intro hctx hty hval
    obtain ⟨ha1, _, ha_ep, _, ⟨uA, hA_r⟩, hA_ep⟩ := iha hctx hty hval
    have hAl := hA_r.trans hA_r.symm
    have hctxA : InertCtx t U (.cdecl A :: Γ) := .cdecl hctx hAl
    have htyA : ∀ {i T}, LocalTyLookup (.cdecl A :: Γ) i T →
        (∃ w, Derives t U .safe (.cdecl A :: Γ) T (elimIffRec T) (.sort w)) ∧
        RetractEndpoints t U (.cdecl A :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroC => exact ⟨⟨uA, by rw [elimIffRec_lift]; exact hA_r.weak H.closed_t _⟩, hA_ep.weak H hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [elimIffRec_lift]; exact hw.weak H.closed_t _⟩, hep.weak H hctx _⟩
    have hvalA : ∀ {i v T}, LocalValLookup (.cdecl A :: Γ) i v T →
        Derives t U .safe (.cdecl A :: Γ) v (elimIffRec v) T ∧ RetractEndpoints t U (.cdecl A :: Γ) v := by
      intro i v T hv; cases hv with
      | succ hv' =>
        obtain ⟨h1, hep⟩ := hval hv'
        exact ⟨by rw [elimIffRec_lift]; exact h1.weak H.closed_t _, hep.weak H hctx _⟩
    obtain ⟨hb1, _, hb_ep, _, ⟨vB, hB_r⟩, hB_ep⟩ := ihb hctxA htyA hvalA
    have h1 := Derives.appDF (Derives.lamDF hA_r hb1) ha1
    have h2 : Derives t U .safe Γ (b.inst a) (elimIffRec (b.inst a)) (B.inst a) := by
      rw [elimIffRec_inst]
      have hb_inst := hb1.inst_cdecl H.closed_t ha
      have ha_congr := InertDerives.inst_congr hAl ha1 (hb1.symm.trans hb1) (hB_r.trans hB_r.symm)
      exact hb_inst.trans ha_congr
    have hBa_r : Derives t U .safe Γ (B.inst a) (elimIffRec (B.inst a)) (.sort vB) := by
      rw [elimIffRec_inst]
      exact (hB_r.inst_cdecl H.closed_t ha).trans
        (InertDerives.inst_congr_type hAl ha1 (hB_r.symm.trans hB_r))
    exact ⟨h1, h2, trivial, RetractEndpoints.inst_cdecl H hctx hAl ha1 ha_ep hb_ep,
      ⟨vB, hBa_r⟩, RetractEndpoints.inst_cdecl H hctx hAl ha1 ha_ep hB_ep⟩
  | @eta Γ A B f hf ihf =>
    intro hctx hty hval
    obtain ⟨hf1, _, hf_ep, _, ⟨wPi, hPi_r⟩, hPi_ep⟩ := ihf hctx hty hval
    have ⟨⟨uA, hA_r⟩, _, _, _⟩ := hPi_ep
    have hbody_r : Derives t U .safe (.cdecl A :: Γ)
        (.app f.lift (.bvar 0)) (.app (elimIffRec f).lift (.bvar 0)) B := by
      have hfw : Derives t U .safe (.cdecl A :: Γ) f.lift (elimIffRec f).lift
          (.forallE A.lift (B.liftN 1 1)) := by
        simpa [Expr.lift, Expr.liftN] using hf1.weak H.closed_t (.cdecl A)
      have happ := Derives.appDF hfw (.bvar .zeroC)
      simpa [lift1_inst0] using happ
    exact ⟨by simpa [elimIffRec, elimIffRec_lift] using Derives.lamDF hA_r hbody_r, hf1,
      trivial, hf_ep, ⟨wPi, hPi_r⟩, hPi_ep⟩
  | proofIrrel hp h1 h2 ihp ih1 ih2 =>
    intro hctx hty hval
    obtain ⟨hP_r, _, hP_ep, _, _, _⟩ := ihp hctx hty hval
    obtain ⟨hp1, _, ep1, _, _, _⟩ := ih1 hctx hty hval
    obtain ⟨hq1, _, eq1, _, _, _⟩ := ih2 hctx hty hval
    exact ⟨hp1, hq1, ep1, eq1, ⟨_, hP_r⟩, hP_ep⟩
  | delta hit _ hval => have hnone := H.no_delta hit; rw [hval] at hnone; cases hnone
  | @extra Γ df ls law hsafe hlhswf hrhswf htywf wfl len =>
    intro hctx _ _
    have heqn := Derives.extra (t := t) (U := U) (safety := .safe) (Γ := Γ)
      law hsafe hlhswf hrhswf htywf wfl len
    rcases H.eqns_split df law with hsub | rfl
    · obtain ⟨hlhs, hrhs, hty⟩ := H.sub_eqns_no_iffRec df hsub
      obtain ⟨uT, hTy0⟩ := H.sub_eqns_type_formed hsub hsafe wfl len
      have hTy : Derives t U .safe Γ (df.type.instL ls) (df.type.instL ls) (.sort uT) := by
        simpa [Expr.liftN, ((H.closed_t.eqn_closed law).2.2.instL _).liftN_eq (Nat.zero_le _)] using
          (weakMany H.closed_t hTy0 Γ)
      have hfixL : elimIffRec (df.lhs.instL ls) = df.lhs.instL ls := by rw [elimIffRec_instL, hlhs]
      have hfixR : elimIffRec (df.rhs.instL ls) = df.rhs.instL ls := by rw [elimIffRec_instL, hrhs]
      have hfixT : elimIffRec (df.type.instL ls) = df.type.instL ls := by rw [elimIffRec_instL, hty]
      have hep := RevisionProducts.endpoints H.closed_t H.products heqn (H.ctx_values hctx)
      exact ⟨by rw [hfixL]; exact heqn.trans heqn.symm,
        by rw [hfixR]; exact heqn.symm.trans heqn,
        RetractEndpoints.of_fixed_parts H hctx hep.1 hfixL,
        RetractEndpoints.of_fixed_parts H hctx hep.2 hfixR,
        ⟨uT, by rw [hfixT]; exact hTy⟩,
        RetractEndpoints.of_fixed H hctx hTy hfixT⟩
    · cases ls with
      | nil => cases len
      | cons l rest =>
        cases rest with
        | cons _ _ => cases len
        | nil =>
          have hl : l.WF U := wfl l (List.Mem.head _)
          have hfixR : elimIffRec (iffIotaEqn.rhs.instL [l]) = iffIotaEqn.rhs.instL [l] := by
            rw [elimIffRec_instL, elimIffRec_eq_of_not_mentions (by decide)]
          have hfixT : elimIffRec (iffIotaEqn.type.instL [l]) = iffIotaEqn.type.instL [l] := by
            rw [elimIffRec_instL, elimIffRec_eq_of_not_mentions (by decide)]
          have hsub_iota := (H.iffIota_in_sub (U := U) (Γ := Γ) hl).weakenTheory H.grows
          rw [hfixR, hfixT] at hsub_iota
          obtain ⟨uT, hTy⟩ := H.iffIota_type_formed (U := U) (Γ := Γ) hl
          exact ⟨heqn.trans hsub_iota.symm, by rw [hfixR]; exact heqn.symm.trans heqn,
            trivial, trivial, ⟨uT, by rw [hfixT]; exact hTy⟩,
            RetractEndpoints.of_fixed H hctx hTy hfixT⟩
  | @letDF Γ A A' u v v' b b' B hA hv hb ihA ihv ihb =>
    intro hctx hty hval
    obtain ⟨hA1, hA2, hA_ep, _, _, _⟩ := ihA hctx hty hval
    obtain ⟨hv1, hv2, hv_ep, _, _, _⟩ := ihv hctx hty hval
    have hAl := hA.trans hA.symm; have hvl := hv.trans hv.symm
    have hctxL : InertCtx t U (.ldecl A v :: Γ) := .ldecl hctx hAl hvl
    have htyL : ∀ {i T}, LocalTyLookup (.ldecl A v :: Γ) i T →
        (∃ w, Derives t U .safe (.ldecl A v :: Γ) T (elimIffRec T) (.sort w)) ∧
        RetractEndpoints t U (.ldecl A v :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroL => exact ⟨⟨u, by rw [elimIffRec_lift]; exact hA1.weak H.closed_t _⟩, hA_ep.weak H hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [elimIffRec_lift]; exact hw.weak H.closed_t _⟩, hep.weak H hctx _⟩
    have hvalL : ∀ {i w T}, LocalValLookup (.ldecl A v :: Γ) i w T →
        Derives t U .safe (.ldecl A v :: Γ) w (elimIffRec w) T ∧ RetractEndpoints t U (.ldecl A v :: Γ) w := by
      intro i w T hlk; cases hlk with
      | zero => exact ⟨by rw [elimIffRec_lift]; exact hv1.weak H.closed_t _, hv_ep.weak H hctx _⟩
      | succ hlk' =>
        obtain ⟨h1, hep⟩ := hval hlk'
        exact ⟨by rw [elimIffRec_lift]; exact h1.weak H.closed_t _, hep.weak H hctx _⟩
    obtain ⟨hb1, hb2, _, _, ⟨wB, hB_r⟩, hB_ep⟩ := ihb hctxL htyL hvalL
    have h1 := Derives.letDF hA1 hv1 hb1
    have hlet2 := Derives.letDF hA2 (Derives.defeqDF hA hv2) (H.change_ldecl hA hv hb2)
    have hB_v_v' : Derives t U .safe Γ (B.inst v) (B.inst v') (.sort wB) :=
      H.inst_congr_type_ldecl hAl hv (hB_r.trans hB_r.symm)
    have hBv_r : Derives t U .safe Γ (B.inst v) (elimIffRec (B.inst v)) (.sort wB) := by
      rw [elimIffRec_inst]
      exact (hB_r.inst_ldecl H.closed_t hvl).trans
        (H.inst_congr_type_ldecl hAl hv1 (hB_r.symm.trans hB_r))
    exact ⟨h1, Derives.defeqDF hB_v_v'.symm hlet2,
      trivial, trivial, ⟨wB, hBv_r⟩, RetractEndpoints.inst_ldecl H hctx hAl hv1 hv_ep hB_ep⟩
  | @zeta Γ A v b B hv hb ihv ihb =>
    intro hctx hty hval
    obtain ⟨hv1, _, hv_ep, _, ⟨uA, hA_r⟩, hA_ep⟩ := ihv hctx hty hval
    have hAl := hA_r.trans hA_r.symm
    have hctxL : InertCtx t U (.ldecl A v :: Γ) := .ldecl hctx hAl hv
    have htyL : ∀ {i T}, LocalTyLookup (.ldecl A v :: Γ) i T →
        (∃ w, Derives t U .safe (.ldecl A v :: Γ) T (elimIffRec T) (.sort w)) ∧
        RetractEndpoints t U (.ldecl A v :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroL => exact ⟨⟨uA, by rw [elimIffRec_lift]; exact hA_r.weak H.closed_t _⟩, hA_ep.weak H hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [elimIffRec_lift]; exact hw.weak H.closed_t _⟩, hep.weak H hctx _⟩
    have hvalL : ∀ {i w T}, LocalValLookup (.ldecl A v :: Γ) i w T →
        Derives t U .safe (.ldecl A v :: Γ) w (elimIffRec w) T ∧ RetractEndpoints t U (.ldecl A v :: Γ) w := by
      intro i w T hlk; cases hlk with
      | zero => exact ⟨by rw [elimIffRec_lift]; exact hv1.weak H.closed_t _, hv_ep.weak H hctx _⟩
      | succ hlk' =>
        obtain ⟨h1, hep⟩ := hval hlk'
        exact ⟨by rw [elimIffRec_lift]; exact h1.weak H.closed_t _, hep.weak H hctx _⟩
    obtain ⟨hb1, _, hb_ep, _, ⟨wB, hB_r⟩, hB_ep⟩ := ihb hctxL htyL hvalL
    have h1 := Derives.letDF hA_r hv1 hb1
    have h2 : Derives t U .safe Γ (b.inst v) (elimIffRec (b.inst v)) (B.inst v) := by
      rw [elimIffRec_inst]
      have hz1 := Derives.zeta hv hb
      have hlet := Derives.letDF hAl hv1 hb1
      have hz2 := Derives.zeta (hv1.symm.trans hv1) (H.change_ldecl_val hv1 (hb1.symm.trans hb1))
      have hB_vv := H.inst_congr_type_ldecl hAl hv1 (hB_r.trans hB_r.symm)
      exact hz1.symm.trans (hlet.trans (Derives.defeqDF hB_vv.symm hz2))
    have hBv_r : Derives t U .safe Γ (B.inst v) (elimIffRec (B.inst v)) (.sort wB) := by
      rw [elimIffRec_inst]
      exact (hB_r.inst_ldecl H.closed_t hv).trans
        (H.inst_congr_type_ldecl hAl hv1 (hB_r.symm.trans hB_r))
    exact ⟨h1, h2, trivial, RetractEndpoints.inst_ldecl H hctx hAl hv1 hv_ep hb_ep,
      ⟨wB, hBv_r⟩, RetractEndpoints.inst_ldecl H hctx hAl hv1 hv_ep hB_ep⟩
  | @natLitDF Γ n hit hnatT ih =>
    intro hctx hty hval
    obtain ⟨_, _, hrep, _, hTr, hTep⟩ := ih hctx hty hval
    have hnat := Derives.natLitDF hit hnatT
    simp only [elimIffRec, elimIffRec_natLitToConstructor]
    exact ⟨hnat.trans hnat.symm, hnat.symm.trans hnat, trivial, hrep, hTr, hTep⟩
  | strLitDF rev => rw [H.rev_t] at rev; cases rev
  | @projDF Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
      i ls params indices s₁ s₂ fieldLvl fieldTy ΓT ΔC lT vT BC rTys stepDoms stepBodies finalBody
      grant hl hlc arity hHead hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope hSort hObj
      hrTys hDoms hBodies hr0 hsteps hnext hDep hfinal hField hguard _ _ ihObj _ ihField =>
    intro hctx hty hval
    obtain ⟨hs1, hs2, _, _, _, _⟩ := ihObj hctx hty hval
    obtain ⟨hf1, _, hf_ep, _, _, _⟩ := ihField hctx hty hval
    have hproj1 : Derives t U .safe Γ (.proj tn i s₁) (.proj tn i (elimIffRec s₁)) fieldTy :=
      Derives.projDF grant hl hlc arity hHead hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
        hSort hs1 hrTys hDoms hBodies hr0 hsteps hnext hDep hfinal hField hguard
    have hproj12 : Derives t U .safe Γ (.proj tn i s₁) (.proj tn i (elimIffRec s₂)) fieldTy :=
      Derives.projDF grant hl hlc arity hHead hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
        hSort (hObj.trans hs2) hrTys hDoms hBodies hr0 hsteps hnext hDep hfinal hField hguard
    have hproj_orig : Derives t U .safe Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy :=
      Derives.projDF grant hl hlc arity hHead hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
        hSort hObj hrTys hDoms hBodies hr0 hsteps hnext hDep hfinal hField hguard
    exact ⟨hproj1, hproj_orig.symm.trans hproj12, trivial, trivial, ⟨fieldLvl, hf1⟩, hf_ep⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihProj ihVal =>
    intro hctx hty hval
    obtain ⟨hp1, _, _, _, _, _⟩ := ihProj hctx hty hval
    obtain ⟨hv1, _, ev1, _, hTr, hTep⟩ := ihVal hctx hty hval
    exact ⟨hp1, hv1, trivial, ev1, hTr, hTep⟩
  | structEta _ _ _ _ _ _ _ _ ihObj ihFields =>
    intro hctx hty hval
    obtain ⟨ho1, _, eo1, _, hTr, hTep⟩ := ihObj hctx hty hval
    obtain ⟨hf1, _, _, _, _, _⟩ := ihFields hctx hty hval
    exact ⟨ho1, hf1, eo1, RetractEndpoints.appN_not_forallE _ _ (fun _ _ h => by cases h), hTr, hTep⟩
  | unique _ _ _ _ ihx ihy _ =>
    intro hctx hty hval
    obtain ⟨hx1, _, ex1, _, hTr, hTep⟩ := ihx hctx hty hval
    obtain ⟨hy1, _, ey1, _, _, _⟩ := ihy hctx hty hval
    exact ⟨hx1, hy1, ex1, ey1, hTr, hTep⟩

private theorem ctx_vals_and_subst {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    (∀ {i A}, LocalTyLookup Γ i A →
      (∃ u, Derives t U .safe Γ A (elimIffRec A) (.sort u)) ∧ RetractEndpoints t U Γ A) ∧
    (∀ {i v A}, LocalValLookup Γ i v A →
      Derives t U .safe Γ v (elimIffRec v) A ∧ RetractEndpoints t U Γ v) ∧
    InertSubstSelf t U Γ Subst.id (mapCtx elimIffRec Γ) := by
  induction hctx with
  | nil =>
    refine ⟨?_, ?_, InertSubstSelf.mk ?_ ?_⟩
    · intro _ _ h; cases h
    · intro _ _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ _ h; cases h
  | @cdecl Γ A u hprev hA ih =>
    obtain ⟨hty, hval, hS⟩ := ih
    obtain ⟨hA_r, _, hA_ep, _, _, _⟩ := H.retract_aux hA hprev hty hval
    refine ⟨?_, ?_, InertSubstSelf.mk ?_ ?_⟩
    · intro i T hlk; cases hlk with
      | zeroC => exact ⟨⟨u, by rw [elimIffRec_lift]; exact hA_r.weak H.closed_t _⟩, hA_ep.weak H hprev _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [elimIffRec_lift]; exact hw.weak H.closed_t _⟩, hep.weak H hprev _⟩
    · intro i v T hv; cases hv with
      | succ hv' =>
        obtain ⟨h1, hep⟩ := hval hv'
        exact ⟨by rw [elimIffRec_lift]; exact h1.weak H.closed_t _, hep.weak H hprev _⟩
    · intro i T hlk; rw [esubst_id]; cases hlk with
      | zeroC => exact Derives.defeqDF (hA_r.weak H.closed_t (.cdecl A)) (.bvar .zeroC)
      | succ hlk' =>
        have hw := (hS.bvar hlk').weak H.closed_t (.cdecl A)
        rw [esubst_id] at hw
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using hw
    · intro i v T hv; rw [esubst_id, esubst_id]; cases hv with
      | succ hv' =>
        have hw := (hS.bvarZeta hv').weak H.closed_t (.cdecl A)
        rw [esubst_id, esubst_id] at hw
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using hw
  | @ldecl Γ A v u hprev hA hv ih =>
    obtain ⟨hty, hval, hS⟩ := ih
    obtain ⟨hA_r, _, hA_ep, _, _, _⟩ := H.retract_aux hA hprev hty hval
    obtain ⟨hv_r, _, hv_ep, _, _, _⟩ := H.retract_aux hv hprev hty hval
    refine ⟨?_, ?_, InertSubstSelf.mk ?_ ?_⟩
    · intro i T hlk; cases hlk with
      | zeroL => exact ⟨⟨u, by rw [elimIffRec_lift]; exact hA_r.weak H.closed_t _⟩, hA_ep.weak H hprev _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [elimIffRec_lift]; exact hw.weak H.closed_t _⟩, hep.weak H hprev _⟩
    · intro i w T hlk; cases hlk with
      | zero => exact ⟨by rw [elimIffRec_lift]; exact hv_r.weak H.closed_t _, hv_ep.weak H hprev _⟩
      | succ hlk' =>
        obtain ⟨h1, hep⟩ := hval hlk'
        exact ⟨by rw [elimIffRec_lift]; exact h1.weak H.closed_t _, hep.weak H hprev _⟩
    · intro i T hlk; rw [esubst_id]; cases hlk with
      | zeroL => exact Derives.defeqDF (hA_r.weak H.closed_t (.ldecl A v)) (.bvar .zeroL)
      | succ hlk' =>
        have hw := (hS.bvar hlk').weak H.closed_t (.ldecl A v)
        rw [esubst_id] at hw
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using hw
    · intro i w T hlk; rw [esubst_id, esubst_id]; cases hlk with
      | zero =>
        exact Derives.defeqDF (hA_r.weak H.closed_t (.ldecl A v))
          ((Derives.bvarZeta .zero).trans (hv_r.weak H.closed_t (.ldecl A v)))
      | succ hlk' =>
        have hw := (hS.bvarZeta hlk').weak H.closed_t (.ldecl A v)
        rw [esubst_id, esubst_id] at hw
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using hw

/-- Compositional conservative retraction: any `.v438` theory satisfying `HasIffRecElim t tSub`
retracts conservatively onto `tSub` via `elimIffRec`. -/
public theorem retraction {t tSub : Theory} (H : HasIffRecElim t tSub) (U : Nat) :
    ConservativeRetraction t tSub U elimIffRec where
  closed := H.closed_t
  products := H.products
  forward := H.forward U
  backward hctx h := by
    have hS := (H.ctx_vals_and_subst hctx).2.2
    simpa [esubst_id] using H.subst_self (h.weakenTheory H.grows) hS
  retract_formed hctx hA := by
    obtain ⟨hty, hval, _⟩ := H.ctx_vals_and_subst hctx
    exact TypePath.one (H.retract_aux hA hctx hty hval).1

/-- Transfer `forallE ≠ const.appN` disjointness along `HasIffRecElim` for any head `c ≠ Iff.rec`. -/
public theorem transfer_forallE_appN_const_false {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {A B : Expr} {c : Name} {ls : List VLevel} {xs : List Expr}
    (hc : c ≠ recName iffName)
    (hu : ∀ {Γ' A' B' xs'}, InertCtx tSub U Γ' →
      ¬ TypePath tSub U .safe Γ' (.forallE A' B') ((Expr.const c ls).appN xs'))
    (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.forallE A B) ((Expr.const c ls).appN xs) := by
  intro p
  have p' := (H.forward U).map_path p
  rw [(H.forward U).map_forallE, elimIffRec_appN, elimIffRec_const_ne hc] at p'
  exact hu ((H.forward U).map_ctx hctx) p'

/-- Transfer `Sort ≠ const.appN` disjointness along `HasIffRecElim` for any head `c ≠ Iff.rec`. -/
public theorem transfer_sort_appN_const_false {t tSub : Theory} (H : HasIffRecElim t tSub)
    {U : Nat} {Γ : List LocalDecl} {l : VLevel} {c : Name} {ls : List VLevel} {xs : List Expr}
    (hc : c ≠ recName iffName)
    (hu : ∀ {Γ' l' xs'}, InertCtx tSub U Γ' →
      ¬ TypePath tSub U .safe Γ' (.sort l') ((Expr.const c ls).appN xs'))
    (hctx : InertCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort l) ((Expr.const c ls).appN xs) := by
  intro p
  have p' := (H.forward U).map_path p
  rw [(H.forward U).map_sort, elimIffRec_appN, elimIffRec_const_ne hc] at p'
  exact hu ((H.forward U).map_ctx hctx) p'

end HasIffRecElim

/-! ## 3. Concrete positive controls: `iffSignature`, real `iffTheory` (`iffNew`), and `andSignature` -/

/-- Equation-free `.v438` signature for `Iff` with BOTH `projections = true` and `eta = true`. -/
def iffSignature : Theory := Revision.signature Theory.empty iffRequest

/-- The actual `.v438` `Iff` history (including `Iff.rec`'s iota computation equation,
`projections = true`, and `eta = true`). Definitionally equal to `admitted CanonicalGroupReplay.iffNew`. -/
def iffTheory : Theory := admitted iffRequest

set_option maxHeartbeats 1500000 in
theorem iff_checkFamily :
    Revision.Core.checkFamily (AxiomPolicy.standard) Theory.empty [] 60 iffRequest = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem iff_checkBlock :
    Revision.Core.checkBlock AxiomPolicy.standard Theory.empty [] 60 iffRequest = true := by
  decide +kernel

theorem iffSignature_valid : iffSignature.Valid := by
  have hfam := Revision.Core.family_sound (eqL := []) (fun _ m => nomatch m) iff_checkFamily
  exact hfam.valid Theory.init

theorem iffTheory_history : Revision.History AxiomPolicy.standard iffTheory :=
  .step .empty (Revision.Core.block_sound Theory.init (eqL := []) (fun _ m => nomatch m) iff_checkBlock)

private def iffRank (n : Name) : Nat :=
  if nameEqB n iffName then 0
  else if nameEqB n iffIntroName then 1
  else 2

private theorem iffRequest_records_eq :
    iffRequest.records = [iffIndInfo, iffIntroInfo, iffRecInfo] := rfl

private theorem iffSignature_visible_lookup {c : Name} {ci : ConstInfo}
    (hit : iffSignature.visible.lookup c = some ci) :
    (c = iffName ∧ ci = iffIndInfo) ∨
    (c = iffIntroName ∧ ci = iffIntroInfo) ∨
    (c = recName iffName ∧ ci = iffRecInfo) := by
  change (if c = recName iffName then some iffRecInfo
    else if c = iffIntroName then some iffIntroInfo
    else if c = iffName then some iffIndInfo
    else none).map ConstInfo.hideProof = some ci at hit
  by_cases h3 : c = recName iffName
  · subst h3; simp only [ite_true, Option.map_some, Option.some.injEq] at hit
    exact Or.inr (Or.inr ⟨rfl, hit.symm⟩)
  · simp only [h3, ite_false] at hit
    by_cases h2 : c = iffIntroName
    · subst h2; simp only [ite_true, Option.map_some, Option.some.injEq] at hit
      exact Or.inr (Or.inl ⟨rfl, hit.symm⟩)
    · simp only [h2, ite_false] at hit
      by_cases h1 : c = iffName
      · subst h1; simp only [ite_true, Option.map_some, Option.some.injEq] at hit
        exact Or.inl ⟨rfl, hit.symm⟩
      · simp [h1] at hit

private theorem iffSignature_lookup_ind : iffSignature.visible.lookup iffName = some iffIndInfo := by
  change ((iffRequest.records.foldl Env.extend Env.empty).lookup iffName).map ConstInfo.hideProof = some iffIndInfo
  rw [iffRequest_records_eq, ← Check.extendN_eq]; rfl

private theorem iffSignature_lookup_intro : iffSignature.visible.lookup iffIntroName = some iffIntroInfo := by
  change ((iffRequest.records.foldl Env.extend Env.empty).lookup iffIntroName).map ConstInfo.hideProof = some iffIntroInfo
  rw [iffRequest_records_eq, ← Check.extendN_eq]; rfl

private theorem iffSignature_lookup_rec : iffSignature.visible.lookup (recName iffName) = some iffRecInfo := by
  change ((iffRequest.records.foldl Env.extend Env.empty).lookup (recName iffName)).map ConstInfo.hideProof = some iffRecInfo
  rw [iffRequest_records_eq, ← Check.extendN_eq]; rfl

/-- `iffSignature` (with BOTH `projections = true` and `eta = true`) is a `PropStructTheory`. -/
public theorem iffSignature_propStruct : PropStructTheory iffSignature where
  revision := rfl
  closed := iffSignature_valid.hidden
  no_delta {_ _} hit := by
    rcases iffSignature_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  no_equations _ h := by rcases h with ⟨_, hreg, _⟩; cases hreg
  ranked := by
    refine ⟨iffRank, 3, ?_, ?_, ?_⟩
    · intro c ci hit
      rcases iffSignature_visible_lookup hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact Nat.lt_of_sub_eq_succ rfl
    · intro c ci U ls hit _ hwf hlen
      rcases iffSignature_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ls with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, Derives.forallEDF (.sortDF trivial trivial rfl)
            (Derives.forallEDF (.sortDF trivial trivial rfl) (.sortDF trivial trivial rfl))⟩
      · cases ls with
        | cons _ _ => cases hlen
        | nil =>
          have hI : (belowTheory iffSignature iffRank 1).visible.lookup iffName = some iffIndInfo :=
            (belowTheory_visible_lookup_iff rfl iffRank 1).2 ⟨by decide, iffSignature_lookup_ind⟩
          have hI_at : ∀ Γ, Derives (belowTheory iffSignature iffRank 1) U .safe Γ
              (.const iffName []) (.const iffName [])
              (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) := fun Γ => by
            simpa [iffIndInfo, ConstInfo.type, Block.typeInfo, StdAxioms.iffDecl, Expr.instL, VLevel.inst] using
              Derives.constDF hI (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
          let Γ₁ : List LocalDecl := [.cdecl (.sort .zero)]
          let Γ₂ : List LocalDecl := .cdecl (.sort .zero) :: Γ₁
          let mpTy : Expr := .forallE (.bvar 1) (.bvar 1)
          let Γ₃ : List LocalDecl := .cdecl mpTy :: Γ₂
          let mprTy : Expr := .forallE (.bvar 1) (.bvar 3)
          let Γ₄ : List LocalDecl := .cdecl mprTy :: Γ₃
          have ha₂ : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory iffSignature iffRank 1) (U := U) (safety := .safe) (Γ := Γ₂) (.succ .zeroC)
          have hb₂ : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₂ (.bvar 0) (.bvar 0) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory iffSignature iffRank 1) (U := U) (safety := .safe) (Γ := Γ₂) .zeroC
          have hcl1 : EnvClosed (belowTheory iffSignature iffRank 1).visible (belowTheory iffSignature iffRank 1).equations := {
            type_closed := fun h => iffSignature_valid.hidden.type_closed ((belowTheory_visible_lookup_iff rfl iffRank 1).1 h).2
            value_closed := fun h hv => iffSignature_valid.hidden.value_closed ((belowTheory_visible_lookup_iff rfl iffRank 1).1 h).2 hv
            eqn_closed := fun law => by rcases law with ⟨_, hreg, _⟩; cases hreg
          }
          have hmp : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₂ mpTy mpTy (.sort .zero) :=
            HasIffRecElim.arrow_prop_der ha₂ (by simpa [Expr.lift, Expr.liftN] using hb₂.weak hcl1 (.cdecl (.bvar 1)))
          have ha₃ : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using ha₂.weak hcl1 (.cdecl mpTy)
          have hb₃ : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using hb₂.weak hcl1 (.cdecl mpTy)
          have hmpr : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₃ mprTy mprTy (.sort .zero) :=
            HasIffRecElim.arrow_prop_der hb₃ (by simpa [Expr.lift, Expr.liftN] using ha₃.weak hcl1 (.cdecl (.bvar 1)))
          have ha₄ : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using ha₃.weak hcl1 (.cdecl mprTy)
          have hb₄ : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using hb₃.weak hcl1 (.cdecl mprTy)
          have hret : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₄
              ((Expr.const iffName []).appN [.bvar 3, .bvar 2])
              ((Expr.const iffName []).appN [.bvar 3, .bvar 2]) (.sort .zero) := by
            have h1 : Derives (belowTheory iffSignature iffRank 1) U .safe Γ₄
                (.app (.const iffName []) (.bvar 3)) (.app (.const iffName []) (.bvar 3))
                (.forallE (.sort .zero) (.sort .zero)) := by
              simpa [Expr.inst] using Derives.appDF (hI_at Γ₄) ha₄
            simpa [Expr.appN, Expr.inst] using Derives.appDF h1 hb₄
          exact ⟨_, by
            rw [show iffRank iffIntroName = 1 from rfl, iffIntroInfo_type_eq]
            simpa [Expr.appN, Expr.instL, VLevel.inst, mpTy, mprTy] using
              Derives.forallEDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
                (Derives.forallEDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
                  (Derives.forallEDF hmp (Derives.forallEDF hmpr hret)))⟩
      · cases ls with
        | nil => cases hlen
        | cons l rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil =>
            have hl : l.WF U := hwf l (List.Mem.head _)
            have hcl2 : EnvClosed (belowTheory iffSignature iffRank 2).visible (belowTheory iffSignature iffRank 2).equations := {
              type_closed := fun h => iffSignature_valid.hidden.type_closed ((belowTheory_visible_lookup_iff rfl iffRank 2).1 h).2
              value_closed := fun h hv => iffSignature_valid.hidden.value_closed ((belowTheory_visible_lookup_iff rfl iffRank 2).1 h).2 hv
              eqn_closed := fun law => by rcases law with ⟨_, hreg, _⟩; cases hreg
            }
            have hI : (belowTheory iffSignature iffRank 2).visible.lookup iffName = some iffIndInfo :=
              (belowTheory_visible_lookup_iff rfl iffRank 2).2 ⟨by decide, iffSignature_lookup_ind⟩
            have hC : (belowTheory iffSignature iffRank 2).visible.lookup iffIntroName = some iffIntroInfo :=
              (belowTheory_visible_lookup_iff rfl iffRank 2).2 ⟨by decide, iffSignature_lookup_intro⟩
            let B2 := belowTheory iffSignature iffRank 2
            have hI_at : ∀ Γ, Derives B2 U .safe Γ (.const iffName []) (.const iffName [])
                (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) := fun Γ => by
              have h := Derives.constDF (t := B2) (U := U) (safety := .safe) (Γ := Γ)
                hI (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
              rw [iffIndInfo_type_eq] at h; exact h
            have hC_at : ∀ Γ, Derives B2 U .safe Γ (.const iffIntroName []) (.const iffIntroName [])
                (.forallE (.sort .zero) (.forallE (.sort .zero)
                  (.forallE (.forallE (.bvar 1) (.bvar 1))
                    (.forallE (.forallE (.bvar 1) (.bvar 3))
                      ((Expr.const iffName []).appN [.bvar 3, .bvar 2]))))) := fun Γ => by
              have h := Derives.constDF (t := B2) (U := U) (safety := .safe) (Γ := Γ)
                hC (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
              rw [iffIntroInfo_type_eq] at h; exact h
            have hiff_app : ∀ {Γ p q}, Derives B2 U .safe Γ p p (.sort .zero) →
                Derives B2 U .safe Γ q q (.sort .zero) →
                Derives B2 U .safe Γ ((Expr.const iffName []).appN [p, q])
                  ((Expr.const iffName []).appN [p, q]) (.sort .zero) := fun {Γ p q} hp hq => by
              have h1 : Derives B2 U .safe Γ (.app (.const iffName []) p) (.app (.const iffName []) p)
                  (.forallE (.sort .zero) (.sort .zero)) := by
                simpa [Expr.inst] using Derives.appDF (hI_at Γ) hp
              simpa [Expr.appN, Expr.inst] using Derives.appDF h1 hq
            let aTy : Expr := .sort .zero
            let bTy : Expr := .sort .zero
            let motiveTy : Expr := .forallE ((Expr.const iffName []).appN [.bvar 1, .bvar 0]) (.sort l)
            let mpTy : Expr := .forallE (.bvar 2) (.bvar 2)
            let mprTy : Expr := .forallE (.bvar 2) (.bvar 4)
            let hRet : Expr := .app (.bvar 2) ((Expr.const iffIntroName []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0])
            let hTy : Expr := .forallE mpTy (.forallE mprTy hRet)
            let sTy : Expr := (Expr.const iffName []).appN [.bvar 3, .bvar 2]
            let Γ₁ : List LocalDecl := [.cdecl aTy]
            let Γ₂ : List LocalDecl := .cdecl bTy :: Γ₁
            let Γ₃ : List LocalDecl := .cdecl motiveTy :: Γ₂
            let Γ₄ : List LocalDecl := .cdecl hTy :: Γ₃
            let Γ₅ : List LocalDecl := .cdecl sTy :: Γ₄
            have ha₂ : Derives B2 U .safe Γ₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
              simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₂) (.succ .zeroC)
            have hb₂ : Derives B2 U .safe Γ₂ (.bvar 0) (.bvar 0) (.sort .zero) := by
              simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₂) .zeroC
            have hmotive : Derives B2 U .safe Γ₂ motiveTy motiveTy (.sort (.imax .zero (.succ l))) :=
              .forallEDF (hiff_app ha₂ hb₂) (.sortDF hl hl rfl)
            have hhTy : Derives B2 U .safe Γ₃ hTy hTy (.sort (.imax .zero (.imax .zero l))) := by
              have ha₃ : Derives B2 U .safe Γ₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using ha₂.weak hcl2 (.cdecl motiveTy)
              have hb₃ : Derives B2 U .safe Γ₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using hb₂.weak hcl2 (.cdecl motiveTy)
              have hmpTy : Derives B2 U .safe Γ₃ mpTy mpTy (.sort .zero) :=
                HasIffRecElim.arrow_prop_der ha₃ (by simpa [Expr.lift, Expr.liftN] using hb₃.weak hcl2 (.cdecl (.bvar 2)))
              let Γ₃mp := LocalDecl.cdecl mpTy :: Γ₃
              have ha₃' : Derives B2 U .safe Γ₃mp (.bvar 3) (.bvar 3) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using ha₃.weak hcl2 (.cdecl mpTy)
              have hb₃' : Derives B2 U .safe Γ₃mp (.bvar 2) (.bvar 2) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using hb₃.weak hcl2 (.cdecl mpTy)
              have hmprTy : Derives B2 U .safe Γ₃mp mprTy mprTy (.sort .zero) :=
                HasIffRecElim.arrow_prop_der hb₃' (by simpa [Expr.lift, Expr.liftN] using ha₃'.weak hcl2 (.cdecl (.bvar 2)))
              let Γ₃mpr := LocalDecl.cdecl mprTy :: Γ₃mp
              have ha₄ : Derives B2 U .safe Γ₃mpr (.bvar 4) (.bvar 4) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using ha₃'.weak hcl2 (.cdecl mprTy)
              have hb₄ : Derives B2 U .safe Γ₃mpr (.bvar 3) (.bvar 3) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using hb₃'.weak hcl2 (.cdecl mprTy)
              have hm₄ : Derives B2 U .safe Γ₃mpr (.bvar 2) (.bvar 2)
                  (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
                simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
                  Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ (.succ .zeroC))
              have hmp₄ : Derives B2 U .safe Γ₃mpr (.bvar 1) (.bvar 1) (.forallE (.bvar 4) (.bvar 4)) := by
                simpa [mpTy, Expr.lift, Expr.liftN] using
                  Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃mpr) (.succ .zeroC)
              have hmpr₄ : Derives B2 U .safe Γ₃mpr (.bvar 0) (.bvar 0) (.forallE (.bvar 3) (.bvar 5)) := by
                simpa [mprTy, Expr.lift, Expr.liftN] using
                  Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃mpr) .zeroC
              have c1 := Derives.appDF (hC_at Γ₃mpr) ha₄
              simp only [Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at c1
              have c2 := Derives.appDF c1 hb₄
              simp only [Expr.inst] at c2
              have c3 := Derives.appDF c2 hmp₄
              simp only [Expr.inst] at c3
              have c4 := Derives.appDF c3 hmpr₄
              simp only [Expr.inst] at c4
              exact .forallEDF hmpTy (.forallEDF hmprTy (by
                simpa [hRet, Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN] using Derives.appDF hm₄ c4))
            have hsTy : Derives B2 U .safe Γ₄ sTy sTy (.sort .zero) := by
              have ha₄ : Derives B2 U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
                simpa [aTy, Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ (.succ .zeroC)))
              have hb₄ : Derives B2 U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
                simpa [bTy, Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ .zeroC))
              exact hiff_app ha₄ hb₄
            have hret5 : Derives B2 U .safe Γ₅ (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
              have hm₅ : Derives B2 U .safe Γ₅ (.bvar 2) (.bvar 2)
                  (.forallE ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
                simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
                  Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₅) (.succ (.succ .zeroC))
              have hs₅ : Derives B2 U .safe Γ₅ (.bvar 0) (.bvar 0)
                  ((Expr.const iffName []).appN [.bvar 4, .bvar 3]) := by
                simpa [sTy, Expr.lift, Expr.liftN, Expr.appN] using
                  Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₅) .zeroC
              simpa [Expr.inst] using Derives.appDF hm₅ hs₅
            exact ⟨_, by
              rw [show iffRank (recName iffName) = 2 from rfl, iffRecInfo_type_eq]
              simpa [Expr.appN, Expr.instL, VLevel.inst, aTy, bTy, motiveTy, mpTy, mprTy, hRet, hTy, sTy] using
                Derives.forallEDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
                  (Derives.forallEDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
                    (Derives.forallEDF hmotive (Derives.forallEDF hhTy (Derives.forallEDF hsTy hret5))))⟩
    · intro tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i ΔC BC
        _ hl hlc hΔC hi _ hls
      rcases iffSignature_visible_lookup hl with ⟨rfl, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · cases h1
        rcases iffSignature_visible_lookup hlc with ⟨_, h2⟩ | ⟨hctorNm, h2⟩ | ⟨_, h2⟩
        · cases h2
        · injection h2 with _ hctorU htyEq _ _ _ hnF _
          subst hctorU; subst hnF
          cases ls with
          | cons _ _ => cases hls
          | nil =>
            have hΔC_eq : ΔC = [.sort .zero, .sort .zero, .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)] := by
              have hft : ∀ (l₁ l₂ : List Expr) (b₁ b₂ : Expr),
                  l₁.length = 4 → l₂.length = 4 → Expr.forallTel l₁ b₁ = Expr.forallTel l₂ b₂ → l₁ = l₂ := by
                intro l₁ l₂ b₁ b₂ hl₁ hl₂ heq
                match l₁, l₂ with
                | [x₁, x₂, x₃, x₄], [y₁, y₂, y₃, y₄] =>
                  simp only [Expr.forallTel] at heq
                  injection heq with e1 heq; injection heq with e2 heq
                  injection heq with e3 heq; injection heq with e4 _
                  subst e1; subst e2; subst e3; subst e4; rfl
              exact hft ΔC [.sort .zero, .sort .zero, .forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 3)]
                BC ((Expr.const iffName []).appN [.bvar 3, .bvar 2]) hΔC rfl htyEq
            subst hΔC_eq
            rw [hctorNm, show iffRank iffIntroName = 1 from rfl]
            have hcl1 : EnvClosed (belowTheory iffSignature iffRank 1).visible (belowTheory iffSignature iffRank 1).equations := {
              type_closed := fun h => iffSignature_valid.hidden.type_closed ((belowTheory_visible_lookup_iff rfl iffRank 1).1 h).2
              value_closed := fun h hv => iffSignature_valid.hidden.value_closed ((belowTheory_visible_lookup_iff rfl iffRank 1).1 h).2 hv
              eqn_closed := fun law => by rcases law with ⟨_, hreg, _⟩; cases hreg
            }
            refine ⟨by
              rw [htyEq]
              change Expr.LevelWF 0 iffIntroInfo.type
              rw [iffIntroInfo_type_eq]
              simp [Expr.LevelWF, Expr.appN, VLevel.WF], ?_⟩
            have hi2 : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
            rcases hi2 with rfl | rfl
            · change Derives (belowTheory iffSignature iffRank 1) U .safe
                [.cdecl (.sort .zero), .cdecl (.sort .zero)]
                (.forallE (.bvar 1) (.bvar 1)) (.forallE (.bvar 1) (.bvar 1)) (.sort .zero)
              have ha : Derives (belowTheory iffSignature iffRank 1) U .safe
                  [.cdecl (.sort .zero), .cdecl (.sort .zero)] (.bvar 1) (.bvar 1) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory iffSignature iffRank 1) (U := U) (safety := .safe)
                  (Γ := [.cdecl (.sort .zero), .cdecl (.sort .zero)]) (.succ .zeroC)
              have hb : Derives (belowTheory iffSignature iffRank 1) U .safe
                  [.cdecl (.sort .zero), .cdecl (.sort .zero)] (.bvar 0) (.bvar 0) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory iffSignature iffRank 1) (U := U) (safety := .safe)
                  (Γ := [.cdecl (.sort .zero), .cdecl (.sort .zero)]) .zeroC
              exact HasIffRecElim.arrow_prop_der ha (by simpa [Expr.lift, Expr.liftN] using hb.weak hcl1 (.cdecl (.bvar 1)))
            · change Derives (belowTheory iffSignature iffRank 1) U .safe
                [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)]
                (.forallE (.bvar 1) (.bvar 3)) (.forallE (.bvar 1) (.bvar 3)) (.sort .zero)
              have ha : Derives (belowTheory iffSignature iffRank 1) U .safe
                  [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)]
                  (.bvar 2) (.bvar 2) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory iffSignature iffRank 1) (U := U) (safety := .safe)
                  (Γ := [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)]) (.succ (.succ .zeroC))
              have hb : Derives (belowTheory iffSignature iffRank 1) U .safe
                  [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)]
                  (.bvar 1) (.bvar 1) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory iffSignature iffRank 1) (U := U) (safety := .safe)
                  (Γ := [.cdecl (.forallE (.bvar 1) (.bvar 1)), .cdecl (.sort .zero), .cdecl (.sort .zero)]) (.succ .zeroC)
              exact HasIffRecElim.arrow_prop_der hb (by simpa [Expr.lift, Expr.liftN] using ha.weak hcl1 (.cdecl (.bvar 1)))
        · cases h2
      · cases h1
      · cases h1

/-- The actual `iffTheory` (`admitted iffRequest`, equal to `admitted CanonicalGroupReplay.iffNew`)
satisfies `HasIffRecElim iffTheory iffSignature`. -/
public theorem iffTheory_hasIffRecElim : HasIffRecElim iffTheory iffSignature where
  grows := Theory.grows_contribute ..
  rev_t := rfl
  rev_sub := rfl
  same_env := rfl
  same_allow _ _ := rfl
  closed_t := iffTheory_history.valid.hidden
  closed_sub := iffSignature_valid.hidden
  no_delta {_ _} hit := iffSignature_propStruct.no_delta hit
  const_types_no_iffRec {_ _} hit := by
    rcases iffSignature_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact elimIffRec_eq_of_not_mentions (by decide)
    · exact elimIffRec_eq_of_not_mentions (by decide)
    · exact elimIffRec_iffRecType
  const_formed {_ _ _ _} hit hsafe hwf hlen := by
    obtain ⟨u, hu⟩ := iffSignature_propStruct.constant_formed hit hsafe hwf hlen
    exact ⟨u, hu.weakenTheory (Theory.grows_contribute ..)⟩
  iff_proj := by decide +kernel
  iff_eta := by decide +kernel
  iff_ind := iffSignature_lookup_ind
  iff_intro := iffSignature_lookup_intro
  iff_rec := iffSignature_lookup_rec
  eqns_split df h := by
    rcases h with ⟨o, hreg, _⟩
    rcases hreg with hbase | ⟨n, rfl, hmem⟩
    · cases hbase
    · right
      have hact : iffRequest.active (iffRequest.extend Theory.empty.index) = [(iffName, iffIotaEqn)] := rfl
      rw [hact] at hmem
      rcases List.mem_singleton.mp hmem with hpair
      exact (Prod.mk.inj hpair).2
  sub_eqns_no_iffRec _ h := by rcases h with ⟨_, hreg, _⟩; cases hreg
  sub_eqns_products {_} h := by rcases h with ⟨_, hreg, _⟩; cases hreg
  sub_eqns_type_formed {_ _ _} h := by rcases h with ⟨_, hreg, _⟩; cases hreg
  has_iff_eqn := by
    refine ⟨.recursor iffName, .inr ⟨iffName, rfl, ?_⟩, ?_⟩
    · have hact : iffRequest.active (iffRequest.extend Theory.empty.index) = [(iffName, iffIotaEqn)] := rfl
      rw [hact]; exact List.mem_singleton_self _
    · refine ⟨rfl, ?_⟩; decide +kernel

/-- Conservative retraction of the actual `iffTheory` (`admitted iffNew`) onto `iffSignature`. -/
public theorem iffTheory_retraction (U : Nat) :
    ConservativeRetraction iffTheory iffSignature U elimIffRec :=
  iffTheory_hasIffRecElim.retraction U

/-- Sort inversion for the actual `iffTheory` (`admitted iffNew`, with `Iff.rec` iota +
`projections = true` + `eta = true`). -/
public theorem iffTheory_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx iffTheory U Γ) (p : TypePath iffTheory U .safe Γ (.sort l) (.sort m)) :
    l ≈ m :=
  (iffTheory_retraction U).transfer_sorts (fun h p => propStruct_sort_inv iffSignature_propStruct h p) hctx p

/-- Full product inversion (domain and codomain) for the actual `iffTheory` (`admitted iffNew`). -/
public theorem iffTheory_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx iffTheory U Γ)
    (p : TypePath iffTheory U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath iffTheory U .safe Γ A C ∧ TypePath iffTheory U .safe (.cdecl A :: Γ) B D :=
  (iffTheory_retraction U).transfer_forallE (fun h p => propStruct_forallE_inv iffSignature_propStruct h p) hctx p

/-- `Sort ≠ forallE` disjointness for the actual `iffTheory` (`admitted iffNew`). -/
public theorem iffTheory_sort_forallE_false {U : Nat} {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : InertCtx iffTheory U Γ) :
    ¬ TypePath iffTheory U .safe Γ (.sort l) (.forallE A B) :=
  (iffTheory_retraction U).transfer_sort_forallE_false
    (fun h => propStruct_sort_forallE_false iffSignature_propStruct h) hctx

/-- `forallE ≠ Iff p q` disjointness for the actual `iffTheory` (`admitted iffNew`). -/
public theorem iffTheory_forallE_iff_false {U : Nat} {Γ : List LocalDecl} {A B p q : Expr}
    (hctx : InertCtx iffTheory U Γ) :
    ¬ TypePath iffTheory U .safe Γ (.forallE A B) ((Expr.const iffName []).appN [p, q]) :=
  iffTheory_hasIffRecElim.transfer_forallE_appN_const_false (by intro h; cases h)
    (fun h => propStruct_forallE_appN_const_false iffSignature_propStruct h) hctx

/-- `Sort ≠ Iff p q` disjointness for the actual `iffTheory` (`admitted iffNew`). -/
public theorem iffTheory_sort_iff_false {U : Nat} {Γ : List LocalDecl} {l : VLevel} {p q : Expr}
    (hctx : InertCtx iffTheory U Γ) :
    ¬ TypePath iffTheory U .safe Γ (.sort l) ((Expr.const iffName []).appN [p, q]) :=
  iffTheory_hasIffRecElim.transfer_sort_appN_const_false (by intro h; cases h)
    (fun h => propStruct_sort_appN_const_false iffSignature_propStruct h) hctx

/-! ### Positive control 2: `andSignature` (`andDecl` with `projections = true`, `eta = true`) -/

def andRequest : Request :=
  ⟨andDecl, false, some [dataRecord], data andDecl false,
    [(Recursors.declared dataRecord).record andDecl false 0]⟩

def andSignature : Theory := Revision.signature Theory.empty andRequest

set_option maxHeartbeats 1500000 in
theorem and_checkFamily :
    Revision.Core.checkFamily AxiomPolicy.standard Theory.empty [] 60 andRequest = true := by
  decide +kernel

theorem andSignature_valid : andSignature.Valid := by
  have hfam := Revision.Core.family_sound (eqL := []) (fun _ m => nomatch m) and_checkFamily
  exact hfam.valid Theory.init

def andIndInfo : ConstInfo :=
  Block.typeInfo andDecl false (andDecl.types.head (by simp [andDecl]))

def andCtor : Constructor :=
  ⟨`And.intro, [.sort .zero, .sort .zero],
    [⟨.bvar 1, .bvar 1, .zero, .nonrecursive⟩, ⟨.bvar 1, .bvar 1, .zero, .nonrecursive⟩], []⟩

def andIntroInfo : ConstInfo := Block.ctorInfo andDecl false 0 andCtor

def andRecInfo : ConstInfo := (Recursors.declared dataRecord).record andDecl false 0

private theorem andIndInfo_type_eq :
    andIndInfo.type = .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero)) := rfl

private theorem andIntroInfo_type_eq :
    andIntroInfo.type =
      .forallE (.sort .zero) (.forallE (.sort .zero)
        (.forallE (.bvar 1) (.forallE (.bvar 1)
          ((Expr.const `And []).appN [.bvar 3, .bvar 2])))) := rfl

private theorem andRecInfo_type_eq :
    andRecInfo.type =
      .forallE (.sort .zero) (.forallE (.sort .zero)
        (.forallE (.forallE ((Expr.const `And []).appN [.bvar 1, .bvar 0]) (.sort (.param 0)))
          (.forallE (.forallE (.bvar 2) (.forallE (.bvar 2)
            (.app (.bvar 2) ((Expr.const `And.intro []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))))
            (.forallE ((Expr.const `And []).appN [.bvar 3, .bvar 2])
              (.app (.bvar 2) (.bvar 0)))))) := rfl

private def andRank (n : Name) : Nat :=
  if nameEqB n `And then 0
  else if nameEqB n `And.intro then 1
  else 2

private theorem andRequest_records_eq :
    andRequest.records = [andIndInfo, andIntroInfo, andRecInfo] := rfl

private theorem andSignature_visible_lookup {c : Name} {ci : ConstInfo}
    (hit : andSignature.visible.lookup c = some ci) :
    (c = `And ∧ ci = andIndInfo) ∨
    (c = `And.intro ∧ ci = andIntroInfo) ∨
    (c = recName `And ∧ ci = andRecInfo) := by
  change (if c = recName `And then some andRecInfo
    else if c = `And.intro then some andIntroInfo
    else if c = `And then some andIndInfo
    else none).map ConstInfo.hideProof = some ci at hit
  by_cases h3 : c = recName `And
  · subst h3; simp only [ite_true, Option.map_some, Option.some.injEq] at hit
    exact Or.inr (Or.inr ⟨rfl, hit.symm⟩)
  · simp only [h3, ite_false] at hit
    by_cases h2 : c = `And.intro
    · subst h2; simp only [ite_true, Option.map_some, Option.some.injEq] at hit
      exact Or.inr (Or.inl ⟨rfl, hit.symm⟩)
    · simp only [h2, ite_false] at hit
      by_cases h1 : c = `And
      · subst h1; simp only [ite_true, Option.map_some, Option.some.injEq] at hit
        exact Or.inl ⟨rfl, hit.symm⟩
      · simp [h1] at hit

private theorem andSignature_lookup_ind : andSignature.visible.lookup `And = some andIndInfo := by
  change ((andRequest.records.foldl Env.extend Env.empty).lookup `And).map ConstInfo.hideProof = some andIndInfo
  rw [andRequest_records_eq, ← Check.extendN_eq]; rfl

private theorem andSignature_lookup_intro : andSignature.visible.lookup `And.intro = some andIntroInfo := by
  change ((andRequest.records.foldl Env.extend Env.empty).lookup `And.intro).map ConstInfo.hideProof = some andIntroInfo
  rw [andRequest_records_eq, ← Check.extendN_eq]; rfl

/-- `andSignature` (with BOTH `projections = true` and `eta = true`) is a `PropStructTheory`. -/
public theorem andSignature_propStruct : PropStructTheory andSignature where
  revision := rfl
  closed := andSignature_valid.hidden
  no_delta {_ _} hit := by
    rcases andSignature_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  no_equations _ h := by rcases h with ⟨_, hreg, _⟩; cases hreg
  ranked := by
    refine ⟨andRank, 3, ?_, ?_, ?_⟩
    · intro c ci hit
      rcases andSignature_visible_lookup hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact Nat.lt_of_sub_eq_succ rfl
    · intro c ci U ls hit _ hwf hlen
      rcases andSignature_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ls with
        | cons _ _ => cases hlen
        | nil =>
          exact ⟨_, Derives.forallEDF (.sortDF trivial trivial rfl)
            (Derives.forallEDF (.sortDF trivial trivial rfl) (.sortDF trivial trivial rfl))⟩
      · cases ls with
        | cons _ _ => cases hlen
        | nil =>
          let B1 := belowTheory andSignature andRank 1
          have hI : B1.visible.lookup `And = some andIndInfo :=
            (belowTheory_visible_lookup_iff rfl andRank 1).2 ⟨by decide, andSignature_lookup_ind⟩
          have hI_at : ∀ Γ, Derives B1 U .safe Γ (.const `And []) (.const `And [])
              (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) := fun Γ => by
            simpa [andIndInfo, ConstInfo.type, Block.typeInfo, andDecl, Expr.instL, VLevel.inst] using
              Derives.constDF hI (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
          let Γ₁ : List LocalDecl := [.cdecl (.sort .zero)]
          let Γ₂ : List LocalDecl := .cdecl (.sort .zero) :: Γ₁
          let Γ₃ : List LocalDecl := .cdecl (.bvar 1) :: Γ₂
          let Γ₄ : List LocalDecl := .cdecl (.bvar 1) :: Γ₃
          have ha₂ : Derives B1 U .safe Γ₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B1) (U := U) (safety := .safe) (Γ := Γ₂) (.succ .zeroC)
          have hb₃ : Derives B1 U .safe Γ₃ (.bvar 1) (.bvar 1) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B1) (U := U) (safety := .safe) (Γ := Γ₃) (.succ .zeroC)
          have ha₄ : Derives B1 U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B1) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ (.succ .zeroC)))
          have hb₄ : Derives B1 U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
            simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B1) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ .zeroC))
          have hret : Derives B1 U .safe Γ₄ ((Expr.const `And []).appN [.bvar 3, .bvar 2])
              ((Expr.const `And []).appN [.bvar 3, .bvar 2]) (.sort .zero) := by
            have h1 : Derives B1 U .safe Γ₄ (.app (.const `And []) (.bvar 3))
                (.app (.const `And []) (.bvar 3)) (.forallE (.sort .zero) (.sort .zero)) := by
              simpa [Expr.inst] using Derives.appDF (hI_at Γ₄) ha₄
            simpa [Expr.appN, Expr.inst] using Derives.appDF h1 hb₄
          exact ⟨_, by
            rw [show andRank `And.intro = 1 from rfl, andIntroInfo_type_eq]
            simpa [Expr.appN, Expr.instL, VLevel.inst] using
              Derives.forallEDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
                (Derives.forallEDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
                  (Derives.forallEDF ha₂ (Derives.forallEDF hb₃ hret)))⟩
      · cases ls with
        | nil => cases hlen
        | cons l rest =>
          cases rest with
          | cons _ _ => cases hlen
          | nil =>
            have hl : l.WF U := hwf l (List.Mem.head _)
            let B2 := belowTheory andSignature andRank 2
            have hI : B2.visible.lookup `And = some andIndInfo :=
              (belowTheory_visible_lookup_iff rfl andRank 2).2 ⟨by decide, andSignature_lookup_ind⟩
            have hC : B2.visible.lookup `And.intro = some andIntroInfo :=
              (belowTheory_visible_lookup_iff rfl andRank 2).2 ⟨by decide, andSignature_lookup_intro⟩
            have hI_at : ∀ Γ, Derives B2 U .safe Γ (.const `And []) (.const `And [])
                (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) := fun Γ => by
              have h := Derives.constDF (t := B2) (U := U) (safety := .safe) (Γ := Γ)
                hI (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
              rw [andIndInfo_type_eq] at h; exact h
            have hC_at : ∀ Γ, Derives B2 U .safe Γ (.const `And.intro []) (.const `And.intro [])
                (.forallE (.sort .zero) (.forallE (.sort .zero)
                  (.forallE (.bvar 1) (.forallE (.bvar 1)
                    ((Expr.const `And []).appN [.bvar 3, .bvar 2]))))) := fun Γ => by
              have h := Derives.constDF (t := B2) (U := U) (safety := .safe) (Γ := Γ)
                hC (by decide) (by decide) (by intro _ hm; cases hm) (by intro _ hm; cases hm) rfl .nil
              rw [andIntroInfo_type_eq] at h; exact h
            have hand_app : ∀ {Γ p q}, Derives B2 U .safe Γ p p (.sort .zero) →
                Derives B2 U .safe Γ q q (.sort .zero) →
                Derives B2 U .safe Γ ((Expr.const `And []).appN [p, q])
                  ((Expr.const `And []).appN [p, q]) (.sort .zero) := fun {Γ p q} hp hq => by
              have h1 : Derives B2 U .safe Γ (.app (.const `And []) p) (.app (.const `And []) p)
                  (.forallE (.sort .zero) (.sort .zero)) := by
                simpa [Expr.inst] using Derives.appDF (hI_at Γ) hp
              simpa [Expr.appN, Expr.inst] using Derives.appDF h1 hq
            let motiveTy : Expr := .forallE ((Expr.const `And []).appN [.bvar 1, .bvar 0]) (.sort l)
            let hRet : Expr := .app (.bvar 2) ((Expr.const `And.intro []).appN [.bvar 4, .bvar 3, .bvar 1, .bvar 0])
            let hTy : Expr := .forallE (.bvar 2) (.forallE (.bvar 2) hRet)
            let sTy : Expr := (Expr.const `And []).appN [.bvar 3, .bvar 2]
            let Γ₁ : List LocalDecl := [.cdecl (.sort .zero)]
            let Γ₂ : List LocalDecl := .cdecl (.sort .zero) :: Γ₁
            let Γ₃ : List LocalDecl := .cdecl motiveTy :: Γ₂
            let Γ₄ : List LocalDecl := .cdecl hTy :: Γ₃
            let Γ₅ : List LocalDecl := .cdecl sTy :: Γ₄
            have ha₂ : Derives B2 U .safe Γ₂ (.bvar 1) (.bvar 1) (.sort .zero) := by
              simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₂) (.succ .zeroC)
            have hb₂ : Derives B2 U .safe Γ₂ (.bvar 0) (.bvar 0) (.sort .zero) := by
              simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₂) .zeroC
            have hmotive : Derives B2 U .safe Γ₂ motiveTy motiveTy (.sort (.imax .zero (.succ l))) :=
              .forallEDF (hand_app ha₂ hb₂) (.sortDF hl hl rfl)
            have hhTy : Derives B2 U .safe Γ₃ hTy hTy (.sort (.imax .zero (.imax .zero l))) := by
              have ha₃ : Derives B2 U .safe Γ₃ (.bvar 2) (.bvar 2) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃) (.succ (.succ .zeroC))
              let Γ₃a := LocalDecl.cdecl (.bvar 2) :: Γ₃
              have hb₃' : Derives B2 U .safe Γ₃a (.bvar 2) (.bvar 2) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃a) (.succ (.succ .zeroC))
              let Γ₃ab := LocalDecl.cdecl (.bvar 2) :: Γ₃a
              have ha₄ : Derives B2 U .safe Γ₃ab (.bvar 4) (.bvar 4) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃ab) (.succ (.succ (.succ (.succ .zeroC))))
              have hb₄ : Derives B2 U .safe Γ₃ab (.bvar 3) (.bvar 3) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃ab) (.succ (.succ (.succ .zeroC)))
              have hm₄ : Derives B2 U .safe Γ₃ab (.bvar 2) (.bvar 2)
                  (.forallE ((Expr.const `And []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
                simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
                  Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃ab) (.succ (.succ .zeroC))
              have hx₄ : Derives B2 U .safe Γ₃ab (.bvar 1) (.bvar 1) (.bvar 4) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃ab) (.succ .zeroC)
              have hy₄ : Derives B2 U .safe Γ₃ab (.bvar 0) (.bvar 0) (.bvar 3) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₃ab) .zeroC
              have c1 := Derives.appDF (hC_at Γ₃ab) ha₄
              simp only [Expr.inst, Expr.instVar, Expr.liftN, Expr.appN] at c1
              have c2 := Derives.appDF c1 hb₄
              simp only [Expr.inst] at c2
              have c3 := Derives.appDF c2 hx₄
              simp only [Expr.inst] at c3
              have c4 := Derives.appDF c3 hy₄
              simp only [Expr.inst] at c4
              exact .forallEDF ha₃ (.forallEDF hb₃' (by
                simpa [hRet, Expr.appN, Expr.inst, Expr.instVar, Expr.lift, Expr.liftN] using Derives.appDF hm₄ c4))
            have hsTy : Derives B2 U .safe Γ₄ sTy sTy (.sort .zero) := by
              have ha₄ : Derives B2 U .safe Γ₄ (.bvar 3) (.bvar 3) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ (.succ .zeroC)))
              have hb₄ : Derives B2 U .safe Γ₄ (.bvar 2) (.bvar 2) (.sort .zero) := by
                simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₄) (.succ (.succ .zeroC))
              exact hand_app ha₄ hb₄
            have hret5 : Derives B2 U .safe Γ₅ (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.sort l) := by
              have hm₅ : Derives B2 U .safe Γ₅ (.bvar 2) (.bvar 2)
                  (.forallE ((Expr.const `And []).appN [.bvar 4, .bvar 3]) (.sort l)) := by
                simpa [motiveTy, Expr.lift, Expr.liftN, Expr.appN] using
                  Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₅) (.succ (.succ .zeroC))
              have hs₅ : Derives B2 U .safe Γ₅ (.bvar 0) (.bvar 0)
                  ((Expr.const `And []).appN [.bvar 4, .bvar 3]) := by
                simpa [sTy, Expr.lift, Expr.liftN, Expr.appN] using
                  Derives.bvar (t := B2) (U := U) (safety := .safe) (Γ := Γ₅) .zeroC
              simpa [Expr.inst] using Derives.appDF hm₅ hs₅
            exact ⟨_, by
              rw [show andRank (recName `And) = 2 from rfl, andRecInfo_type_eq]
              simpa [Expr.appN, Expr.instL, VLevel.inst, motiveTy, hRet, hTy, sTy] using
                Derives.forallEDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
                  (Derives.forallEDF (Derives.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
                    (Derives.forallEDF hmotive (Derives.forallEDF hhTy (Derives.forallEDF hsTy hret5))))⟩
    · intro tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor U ls i ΔC BC
        _ hl hlc hΔC hi _ hls
      rcases andSignature_visible_lookup hl with ⟨rfl, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · cases h1
        rcases andSignature_visible_lookup hlc with ⟨_, h2⟩ | ⟨hctorNm, h2⟩ | ⟨_, h2⟩
        · cases h2
        · injection h2 with _ hctorU htyEq _ _ _ hnF _
          subst hctorU; subst hnF
          cases ls with
          | cons _ _ => cases hls
          | nil =>
            have hΔC_eq : ΔC = [.sort .zero, .sort .zero, .bvar 1, .bvar 1] := by
              have hft : ∀ (l₁ l₂ : List Expr) (b₁ b₂ : Expr),
                  l₁.length = 4 → l₂.length = 4 → Expr.forallTel l₁ b₁ = Expr.forallTel l₂ b₂ → l₁ = l₂ := by
                intro l₁ l₂ b₁ b₂ hl₁ hl₂ heq
                match l₁, l₂ with
                | [x₁, x₂, x₃, x₄], [y₁, y₂, y₃, y₄] =>
                  simp only [Expr.forallTel] at heq
                  injection heq with e1 heq; injection heq with e2 heq
                  injection heq with e3 heq; injection heq with e4 _
                  subst e1; subst e2; subst e3; subst e4; rfl
              exact hft ΔC [.sort .zero, .sort .zero, .bvar 1, .bvar 1]
                BC ((Expr.const `And []).appN [.bvar 3, .bvar 2]) hΔC rfl htyEq
            subst hΔC_eq
            rw [hctorNm, show andRank `And.intro = 1 from rfl]
            refine ⟨by
              rw [htyEq]
              change Expr.LevelWF 0 andIntroInfo.type
              rw [andIntroInfo_type_eq]
              simp [Expr.LevelWF, Expr.appN, VLevel.WF], ?_⟩
            have hi2 : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
            rcases hi2 with rfl | rfl
            · change Derives (belowTheory andSignature andRank 1) U .safe
                [.cdecl (.sort .zero), .cdecl (.sort .zero)] (.bvar 1) (.bvar 1) (.sort .zero)
              simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory andSignature andRank 1)
                (U := U) (safety := .safe) (Γ := [.cdecl (.sort .zero), .cdecl (.sort .zero)]) (.succ .zeroC)
            · change Derives (belowTheory andSignature andRank 1) U .safe
                [.cdecl (.bvar 1), .cdecl (.sort .zero), .cdecl (.sort .zero)] (.bvar 1) (.bvar 1) (.sort .zero)
              simpa [Expr.lift, Expr.liftN] using Derives.bvar (t := belowTheory andSignature andRank 1)
                (U := U) (safety := .safe) (Γ := [.cdecl (.bvar 1), .cdecl (.sort .zero), .cdecl (.sort .zero)]) (.succ .zeroC)
        · cases h2
      · cases h1
      · cases h1

public theorem andSignature_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx andSignature U Γ) (p : TypePath andSignature U .safe Γ (.sort l) (.sort m)) :
    l ≈ m :=
  propStruct_sort_inv andSignature_propStruct hctx p

public theorem andSignature_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx andSignature U Γ)
    (p : TypePath andSignature U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath andSignature U .safe Γ A C ∧ TypePath andSignature U .safe (.cdecl A :: Γ) B D :=
  propStruct_forallE_inv andSignature_propStruct hctx p

public theorem andSignature_forallE_and_false {U : Nat} {Γ : List LocalDecl} {A B p q : Expr}
    (hctx : InertCtx andSignature U Γ) :
    ¬ TypePath andSignature U .safe Γ (.forallE A B) ((Expr.const `And []).appN [p, q]) :=
  propStruct_forallE_appN_const_false andSignature_propStruct hctx

/-! ## 4. Concrete negative control: `wrapProjTheory := admitted (wrap projecting)` -/

/-- Projecting single-field wrapper `Wrap.{u} (α : Sort u)` with `projections = true`
(a `Type`-valued field, violating `PropStructTheory`'s `Prop`-field boundary). -/
abbrev wrapProjTheory : Theory := admitted (wrap projecting)

/-- Concrete `projBeta` reduction of a `Type`-valued field in `wrapProjTheory`:
`Wrap.mk.{2} (Sort 1) (Sort 0).0 ≡ Sort 0 : Sort 1`. -/
public theorem wrapProj_projBeta :
    Derives wrapProjTheory 0 .safe []
      (.proj `Wrap 0 ((Expr.const `Wrap.mk [.succ (.succ .zero)]).appN [.sort (.succ .zero), .sort .zero]))
      (.sort .zero) (.sort (.succ .zero)) := by
  let u2 : VLevel := .succ (.succ .zero)
  let u1 : VLevel := .succ .zero
  let poly : VLevel := .param 0
  let ctor : Expr := .forallE (.sort poly) (.forallE (.bvar 0) (.app (.const `Wrap [poly]) (.bvar 1)))
  have grant : wrapProjTheory.allow Features.projections `Wrap = true :=
    Revision.HistoryControls.projection_permission.1
  have info : wrapProjTheory.visible.lookup `Wrap = some
      (.inductInfo `Wrap 1 (.forallE (.sort poly) (.sort poly)) 1 0 0 [`Wrap] [`Wrap.mk] false false false) := by
    change ((wrap projecting).after Env.empty).hideProofs.lookup _ = _
    rw [Request.after, ← Check.extendN_eq]; rfl
  have made : wrapProjTheory.visible.lookup `Wrap.mk = some (.ctorInfo `Wrap.mk 1 ctor `Wrap 0 1 1 false) := by
    change ((wrap projecting).after Env.empty).hideProofs.lookup _ = _
    rw [Request.after, ← Check.extendN_eq]; rfl
  have hls : ∀ l ∈ [u2], l.WF 0 := by simp [u2, VLevel.WF]
  have hS1 : Derives wrapProjTheory 0 .safe [] (.sort u1) (.sort u1) (.sort u2) :=
    .sortDF trivial trivial rfl
  have hS0 : Derives wrapProjTheory 0 .safe [] (.sort .zero) (.sort .zero) (.sort u1) :=
    .sortDF trivial trivial rfl
  have hWrap : Derives wrapProjTheory 0 .safe [] (.app (.const `Wrap [u2]) (.sort u1))
      (.app (.const `Wrap [u2]) (.sort u1)) (.sort u2) := by
    have hW := Derives.constDF (t := wrapProjTheory) (U := 0) (safety := .safe) (Γ := [])
      info (by decide) (by decide) hls hls rfl (.cons rfl .nil)
    simpa [ConstInfo.type, Expr.instL, VLevel.inst, poly, Expr.inst] using Derives.appDF hW hS1
  have hMk : Derives wrapProjTheory 0 .safe []
      ((Expr.const `Wrap.mk [u2]).appN [.sort u1, .sort .zero])
      ((Expr.const `Wrap.mk [u2]).appN [.sort u1, .sort .zero])
      (.app (.const `Wrap [u2]) (.sort u1)) := by
    have hM := Derives.constDF (t := wrapProjTheory) (U := 0) (safety := .safe) (Γ := [])
      made (by decide) (by decide) hls hls rfl (.cons rfl .nil)
    have h1 := Derives.appDF (by simpa [ctor, ConstInfo.type, Expr.instL, VLevel.inst, poly] using hM) hS1
    simp only [Expr.inst, Expr.instVar, Expr.liftN] at h1
    simpa [Expr.appN, Expr.inst, Expr.instVar, Expr.liftN] using Derives.appDF h1 hS0
  have hProj : Derives wrapProjTheory 0 .safe []
      (.proj `Wrap 0 ((Expr.const `Wrap.mk [u2]).appN [.sort u1, .sort .zero]))
      (.proj `Wrap 0 ((Expr.const `Wrap.mk [u2]).appN [.sort u1, .sort .zero]))
      (.sort u1) := by
    let r0 : Expr := .forallE (.sort u2) (.forallE (.bvar 0) (.app (.const `Wrap [u2]) (.bvar 1)))
    let r1 : Expr := .forallE (.sort u1) (.app (.const `Wrap [u2]) (.sort u1))
    refine Derives.projLiteral (tn := `Wrap) (ΓT := [.sort poly]) (ΔC := [.sort poly, .bvar 0])
      (lT := poly) (BC := .app (.const `Wrap [poly]) (.bvar 1)) (ls := [u2]) (params := [.sort u1])
      (indices := []) (rTys := [r0, r1]) (stepDoms := [.sort u2])
      (stepBodies := [.forallE (.bvar 0) (.app (.const `Wrap [u2]) (.bvar 1))])
      (finalBody := .app (.const `Wrap [u2]) (.sort u1)) (fieldLvl := u2)
      grant info made rfl rfl (by decide) rfl rfl rfl rfl hls (by decide)
      (by simpa [VLevel.inst, poly, Expr.appN] using hWrap)
      (by simpa [Expr.appN] using hMk) rfl rfl rfl
      (by simp [r0, Expr.forallTel, Expr.instL, VLevel.inst, poly]) ?_ ?_ ?_ rfl hS1 ?_
    · intro j; rw [show j = 0 from Fin.ext (by omega)]; rfl
    · intro j; rw [show j = 0 from Fin.ext (by omega)]; rfl
    · intro j hge; omega
    · change FieldGuard.Pointwise u2 u2; intro _ h; exact h
  let a0 : Expr := .forallE (.sort u2) (.forallE (.bvar 0) (.app (.const `Wrap [u2]) (.bvar 1)))
  let a1 : Expr := .forallE (.sort u1) (.app (.const `Wrap [u2]) (.sort u1))
  let a2 : Expr := .app (.const `Wrap [u2]) (.sort u1)
  refine Derives.projBeta (tn := `Wrap) (ΔC := [.sort poly, .bvar 0])
    (BC := .app (.const `Wrap [poly]) (.bvar 1)) (ls := [u2]) (args := [.sort u1, .sort .zero])
    (aTys := [a0, a1, a2]) (aDoms := [.sort u2, .sort u1])
    (aBodies := [.forallE (.bvar 0) (.app (.const `Wrap [u2]) (.bvar 1)), .app (.const `Wrap [u2]) (.sort u1)])
    grant info made rfl rfl (by decide) rfl rfl rfl rfl rfl
    (by simp [a0, Expr.forallTel, Expr.instL, VLevel.inst, poly]) ?_ ?_ ?_ hProj hS0
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · intro j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · intro j; match j with
    | ⟨0, _⟩ => exact hS1
    | ⟨1, _⟩ => exact hS0

/-- Tightness of `PropStructTheory`: `InertLE` `⊥`-erasure soundness FAILS on `wrapProjTheory`
because `projBeta` on a `Type`-valued field equates a `.proj` (shape `⊥`) with `.sort .zero`
(non-bottom shape `TShape.sort false`). -/
public theorem wrapProj_not_inertLE_sound :
    ¬ (∀ Γ M N A, Derives wrapProjTheory 0 .safe Γ M N A →
        ∀ ρ, InertFits Γ ρ → ∀ m, InertLE ρ m (stripExpr Γ M) ↔ InertLE ρ m (stripExpr Γ N)) := by
  intro hsound
  have hiff := hsound [] _ _ _ wrapProj_projBeta Valuation.nil .nil (TShape.sort false)
  have hsort : InertLE Valuation.nil (TShape.sort false) (stripExpr [] (.sort .zero)) := by
    rw [stripExpr_sort]; exact .sort (by simp [vlevelNonZero]; exact TShape.le_refl _)
  have hproj := hiff.2 hsort
  cases hproj with
  | bot hb =>
    have hbot : WShape.sort (n := 0) false = WShape.bot := TShape.le_bot.1 hb
    have hval := congrArg Subtype.val hbot
    cases hval

end Mettapedia.Languages.Lean.Spec.PropStructInversion