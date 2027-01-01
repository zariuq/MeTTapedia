module

public import Mettapedia.Languages.Lean.ConLecheModel.SpecBlocks
public import ConLeche.IsModel
public import ConLeche.Semantics.EvalWD

/-!
# The constructor-field law

The specification's projection `.proj tn i s` is read by a model as `M.proj tn i ⟦s⟧`. Its rules
(`projDF`, `projBeta`, `structEta`) mean something in the model only when that reading recovers
the fields of a constructed value: a law the model must satisfy, which con-leche's exported
`IsModel` does not state (`IsModel` fixes memberships, definition values and recursor rules, not
constructor values).

**The law** (`FieldLaw`): for every single-constructor family `tn` of the environment, indexed or
not, declared at a type that stands for `∀ Γ, Sort l` (`StandsFor`: it is written so, or a
definition hides it and the model reads both alike), with constructor `ctorNm` of type `∀ Δ, B`,
at a use that instantiates its universe parameters by levels `ls` (read at values `us` of the use's own
universe parameters) and at arguments `args` fitting `Δ`, the reading of field `i` of the
constructed value is the field, for every field the kernel's projection guard admits at that use
(`projFieldAllowed pg structLvl fieldLvl`). As in the kernel, which tests the structure's actual
type at the use, the structure's sort there is the declared sort instantiated at `ls`, up to
equivalence (`structLvl ≈ l.inst ls`), and the field's sort is one its domain at the fit is a
member of (`fieldLvl`): every field when the structure's sort at the use is never `Prop` under
the policy, and otherwise the fields whose sort at the use is `Prop`.

It splits by the family's indices (`FieldLawAt`): the structure-like part (no indices) and the
indexed remainder. The indexed remainder holds wherever no indexed single-constructor family has
fields (`fieldLawAt_indexed_of_noFields`), as on `Init.Prelude`, whose `Eq` and `HEq` have none.
Where the structure's sort at a use is never `Prop`, its declared sort is not always zero
(`not_equiv_zero_of_use`): were the declared sort equivalent to zero, so would be every
instantiation of it.

**The projection typing law** (`ProjTypeLaw`, split the same way): a member of the family at a use
projects into the field's domain at the parameters and its earlier projections, wherever the
structure's sort at the use is never `Prop` or the member is not the point. The point of a
structure in `Prop` needs no law of its own: where it is constructed along a fit of the
constructor's telescope (`PointConstructedAt`), the field law reads off the fit the projected
field and every earlier field the rest of the telescope depends on, all propositions by the
guard, and the fields nothing depends on do not reach the domain (`proj_pt_mem_of_fit`, by
`SModel.evalS_congr_looseBVar`). The point is constructed in every model of an admitted
environment (`pointConstructedAt_of_admitted`, by the no-junk theorem and the soundness of the
block's well-formedness). `proj_mem_of_laws` gives the typing of a projection under the guard at
its use from the three.

**The non-point field law** (`NonPointFieldLaw`): along a fit of the constructor's telescope, a
reading of a field that is not the point is the field, with no guard. **The η law** (`EtaLaw`): a
member of a structure-like family, where the family is a type, is the constructor at the
parameters and its projections. Neither, nor the point's construction, reads the sort of the
family, so they ask nothing of its declared type. The five laws together are `ProjLaws`.

**Controls.**
* A hand model of the Prelude's `Prod`, its constructor building a pair chain and its projection
  reading the chain, satisfies the law (`prodModel_fieldLaw`).
* The guard is read at the use. `Box.{u} (α : Sort u) : Sort u` with one field `val : α`: at
  `u := 1` the field is data and the structure's sort `1` is never zero, so the guard admits it
  (`box_use_admitted`), where the declared sort `u` under the syntactic policy would have refused
  it (`box_declared_refused`); a hand model has the law there (`boxModel_fieldLaw`,
  `boxModel_val_at_one`). At `u := 0` the structure is a proposition, and the guard refuses a
  field of a data sort (`box_zero_refused`), which the declared sort under the semantic policy
  would have admitted (`box_zero_declared_admitted`); `Box`'s own field is a proof there, admitted
  by its sort (`box_zero_proof_admitted`).
* A model whose constructor is not injective in its parameter and field jointly satisfies the law
  under no projection reading (`noncollision_fails`): two constructions with different fields
  denote the same value, so no reading of the field can return both.
* The typing law is a law: a junk model of `Box`, where `Box ∅` holds the point, fails it at
  `u := 1` (`junkBox_projType_fails`), and its point is not constructed
  (`junkBox_point_unconstructed`).
* The point of a structure in `Prop`: a hand model of `Nonempty` without junk has the typing law
  (`nonemptyModel_projTypeLaw`), the field law (`nonemptyModel_fieldLaw`) and a constructed point
  (`nonemptyModel_pointConstructed`), so at `u := 0` the point projects into its field's type
  (`nonempty_point_projects`, by `proj_mem_of_laws`); at `u := 1` the point of `Nonempty Prop`
  does not project into `Prop` (`nonempty_point_not_in_field`), where the guard refuses the field.
* The non-point field law: the hand model of `Box` has it (`boxModel_nonPointFieldLaw`); a reading
  that returns `{pt}` at every field is not the point and not the field (`badRead_fails`).
* The η law: the hand model of `Nonempty` has it (`nonemptyModel_etaLaw`); the junk model of `Box`
  does not, at `Box Prop` (`junkBox_eta_fails`).
* A type former declared at a definition: `S : Named` with `Named := Type` stands for `Type`
  (`named_stands`) and not for `Prop` (`named_not_prop`), and the law reads its field
  (`named_field`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr (forallTel forallTel_cons)
open Lean4Lean (VLevel)

universe u

variable {V : Type u} [SetTheory V]

/-- **What a declared type stands for**, as the model reads it at the levels `ns`: the type `T` has
the value of the telescope `∀ Γ, Sort l`. -/
def StandsFor (M : SModel V) (ns : List Nat) (T : Spec.Expr) (Γ : List Spec.Expr) (l : VLevel) :
    Prop :=
  M.evalS ns [] T = M.evalS ns [] (forallTel Γ (.sort l))

/-- A type written as the telescope stands for it. -/
theorem StandsFor.written {M : SModel V} {ns : List Nat} {Γ : List Spec.Expr} {l : VLevel} :
    StandsFor M ns (forallTel Γ (.sort l)) Γ l :=
  rfl

/-- **The constructor-field law at a use, for the families with (`indexed`) or without
indices**: at a use instantiating the family's universe parameters by `ls`, the projection
reading recovers from a constructed value every field the kernel's projection guard admits at
that use, the structure's sort there being the sort of the telescope its declared type stands for,
instantiated at `ls` (up to equivalence), and the field's sort one holding its domain at the
fit. -/
def FieldLawAt (M : SModel V) (pg : ProjGuardPolicy) (E : Spec.Env) (indexed : Bool) : Prop :=
  ∀ {tn ctorNm : Lean.Name} {indU nP nI nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {T : Spec.Expr} {Γ Δ : List Spec.Expr} {l : VLevel}
    {B : Spec.Expr},
    E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
    E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor) →
    T.ArityForm indU (nP + nI) Γ l → Δ.length = nP + nF → decide (nI ≠ 0) = indexed →
    ∀ (ls : List VLevel), ls.length = ctorU → ∀ (us : List Nat),
    StandsFor M (ls.map (VLevel.eval us)) T Γ l → ∀ (args : List V),
    FitsS (teleS M (ls.map (VLevel.eval us)) Δ []) args →
    ∀ i < nF, ∀ (structLvl fieldLvl : VLevel), structLvl ≈ l.inst ls →
      M.evalS (ls.map (VLevel.eval us)) (args.take (nP + i)).reverse
          (Δ.getD (nP + i) (.sort .zero)) ∈ˢ (univ (fieldLvl.eval us) : V) →
      projFieldAllowed pg structLvl fieldLvl →
      M.proj tn i (appList (M.const ctorNm (ls.map (VLevel.eval us))) args) =
        args.getD (nP + i) empty

/-- **The constructor-field law**: for the structure-like families and for the indexed ones. -/
def FieldLaw (M : SModel V) (pg : ProjGuardPolicy) (E : Spec.Env) : Prop :=
  FieldLawAt M pg E false ∧ FieldLawAt M pg E true

/-- **The indexed remainder is vacuous** where no indexed single-constructor family has a field. -/
theorem fieldLawAt_indexed_of_noFields {M : SModel V} {pg : ProjGuardPolicy} {E : Spec.Env}
    (h : ∀ {ctorNm : Lean.Name} {ctorU : Nat} {ctorTy : Spec.Expr} {tn : Lean.Name}
      {nP nF : Nat} {uCtor : Bool} {indU : Nat} {indTy : Spec.Expr} {nI nN : Nat}
      {allNms : List Lean.Name} {isRec isRefl uInd : Bool},
      E.lookup tn = some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor) → nI ≠ 0 →
      nF = 0) :
    FieldLawAt M pg E true := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B ht hc _ _ hix
    ls _ us _ args _ i hi _ _ _ _ _
  have hnI : nI ≠ 0 := by simpa using hix
  have := h ht hc hnI
  omega

/-! ## The guard at a use -/

/-- A level equivalent to zero stays so at every instantiation. -/
theorem inst_equiv_zero {l : VLevel} (h : l ≈ VLevel.zero) (ls : List VLevel) :
    l.inst ls ≈ VLevel.zero := by
  rw [VLevel.equiv_def] at h ⊢
  intro ns
  rw [VLevel.eval_inst, h]
  rfl

/-- A sort never `Prop` under the policy is not equivalent to zero. -/
theorem not_equiv_zero_of_neverProp {pg : ProjGuardPolicy} {a : VLevel}
    (h : projStructNeverProp pg a) : ¬ a ≈ VLevel.zero := by
  cases pg with
  | strictNeverZero =>
    intro he
    exact h [] (by rw [VLevel.equiv_def.mp he []]; rfl)
  | semEqZero => exact h

/-- **A structure's sort that is never `Prop` at a use is not always zero as declared**: were the
declared sort equivalent to zero, so would be every instantiation of it. -/
theorem not_equiv_zero_of_use {pg : ProjGuardPolicy} {l structLvl : VLevel} {ls : List VLevel}
    (h : projStructNeverProp pg structLvl) (hs : structLvl ≈ l.inst ls) : ¬ l ≈ VLevel.zero :=
  fun hl => not_equiv_zero_of_neverProp h
    (VLevel.equiv_def.mpr fun ns => by
      rw [VLevel.equiv_def.mp hs ns, VLevel.equiv_def.mp (inst_equiv_zero hl ls) ns])

/-- A sort equivalent to zero denotes the universe of propositions. -/
theorem univ_eval_of_equiv_zero {a : VLevel} (h : a ≈ VLevel.zero) (us : List Nat) :
    (univ (a.eval us) : V) = univZero := by
  rw [VLevel.equiv_def.mp h us]
  exact univ_zero

/-! ## A telescope read off its binders -/

theorem forallTel_inj_of_length : ∀ {Δ Δ' : List Spec.Expr} {B B' : Spec.Expr},
    Δ.length = Δ'.length →
    forallTel Δ B = forallTel Δ' B' → Δ = Δ' ∧ B = B'
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | A :: Δ, A' :: Δ', B, B', hl, h => by
    simp only [forallTel_cons, Spec.Expr.forallE.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := forallTel_inj_of_length (by simpa using hl) h
    exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

/-! ## Reading a telescope

A fit of a telescope puts each argument in its domain at the earlier ones (`fitsS_teleS_getD`). A
term reads only the bound variables it has (`SModel.evalS_congr_looseBVar`), and a domain of a
telescope that has the bound variable of an earlier binder makes the telescope after that binder
have it (`hasLooseBVar_forallTel_of_getD`). -/

/-- A fit of the specification's telescope puts each argument in its domain at the earlier ones. -/
theorem fitsS_teleS_getD (M : SModel V) (ns : List Nat) :
    ∀ (Δ : List Spec.Expr) (ρ as : List V), FitsS (teleS M ns Δ ρ) as → ∀ p < Δ.length,
      as.getD p empty ∈ˢ M.evalS ns ((as.take p).reverse ++ ρ) (Δ.getD p (.sort .zero))
  | [], _, _, _, p, hp => absurd hp (Nat.not_lt_zero _)
  | _ :: _, _, [], h, _, _ => h.elim
  | A :: Δ, ρ, a :: as, h, p, hp => by
    cases p with
    | zero => exact h.1
    | succ p =>
      have := fitsS_teleS_getD M ns Δ (a :: ρ) as h.2 p (by simpa using hp)
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using this

/-- **A term reads only its loose bound variables**: valuations that agree at every loose bound
variable of a term give it the same value. -/
theorem SModel.evalS_congr_looseBVar (M : SModel V) (ns : List Nat) :
    ∀ (e : Spec.Expr) (ρ ρ' : List V),
      (∀ i, e.hasLooseBVar i = true → ρ.getD i empty = ρ'.getD i empty) →
      M.evalS ns ρ e = M.evalS ns ρ' e
  | .bvar j, _, _, h => h j (by simp [Spec.Expr.hasLooseBVar])
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, ρ, ρ', h => by
    simp only [SModel.evalS]
    rw [M.evalS_congr_looseBVar ns f ρ ρ' fun i hi => h i (by simp [Spec.Expr.hasLooseBVar, hi]),
      M.evalS_congr_looseBVar ns a ρ ρ' fun i hi => h i (by simp [Spec.Expr.hasLooseBVar, hi])]
  | .lam A b, ρ, ρ', h => by
    simp only [SModel.evalS]
    rw [M.evalS_congr_looseBVar ns A ρ ρ' fun i hi => h i (by simp [Spec.Expr.hasLooseBVar, hi])]
    exact lamV_congr fun x _ => M.evalS_congr_looseBVar ns b (x :: ρ) (x :: ρ') fun i hi => by
      cases i with
      | zero => rfl
      | succ i => simpa using h i (by simp [Spec.Expr.hasLooseBVar, hi])
  | .forallE A B, ρ, ρ', h => by
    simp only [SModel.evalS]
    rw [M.evalS_congr_looseBVar ns A ρ ρ' fun i hi => h i (by simp [Spec.Expr.hasLooseBVar, hi])]
    exact piV_congr fun x _ => M.evalS_congr_looseBVar ns B (x :: ρ) (x :: ρ') fun i hi => by
      cases i with
      | zero => rfl
      | succ i => simpa using h i (by simp [Spec.Expr.hasLooseBVar, hi])
  | .letE A v b, ρ, ρ', h => by
    simp only [SModel.evalS]
    rw [M.evalS_congr_looseBVar ns v ρ ρ' fun i hi => h i (by simp [Spec.Expr.hasLooseBVar, hi])]
    exact M.evalS_congr_looseBVar ns b _ _ fun i hi => by
      cases i with
      | zero => rfl
      | succ i => simpa using h i (by simp [Spec.Expr.hasLooseBVar, hi])
  | .lit (.natVal _), _, _, _ => rfl
  | .lit (.strVal _), _, _, _ => rfl
  | .proj _ _ s, ρ, ρ', h => by
    simp only [SModel.evalS]
    rw [M.evalS_congr_looseBVar ns s ρ ρ' fun i hi => h i (by simp [Spec.Expr.hasLooseBVar, hi])]

/-- A domain of a telescope that has the bound variable `k + t`, the `t`-th domain under the `t`
binders before it, makes the telescope have `k`. -/
theorem hasLooseBVar_forallTel_of_getD (B : Spec.Expr) :
    ∀ (Δ : List Spec.Expr) (k t : Nat), t < Δ.length →
      (Δ.getD t (.sort .zero)).hasLooseBVar (k + t) = true → (forallTel Δ B).hasLooseBVar k = true
  | [], _, _, ht, _ => absurd ht (Nat.not_lt_zero _)
  | A :: Δ, k, 0, _, h => by
    simp only [forallTel_cons, Spec.Expr.hasLooseBVar, Bool.or_eq_true]
    exact .inl (by simpa using h)
  | A :: Δ, k, t + 1, ht, h => by
    simp only [forallTel_cons, Spec.Expr.hasLooseBVar, Bool.or_eq_true]
    refine .inr (hasLooseBVar_forallTel_of_getD B Δ (k + 1) t (by simpa using ht) ?_)
    rw [show k + 1 + t = k + (t + 1) by omega]
    simpa using h

private theorem getD_reverse_append_lt {α : Type _} (zs R : List α) {p : Nat} (d : α)
    (h : p < zs.length) : (zs.reverse ++ R).getD p d = zs.getD (zs.length - 1 - p) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
    List.getElem?_reverse h, ← List.getD_eq_getElem?_getD]

private theorem getD_reverse_append_ge {α : Type _} (zs R : List α) {p : Nat} (d : α)
    (h : zs.length ≤ p) : (zs.reverse ++ R).getD p d = R.getD (p - zs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h),
    List.length_reverse, ← List.getD_eq_getElem?_getD]

/-! ## The projection typing law

projDF types `.proj tn i s` at the field's domain read at the parameters and the earlier
projections of `s`. Its meaning in a model is the **projection typing law**: a member of the family
projects into that domain. It splits as the kernel's guard does:

* where the structure's sort at the use is never `Prop`, or the member is not the point, the law
  is a law of the model (`ProjTypeLawAt`);
* where the member is the point of a structure in `Prop`, the guard makes the projected field and
  every earlier field the rest of the telescope depends on propositions, and the law follows from
  the constructor-field law wherever the point is constructed along a fit of the constructor's
  telescope (`PointConstructedAt`, `proj_pt_mem_of_fit`): the field law reads each such field off
  the fit, and the fields nothing depends on do not reach the domain.

`proj_mem_of_laws` puts the two together, under projDF's guard at the use. -/

/-- **The projection typing law at a use, for the families with (`indexed`) or without indices**:
at a use instantiating the family's universe parameters by `ls`, a member `x` of the family at
parameters `ps` and indices `is`, where the family there is a type of the structure's sort at the
use (`l.inst ls`), projects at field `i` into the field's domain read at the parameters and the
earlier projections of `x`, wherever the structure's sort at the use is never `Prop` under the
policy or `x` is not the point. The sort is that of the telescope the declared type stands for. -/
def ProjTypeLawAt (M : SModel V) (pg : ProjGuardPolicy) (E : Spec.Env) (indexed : Bool) : Prop :=
  ∀ {tn ctorNm : Lean.Name} {indU nP nI nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {T : Spec.Expr} {Γ Δ : List Spec.Expr} {l : VLevel}
    {B : Spec.Expr},
    E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
    E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor) →
    T.ArityForm indU (nP + nI) Γ l → Δ.length = nP + nF → decide (nI ≠ 0) = indexed →
    ∀ (ls : List VLevel), ls.length = ctorU → ∀ (us : List Nat),
    StandsFor M (ls.map (VLevel.eval us)) T Γ l → ∀ (ps is : List V) (x : V),
    ps.length = nP → is.length = nI →
    appList (M.const tn (ls.map (VLevel.eval us))) (ps ++ is) ∈ˢ
      (univ ((l.inst ls).eval us) : V) →
    x ∈ˢ appList (M.const tn (ls.map (VLevel.eval us))) (ps ++ is) →
    ∀ i < nF, (projStructNeverProp pg (l.inst ls) ∨ x ≠ pt) →
      M.proj tn i x ∈ˢ M.evalS (ls.map (VLevel.eval us))
        (ps ++ (List.range i).map fun j => M.proj tn j x).reverse (Δ.getD (nP + i) (.sort .zero))

/-- **The projection typing law**: for the structure-like families and for the indexed ones. -/
def ProjTypeLaw (M : SModel V) (pg : ProjGuardPolicy) (E : Spec.Env) : Prop :=
  ProjTypeLawAt M pg E false ∧ ProjTypeLawAt M pg E true

/-- **The indexed remainder is vacuous** where no indexed single-constructor family has a field. -/
theorem projTypeLawAt_indexed_of_noFields {M : SModel V} {pg : ProjGuardPolicy} {E : Spec.Env}
    (h : ∀ {ctorNm : Lean.Name} {ctorU : Nat} {ctorTy : Spec.Expr} {tn : Lean.Name}
      {nP nF : Nat} {uCtor : Bool} {indU : Nat} {indTy : Spec.Expr} {nI nN : Nat}
      {allNms : List Lean.Name} {isRec isRefl uInd : Bool},
      E.lookup tn = some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor) → nI ≠ 0 →
      nF = 0) :
    ProjTypeLawAt M pg E true := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B ht hc _ _ hix
    _ _ _ _ _ _ _ _ _ _ _ i hi _
  have hnI : nI ≠ 0 := by simpa using hix
  have := h ht hc hnI
  omega

/-- **The point is constructed, at the families with (`indexed`) or without indices that have a
field**: where the point is a member of the family at a use, at parameters `ps` and indices, it is
the constructor applied to `ps` and fields along a fit of the constructor's declared telescope. -/
def PointConstructedAt (M : SModel V) (E : Spec.Env) (indexed : Bool) : Prop :=
  ∀ {tn ctorNm : Lean.Name} {indU nP nI nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {T : Spec.Expr} {Δ : List Spec.Expr} {B : Spec.Expr},
    E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
    E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor) →
    Δ.length = nP + nF → decide (nI ≠ 0) = indexed → 0 < nF →
    ∀ (ls : List VLevel), ls.length = ctorU → ∀ (us : List Nat) (ps is : List V),
    ps.length = nP → is.length = nI →
    (pt : V) ∈ˢ appList (M.const tn (ls.map (VLevel.eval us))) (ps ++ is) →
    ∃ fs : List V, FitsS (teleS M (ls.map (VLevel.eval us)) Δ []) (ps ++ fs) ∧
      appList (M.const ctorNm (ls.map (VLevel.eval us))) (ps ++ fs) = pt

/-- **The point is constructed**: at the structure-like families and at the indexed ones. -/
def PointConstructed (M : SModel V) (E : Spec.Env) : Prop :=
  PointConstructedAt M E false ∧ PointConstructedAt M E true

/-- **The indexed remainder of the point's construction is vacuous** where no indexed
single-constructor family has a field. -/
theorem pointConstructedAt_indexed_of_noFields {M : SModel V} {E : Spec.Env}
    (h : ∀ {ctorNm : Lean.Name} {ctorU : Nat} {ctorTy : Spec.Expr} {tn : Lean.Name}
      {nP nF : Nat} {uCtor : Bool} {indU : Nat} {indTy : Spec.Expr} {nI nN : Nat}
      {allNms : List Lean.Name} {isRec isRefl uInd : Bool},
      E.lookup tn = some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor) → nI ≠ 0 →
      nF = 0) :
    PointConstructedAt M E true := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Δ B ht hc _ hix hF
  have hnI : nI ≠ 0 := by simpa using hix
  have := h ht hc hnI
  omega

/-- **The point projects into its field where it is constructed**: at a fit of the constructor's
declared telescope whose constructed value is the point, the projection of the point at field `i`
lies in the field's domain at the parameters and the earlier projections, where that domain is a
proposition and so is the domain of every earlier field the rest of the telescope depends on. The
field law reads each of those fields off the fit (its sort is `Prop`, which the guard admits at
every use), and the fields nothing depends on do not reach the domain. -/
theorem proj_pt_mem_of_fit {M : SModel V} {pg : ProjGuardPolicy} {E : Spec.Env} {indexed : Bool}
    (hFL : FieldLawAt M pg E indexed)
    {tn ctorNm : Lean.Name} {indU nP nI nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {T : Spec.Expr} {Γ Δ : List Spec.Expr} {l : VLevel}
    {B : Spec.Expr}
    (h1 : E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (h2 : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor))
    (hT : T.ArityForm indU (nP + nI) Γ l) (hΔ : Δ.length = nP + nF)
    (hix : decide (nI ≠ 0) = indexed) {ls : List VLevel} (hls : ls.length = ctorU) (us : List Nat)
    (hst : StandsFor M (ls.map (VLevel.eval us)) T Γ l) {ps fs : List V}
    (hps : ps.length = nP) (hfit : FitsS (teleS M (ls.map (VLevel.eval us)) Δ []) (ps ++ fs))
    (hpt : appList (M.const ctorNm (ls.map (VLevel.eval us))) (ps ++ fs) = pt)
    {i : Nat} (hi : i < nF)
    (hdep : ∀ k < i, (forallTel (Δ.drop (nP + k + 1)) B).hasLooseBVar 0 = true →
      M.evalS (ls.map (VLevel.eval us)) (ps ++ (List.range k).map fun j => M.proj tn j pt).reverse
        (Δ.getD (nP + k) (.sort .zero)) ∈ˢ (univ 0 : V))
    (hfield : M.evalS (ls.map (VLevel.eval us))
      (ps ++ (List.range i).map fun j => M.proj tn j pt).reverse
        (Δ.getD (nP + i) (.sort .zero)) ∈ˢ (univ 0 : V)) :
    M.proj tn i pt ∈ˢ M.evalS (ls.map (VLevel.eval us))
      (ps ++ (List.range i).map fun j => M.proj tn j pt).reverse (Δ.getD (nP + i) (.sort .zero)) := by
  have hlen : (ps ++ fs).length = nP + nF := by rw [FitsS.length hfit, hΔ]
  have hfs : fs.length = nF := by rw [List.length_append, hps] at hlen; omega
  have htake : ∀ m, (ps ++ fs).take (nP + m) = ps ++ fs.take m := fun m => by
    rw [List.take_append, List.take_of_length_le (by omega), hps, Nat.add_sub_cancel_left]
  have hget : ∀ m, (ps ++ fs).getD (nP + m) empty = fs.getD m empty := fun m => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hps,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  -- the field law, at a field whose domain at the fit is a proposition
  have hread : ∀ m < nF, M.evalS (ls.map (VLevel.eval us)) (ps ++ fs.take m).reverse
      (Δ.getD (nP + m) (.sort .zero)) ∈ˢ (univ 0 : V) → M.proj tn m pt = fs.getD m empty := by
    intro m hm hdom
    have h := hFL h1 h2 hT hΔ hix ls hls us hst (ps ++ fs) hfit m hm (l.inst ls) .zero
      (VLevel.equiv_def.mpr fun _ => rfl) (by rw [htake]; exact hdom)
      (.inr (VLevel.equiv_def.mpr fun _ => rfl))
    rw [hpt, hget] at h
    exact h
  -- a field's domain reads only the earlier fields the telescope depends on
  have hagree : ∀ m < nF, (∀ k < m, (forallTel (Δ.drop (nP + k + 1)) B).hasLooseBVar 0 = true →
      M.proj tn k pt = fs.getD k empty) →
      M.evalS (ls.map (VLevel.eval us)) (ps ++ fs.take m).reverse (Δ.getD (nP + m) (.sort .zero)) =
        M.evalS (ls.map (VLevel.eval us)) (ps ++ (List.range m).map fun j => M.proj tn j pt).reverse
          (Δ.getD (nP + m) (.sort .zero)) := by
    intro m hm hk
    have hl1 : (fs.take m).length = m := by rw [List.length_take]; omega
    have hl2 : ((List.range m).map fun j => M.proj tn j pt).length = m := by simp
    rw [List.reverse_append, List.reverse_append]
    refine M.evalS_congr_looseBVar _ _ _ _ fun p hp => ?_
    by_cases hpm : p < m
    · rw [getD_reverse_append_lt _ _ _ (by omega), getD_reverse_append_lt _ _ _ (by omega), hl1, hl2]
      -- the field `m - 1 - p` is one the telescope depends on
      have hrel : (forallTel (Δ.drop (nP + (m - 1 - p) + 1)) B).hasLooseBVar 0 = true := by
        refine hasLooseBVar_forallTel_of_getD B _ 0 p (by simp; omega) ?_
        rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop,
          show nP + (m - 1 - p) + 1 + p = nP + m by omega, ← List.getD_eq_getElem?_getD]
        exact hp
      have hx : (fs.take m).getD (m - 1 - p) empty = fs.getD (m - 1 - p) empty := by
        simp [List.getD_eq_getElem?_getD, show m - 1 - p < m by omega]
      have hy : ((List.range m).map fun j => M.proj tn j pt).getD (m - 1 - p) empty =
          M.proj tn (m - 1 - p) pt := by
        simp [List.getD_eq_getElem?_getD, show m - 1 - p < m by omega]
      rw [hx, hy, hk _ (by omega) hrel]
    · rw [getD_reverse_append_ge _ _ _ (by omega), getD_reverse_append_ge _ _ _ (by omega), hl1, hl2]
  -- every earlier field the telescope depends on is read off the fit
  have key : ∀ m, m ≤ i → ∀ k < m,
      (forallTel (Δ.drop (nP + k + 1)) B).hasLooseBVar 0 = true →
        M.proj tn k pt = fs.getD k empty := by
    intro m
    induction m with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk hrel
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact ih (by omega) k hk hrel
      · refine hread k (by omega) ?_
        rw [hagree k (by omega) (ih (by omega))]
        exact hdep k (by omega) hrel
  -- the projected field
  have hyi : M.proj tn i pt = fs.getD i empty :=
    hread i hi (by rw [hagree i hi (key i (Nat.le_refl _))]; exact hfield)
  have hmem := fitsS_teleS_getD M _ Δ [] (ps ++ fs) hfit (nP + i) (by omega)
  rw [List.append_nil, htake, hget, hagree i hi (key i (Nat.le_refl _))] at hmem
  rw [hyi]
  exact hmem

/-- **The typing of a projection under the guard at its use**, from the laws: a member of the
family at a use projects at field `i` into the field's domain at the parameters and the earlier
projections, where the guard admits the field at that use (`projFieldAllowed`, the field's sort
holding its domain) and, unless the structure's sort at the use is never `Prop`, the domain of
every earlier field the rest of the telescope depends on is a proposition. -/
theorem proj_mem_of_laws {M : SModel V} {pg : ProjGuardPolicy} {E : Spec.Env} {indexed : Bool}
    (hT : ProjTypeLawAt M pg E indexed) (hFL : FieldLawAt M pg E indexed)
    (hP : PointConstructedAt M E indexed)
    {tn ctorNm : Lean.Name} {indU nP nI nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {T : Spec.Expr} {Γ Δ : List Spec.Expr} {l : VLevel}
    {B : Spec.Expr}
    (h1 : E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (h2 : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor))
    (hT' : T.ArityForm indU (nP + nI) Γ l) (hΔ : Δ.length = nP + nF)
    (hix : decide (nI ≠ 0) = indexed) {ls : List VLevel} (hls : ls.length = ctorU) (us : List Nat)
    (hst : StandsFor M (ls.map (VLevel.eval us)) T Γ l) {ps is : List V} {x : V}
    (hps : ps.length = nP) (his : is.length = nI)
    (hS : appList (M.const tn (ls.map (VLevel.eval us))) (ps ++ is) ∈ˢ
      (univ ((l.inst ls).eval us) : V))
    (hx : x ∈ˢ appList (M.const tn (ls.map (VLevel.eval us))) (ps ++ is))
    {i : Nat} (hi : i < nF) {fieldLvl : VLevel}
    (hdom : M.evalS (ls.map (VLevel.eval us))
      (ps ++ (List.range i).map fun j => M.proj tn j x).reverse
        (Δ.getD (nP + i) (.sort .zero)) ∈ˢ (univ (fieldLvl.eval us) : V))
    (hguard : projFieldAllowed pg (l.inst ls) fieldLvl)
    (hdep : ¬ projStructNeverProp pg (l.inst ls) → ∀ k < i,
      (forallTel (Δ.drop (nP + k + 1)) B).hasLooseBVar 0 = true →
      M.evalS (ls.map (VLevel.eval us)) (ps ++ (List.range k).map fun j => M.proj tn j x).reverse
        (Δ.getD (nP + k) (.sort .zero)) ∈ˢ (univ 0 : V)) :
    M.proj tn i x ∈ˢ M.evalS (ls.map (VLevel.eval us))
      (ps ++ (List.range i).map fun j => M.proj tn j x).reverse (Δ.getD (nP + i) (.sort .zero)) := by
  by_cases hnp : projStructNeverProp pg (l.inst ls)
  · exact hT h1 h2 hT' hΔ hix ls hls us hst ps is x hps his hS hx i hi (.inl hnp)
  by_cases hxp : x = pt
  · subst hxp
    have hzero : fieldLvl ≈ VLevel.zero := hguard.resolve_left hnp
    rw [univ_eval_of_equiv_zero hzero, ← univ_zero] at hdom
    obtain ⟨fs, hfit, hpt⟩ := hP h1 h2 hΔ hix (by omega) ls hls us ps is hps his hx
    exact proj_pt_mem_of_fit hFL h1 h2 hT' hΔ hix hls us hst hps hfit hpt hi (hdep hnp) hdom
  · exact hT h1 h2 hT' hΔ hix ls hls us hst ps is x hps his hS hx i hi (.inr hxp)

/-! ## The non-point field law and the η law

projBeta and structEta mean something in a model by two more laws. A projection of a constructed
value typed at a strict type is not the point; where its reading is not the point it is the field
(`NonPointFieldLawAt`, no guard). A member of a structure-like family is the constructor at the
parameters and the member's projections (`EtaLaw`). -/

/-- **The constructor-field law at a non-point reading, for the families with (`indexed`) or
without indices**: at a use, along a fit of the constructor's declared telescope, a reading of
field `i` of the constructed value that is not the point is the field. A reading that is the point
is not constrained, so the law needs no guard. -/
def NonPointFieldLawAt (M : SModel V) (E : Spec.Env) (indexed : Bool) : Prop :=
  ∀ {tn ctorNm : Lean.Name} {indU nP nI nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {T : Spec.Expr} {Δ : List Spec.Expr} {B : Spec.Expr},
    E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
    E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor) →
    Δ.length = nP + nF → decide (nI ≠ 0) = indexed →
    ∀ (ls : List VLevel), ls.length = ctorU → ∀ (us : List Nat) (args : List V),
    FitsS (teleS M (ls.map (VLevel.eval us)) Δ []) args → ∀ i < nF,
    M.proj tn i (appList (M.const ctorNm (ls.map (VLevel.eval us))) args) ≠ pt →
    M.proj tn i (appList (M.const ctorNm (ls.map (VLevel.eval us))) args) =
      args.getD (nP + i) empty

/-- **The non-point field law**: for the structure-like families and for the indexed ones. -/
def NonPointFieldLaw (M : SModel V) (E : Spec.Env) : Prop :=
  NonPointFieldLawAt M E false ∧ NonPointFieldLawAt M E true

/-- **The indexed remainder of the non-point field law is vacuous** where no indexed
single-constructor family has a field. -/
theorem nonPointFieldLawAt_indexed_of_noFields {M : SModel V} {E : Spec.Env}
    (h : ∀ {ctorNm : Lean.Name} {ctorU : Nat} {ctorTy : Spec.Expr} {tn : Lean.Name}
      {nP nF : Nat} {uCtor : Bool} {indU : Nat} {indTy : Spec.Expr} {nI nN : Nat}
      {allNms : List Lean.Name} {isRec isRefl uInd : Bool},
      E.lookup tn = some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor) → nI ≠ 0 →
      nF = 0) :
    NonPointFieldLawAt M E true := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Δ B ht hc _ hix
    _ _ _ _ _ i hi _
  have hnI : nI ≠ 0 := by simpa using hix
  have := h ht hc hnI
  omega

/-- **The η law**: at a use of a structure-like family without indices and recursion, a member of
the family at parameters, where the family there is a type, is the constructor applied to the
parameters and to the member's projections. -/
def EtaLaw (M : SModel V) (E : Spec.Env) : Prop :=
  ∀ {tn ctorNm : Lean.Name} {indU nP nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRefl uInd uCtor : Bool} {T : Spec.Expr} {Δ : List Spec.Expr} {B : Spec.Expr},
    E.lookup tn = some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] false isRefl uInd) →
    E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor) →
    Δ.length = nP + nF →
    ∀ (ls : List VLevel), ls.length = indU → ∀ (us : List Nat) (ps : List V) (x : V),
    ps.length = nP → IsTy (appList (M.const tn (ls.map (VLevel.eval us))) ps) →
    x ∈ˢ appList (M.const tn (ls.map (VLevel.eval us))) ps →
    x = appList (M.const ctorNm (ls.map (VLevel.eval us)))
      (ps ++ (List.range nF).map fun j => M.proj tn j x)

/-- **The projection laws of a model**: what the projection rules mean in it, the field law, the
typing law, the point constructed, the non-point field law and the η law. -/
structure ProjLaws (M : SModel V) (pg : ProjGuardPolicy) (E : Spec.Env) : Prop where
  field : FieldLaw M pg E
  typing : ProjTypeLaw M pg E
  point : PointConstructed M E
  nonPoint : NonPointFieldLaw M E
  eta : EtaLaw M E

theorem FieldLaw.at {M : SModel V} {pg : ProjGuardPolicy} {E : Spec.Env} (h : FieldLaw M pg E) :
    ∀ b, FieldLawAt M pg E b
  | false => h.1
  | true => h.2

theorem ProjTypeLaw.at {M : SModel V} {pg : ProjGuardPolicy} {E : Spec.Env}
    (h : ProjTypeLaw M pg E) : ∀ b, ProjTypeLawAt M pg E b
  | false => h.1
  | true => h.2

theorem PointConstructed.at {M : SModel V} {E : Spec.Env} (h : PointConstructed M E) :
    ∀ b, PointConstructedAt M E b
  | false => h.1
  | true => h.2

theorem NonPointFieldLaw.at {M : SModel V} {E : Spec.Env} (h : NonPointFieldLaw M E) :
    ∀ b, NonPointFieldLawAt M E b
  | false => h.1
  | true => h.2

/-! ## Positive control: a hand model of `Prod` -/

namespace ProdControl

/-- `Prod.{u, v} : Sort u → Sort v → Sort (max 1 u v)`. -/
def prodTy : Spec.Expr :=
  forallTel [.sort (.param 0), .sort (.param 1)]
    (.sort (.max (.succ .zero) (.max (.param 0) (.param 1))))

/-- The constructor's binders: `α β (fst : α) (snd : β)`. -/
def mkTel : List Spec.Expr := [.sort (.param 0), .sort (.param 1), .bvar 1, .bvar 1]

/-- `Prod.mk.{u, v} : {α : Sort u} → {β : Sort v} → α → β → Prod α β`. -/
def mkTy : Spec.Expr :=
  forallTel mkTel (.app (.app (.const `Prod [.param 0, .param 1]) (.bvar 3)) (.bvar 2))

/-- The environment with `Prod` and `Prod.mk`. -/
def prodEnv : Spec.Env :=
  (Spec.Env.empty.extend (.inductInfo `Prod 2 prodTy 2 0 0 [`Prod] [`Prod.mk] false false false))
    |>.extend (.ctorInfo `Prod.mk 2 mkTy `Prod 0 2 2 false)

/-- A pair, as a right-nested chain behind a tag. -/
noncomputable def pairVal (a b : V) : V := spair pt (spair a (spair b pt))

/-- **The hand model**: `Prod.mk` builds the chain, every other constant is empty, and a
projection reads the chain. -/
noncomputable def prodModel : SModel V where
  const c ns :=
    if c = `Prod.mk then
      lamV (univ (ns.getD 0 0)) fun α => lamV (univ (ns.getD 1 0)) fun β =>
        lamV α fun a => lamV β fun b => pairVal a b
    else empty
  proj _ i x := ConLeche.field (i + 1) x

theorem prodEnv_lookup (n : Lean.Name) : prodEnv.lookup n =
    if n = `Prod.mk then some (.ctorInfo `Prod.mk 2 mkTy `Prod 0 2 2 false)
    else if n = `Prod then
      some (.inductInfo `Prod 2 prodTy 2 0 0 [`Prod] [`Prod.mk] false false false)
    else none := rfl

/-- **Positive control: the hand model of `Prod` satisfies the field law.** -/
theorem prodModel_fieldLaw (pg : ProjGuardPolicy) :
    FieldLaw (prodModel (V := V)) pg prodEnv := by
  suffices h : ∀ b, FieldLawAt (prodModel (V := V)) pg prodEnv b from ⟨h false, h true⟩
  intro b tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B _ hc _ hΔ _
    ls _ us _ args hfit i hi _ _ _ _ _
  generalize ls.map (VLevel.eval us) = ns at hfit ⊢
  rw [prodEnv_lookup] at hc
  by_cases h1 : ctorNm = `Prod.mk
  · rw [ite_eq_left h1] at hc
    simp only [Option.some.injEq, ConstInfo.ctorInfo.injEq] at hc
    obtain ⟨-, -, hty, rfl, -, rfl, rfl, -⟩ := hc
    subst h1
    obtain ⟨rfl, -⟩ := forallTel_inj_of_length (Δ := mkTel) (Δ' := Δ) (by rw [hΔ]; rfl) hty
    match args, hfit with
    | [α, β, a, b'], ⟨hα, hβ, ha, hb, _⟩ =>
      have hα' : α ∈ˢ (univ (ns.getD 0 0) : V) := by
        simpa [SModel.evalS, Lean4Lean.VLevel.eval, mkTel] using hα
      have hβ' : β ∈ˢ (univ (ns.getD 1 0) : V) := by
        simpa [SModel.evalS, Lean4Lean.VLevel.eval, mkTel] using hβ
      have ha' : a ∈ˢ α := by simpa [SModel.evalS, mkTel] using ha
      have hb' : b' ∈ˢ β := by simpa [SModel.evalS, mkTel] using hb
      have hval : appList ((prodModel (V := V)).const `Prod.mk ns) [α, β, a, b'] =
          pairVal a b' := by
        simp only [appList, List.foldl, prodModel, ↓reduceIte]
        rw [app_lamV hα', app_lamV hβ', app_lamV ha', app_lamV hb']
      show ConLeche.field (i + 1) _ = _
      rw [hval]
      match i, hi with
      | 0, _ => simp [pairVal, ConLeche.field, sfst_spair, ssnd_spair]
      | 1, _ => simp [pairVal, ConLeche.field, sfst_spair, ssnd_spair]
  · rw [ite_eq_right h1] at hc
    by_cases h2 : ctorNm = `Prod
    · rw [ite_eq_left h2] at hc
      simp at hc
    · rw [ite_eq_right h2] at hc
      cases hc

end ProdControl

/-! ## The guard at the use: `Box` at `u := 1` and at `u := 0` -/

namespace BoxControl

/-- `Box.{u} (α : Sort u) : Sort u`. -/
def boxTy : Spec.Expr := forallTel [.sort (.param 0)] (.sort (.param 0))

/-- The constructor's binders: `{α : Sort u} (val : α)`. -/
def mkTel : List Spec.Expr := [.sort (.param 0), .bvar 0]

/-- `Box.mk.{u} : {α : Sort u} → α → Box α`. -/
def mkTy : Spec.Expr := forallTel mkTel (.app (.const `Box [.param 0]) (.bvar 1))

/-- The environment with `Box` and `Box.mk`. -/
def boxEnv : Spec.Env :=
  (Spec.Env.empty.extend (.inductInfo `Box 1 boxTy 1 0 0 [`Box] [`Box.mk] false false false))
    |>.extend (.ctorInfo `Box.mk 1 mkTy `Box 0 1 1 false)

/-- A one-field chain behind a tag. -/
noncomputable def boxVal (a : V) : V := spair pt (spair a pt)

/-- **The hand model**: `Box.mk` builds the chain, every other constant is empty, and a
projection reads the chain. -/
noncomputable def boxModel : SModel V where
  const c ns :=
    if c = `Box.mk then lamV (univ (ns.getD 0 0)) fun α => lamV α fun a => boxVal a
    else empty
  proj _ i x := ConLeche.field (i + 1) x

theorem boxEnv_lookup (n : Lean.Name) : boxEnv.lookup n =
    if n = `Box.mk then some (.ctorInfo `Box.mk 1 mkTy `Box 0 1 1 false)
    else if n = `Box then
      some (.inductInfo `Box 1 boxTy 1 0 0 [`Box] [`Box.mk] false false false)
    else none := rfl

theorem boxEnv_lookup_mk :
    boxEnv.lookup `Box.mk = some (.ctorInfo `Box.mk 1 mkTy `Box 0 1 1 false) :=
  Spec.Env.lookup_extend_self _ _

theorem boxEnv_lookup_Box :
    boxEnv.lookup `Box = some (.inductInfo `Box 1 boxTy 1 0 0 [`Box] [`Box.mk] false false false) :=
  (Spec.Env.lookup_extend_ne _ _ (by simp [ConstInfo.name])).trans
    (Spec.Env.lookup_extend_self _ _)

/-- **The hand model of `Box` reads every field of a constructed value**, at every use, the
point included. -/
theorem boxModel_read {tn ctorNm : Lean.Name} {nP nF ctorU : Nat} {uCtor : Bool}
    {Δ : List Spec.Expr} {B : Spec.Expr}
    (hc : boxEnv.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor))
    (hΔ : Δ.length = nP + nF) {ns : List Nat} {args : List V}
    (hfit : FitsS (teleS (boxModel (V := V)) ns Δ []) args) {i : Nat} (hi : i < nF) :
    (boxModel (V := V)).proj tn i (appList ((boxModel (V := V)).const ctorNm ns) args) =
      args.getD (nP + i) empty := by
  rw [boxEnv_lookup] at hc
  by_cases h1 : ctorNm = `Box.mk
  · rw [ite_eq_left h1] at hc
    simp only [Option.some.injEq, ConstInfo.ctorInfo.injEq] at hc
    obtain ⟨-, -, hty, rfl, -, rfl, rfl, -⟩ := hc
    subst h1
    obtain ⟨rfl, -⟩ := forallTel_inj_of_length (Δ := mkTel) (Δ' := Δ) (by rw [hΔ]; rfl) hty
    match args, hfit with
    | [α, a], ⟨hα, ha, _⟩ =>
      have hα' : α ∈ˢ (univ (ns.getD 0 0) : V) := by
        simpa [SModel.evalS, Lean4Lean.VLevel.eval, mkTel] using hα
      have ha' : a ∈ˢ α := by simpa [SModel.evalS, mkTel] using ha
      have hval : appList ((boxModel (V := V)).const `Box.mk ns) [α, a] = boxVal a := by
        simp only [appList, List.foldl, boxModel, ↓reduceIte]
        rw [app_lamV hα', app_lamV ha']
      show ConLeche.field (i + 1) _ = _
      rw [hval]
      match i, hi with
      | 0, _ => simp [boxVal, ConLeche.field, sfst_spair, ssnd_spair]
  · rw [ite_eq_right h1] at hc
    by_cases h2 : ctorNm = `Box
    · rw [ite_eq_left h2] at hc
      simp at hc
    · rw [ite_eq_right h2] at hc
      cases hc

/-- **The hand model of `Box` has the law**, at every use. -/
theorem boxModel_fieldLaw (pg : ProjGuardPolicy) : FieldLaw (boxModel (V := V)) pg boxEnv := by
  suffices h : ∀ b, FieldLawAt (boxModel (V := V)) pg boxEnv b from ⟨h false, h true⟩
  intro b tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B _ hc _ hΔ _
    ls _ us _ args hfit i hi _ _ _ _ _
  exact boxModel_read hc hΔ hfit hi

/-- **Positive control: the hand model of `Box` has the non-point field law**, at every use. -/
theorem boxModel_nonPointFieldLaw : NonPointFieldLaw (boxModel (V := V)) boxEnv := by
  suffices h : ∀ b, NonPointFieldLawAt (boxModel (V := V)) boxEnv b from ⟨h false, h true⟩
  intro b tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Δ B _ hc hΔ _
    ls _ us args hfit i hi _
  exact boxModel_read hc hΔ hfit hi

/-- `u` instantiated at `1` is never `Prop`, under either policy. -/
theorem neverProp_one (pg : ProjGuardPolicy) :
    projStructNeverProp pg ((VLevel.param 0).inst [.succ .zero]) := by
  show projStructNeverProp pg (.succ .zero)
  cases pg
  · exact fun ls => by simp [VLevel.eval]
  · intro h
    have := VLevel.equiv_def.mp h []
    simp [VLevel.eval] at this

/-- **At `u := 1` the guard admits the data field**: the structure's sort there, `u`
instantiated at `1`, is never zero under either policy. -/
theorem box_use_admitted (pg : ProjGuardPolicy) :
    projFieldAllowed pg ((VLevel.param 0).inst [.succ .zero]) (.succ .zero) :=
  .inl (neverProp_one pg)

/-- **The declared sort would have refused it under the syntactic policy**: `u` is not never zero,
and the field's sort `1` is not zero. -/
theorem box_declared_refused :
    ¬ projFieldAllowed .strictNeverZero (VLevel.param 0) (.succ .zero) := by
  rintro (h | h)
  · exact h [] rfl
  · have := VLevel.equiv_def.mp h []
    simp [VLevel.eval] at this

/-- **The law at `u := 1`**: the hand model reads the field of `Box.mk a`, for a type `α` and a
member `a`, as `a`, admitted by the guard at the use. -/
theorem boxModel_val_at_one (pg : ProjGuardPolicy) {α a : V} (hα : α ∈ˢ (univ 1 : V))
    (ha : a ∈ˢ α) :
    (boxModel (V := V)).proj `Box 0 (appList ((boxModel (V := V)).const `Box.mk [1]) [α, a]) =
      a := by
  have hfit : FitsS (teleS (boxModel (V := V)) ([VLevel.succ .zero].map (VLevel.eval [])) mkTel [])
      [α, a] := by
    show _ ∧ _ ∧ True
    exact ⟨by simpa [SModel.evalS, VLevel.eval] using hα, by simpa [SModel.evalS] using ha,
      trivial⟩
  have hdom : (boxModel (V := V)).evalS ([VLevel.succ .zero].map (VLevel.eval []))
      ([α, a].take (1 + 0)).reverse (mkTel.getD (1 + 0) (.sort .zero)) ∈ˢ
        (univ ((VLevel.succ .zero).eval []) : V) := by
    simpa [SModel.evalS, mkTel, VLevel.eval] using hα
  exact (boxModel_fieldLaw pg).1 (tn := `Box) (ctorNm := `Box.mk) (Γ := [.sort (.param 0)])
    (Δ := mkTel) (l := .param 0) (B := .app (.const `Box [.param 0]) (.bvar 1))
    boxEnv_lookup_Box boxEnv_lookup_mk (.literal rfl) rfl rfl [.succ .zero] rfl [] .written [α, a]
    hfit 0
    (by decide) (.succ .zero) (.succ .zero) (VLevel.equiv_def.mpr fun _ => rfl) hdom
    (box_use_admitted pg)

/-- **At `u := 0` the guard refuses a field of a data sort**: the structure, `Box.{0} α`, is a
proposition. -/
theorem box_zero_refused (pg : ProjGuardPolicy) :
    ¬ projFieldAllowed pg ((VLevel.param 0).inst [.zero]) (.succ .zero) := by
  rintro (h | h)
  · exact not_equiv_zero_of_neverProp h (VLevel.equiv_def.mpr fun _ => rfl)
  · have := VLevel.equiv_def.mp h []
    simp [VLevel.eval] at this

/-- At `u := 0` `Box`'s field is a proof (its sort `u` is `0` there), and the guard admits it by
its sort: a block declared at `Sort u` has no field of a data sort at `u := 0`. -/
theorem box_zero_proof_admitted (pg : ProjGuardPolicy) :
    projFieldAllowed pg ((VLevel.param 0).inst [.zero]) ((VLevel.param 0).inst [.zero]) :=
  .inr (VLevel.equiv_def.mpr fun _ => rfl)

/-- The declared sort under the semantic policy would have admitted every field of `Box` at every
use, `u := 0` included: `u` is not equivalent to zero. -/
theorem box_zero_declared_admitted (fieldLvl : VLevel) :
    projFieldAllowed .semEqZero (VLevel.param 0) fieldLvl := by
  left
  intro h
  have := VLevel.equiv_def.mp h [1]
  simp [VLevel.eval] at this

end BoxControl

/-! ## Negative control: a family with a point it does not construct -/

namespace JunkBoxControl

open BoxControl

/-- **A junk model of `Box`**: `Box α` is the proposition holding the point, at every `α`, while
`Box.mk` and the projection are `boxModel`'s. -/
noncomputable def junkBoxModel : SModel V where
  const c ns :=
    if c = `Box then lamV (univ (ns.getD 0 0)) fun _ => unitSet
    else (boxModel (V := V)).const c ns
  proj _ i x := ConLeche.field (i + 1) x

theorem junkBox_const (ns : List Nat) : (junkBoxModel (V := V)).const `Box ns =
    lamV (univ (ns.getD 0 0)) fun _ => unitSet := by
  simp [junkBoxModel]

theorem junkBox_empty : appList ((junkBoxModel (V := V)).const `Box
    ([VLevel.succ .zero].map (VLevel.eval []))) ([empty] ++ []) = unitSet := by
  rw [junkBox_const]
  show app _ empty = unitSet
  exact app_lamV (empty_mem_univ _)

/-- **Negative control: the projection typing law is a law**: in the junk model, `Box ∅` at
`u := 1` holds the point, whose field is the point, not a member of the empty field type, though
the structure's sort there is never `Prop`. -/
theorem junkBox_projType_fails (pg : ProjGuardPolicy) :
    ¬ ProjTypeLawAt (junkBoxModel (V := V)) pg boxEnv false := fun h => by
  have hS : appList ((junkBoxModel (V := V)).const `Box
      ([VLevel.succ .zero].map (VLevel.eval []))) ([empty] ++ []) ∈ˢ
        (univ (((VLevel.param 0).inst [.succ .zero]).eval []) : V) := by
    rw [junkBox_empty]; exact unitSet_mem_univ _
  have hx : (pt : V) ∈ˢ appList ((junkBoxModel (V := V)).const `Box
      ([VLevel.succ .zero].map (VLevel.eval []))) ([empty] ++ []) := by
    rw [junkBox_empty]; exact mem_unitSet_iff.mpr rfl
  have := h (tn := `Box) (ctorNm := `Box.mk) (Γ := [.sort (.param 0)]) (Δ := mkTel)
    (l := .param 0) (B := .app (.const `Box [.param 0]) (.bvar 1))
    boxEnv_lookup_Box boxEnv_lookup_mk (.literal rfl) rfl rfl [.succ .zero] rfl [] .written [empty]
    [] pt rfl rfl hS hx 0 (by decide) (.inl (neverProp_one pg))
  have hf : (junkBoxModel (V := V)).proj `Box 0 pt = pt := ConLeche.Sem.field_pt 1
  rw [hf] at this
  exact not_mem_empty _ (by simpa [SModel.evalS, mkTel] using this)

/-- **Negative control: the junk point is not constructed**: `Box ∅` holds the point, and no
field fits the constructor's telescope there. -/
theorem junkBox_point_unconstructed :
    ¬ PointConstructedAt (junkBoxModel (V := V)) boxEnv false := fun h => by
  have hx : (pt : V) ∈ˢ appList ((junkBoxModel (V := V)).const `Box
      ([VLevel.succ .zero].map (VLevel.eval []))) ([empty] ++ []) := by
    rw [junkBox_empty]; exact mem_unitSet_iff.mpr rfl
  obtain ⟨fs, hfit, -⟩ := h (tn := `Box) (ctorNm := `Box.mk) (Δ := mkTel)
    (B := .app (.const `Box [.param 0]) (.bvar 1))
    boxEnv_lookup_Box boxEnv_lookup_mk rfl rfl (by decide) [.succ .zero] rfl [] [empty] []
    rfl rfl hx
  match fs, hfit with
  | [a], ⟨_, ha, _⟩ => exact not_mem_empty a (by simpa [SModel.evalS, mkTel] using ha)

theorem junkBox_mk (ns : List Nat) : (junkBoxModel (V := V)).const `Box.mk ns =
    lamV (univ (ns.getD 0 0)) fun α => lamV α fun a => boxVal a := by
  simp [junkBoxModel, boxModel]

/-- A one-field chain is not the point. -/
theorem boxVal_ne_pt {a : V} (ha : a ≠ pt) : boxVal a ≠ pt := fun h => by
  have h2 := congrArg ssnd h
  rw [boxVal, ssnd_spair, ssnd_pt] at h2
  have h3 := congrArg sfst h2
  rw [sfst_spair, sfst_pt] at h3
  exact ha h3

/-- **Negative control: the η law is a law**: in the junk model, `Box Prop` at `u := 1` holds the
point, and the constructor at `Prop` and the point's field, the point, is not the point: the
point is not a proposition, so `Box.mk` at it is off its domain. -/
theorem junkBox_eta_fails : ¬ EtaLaw (junkBoxModel (V := V)) boxEnv := fun h => by
  have h01 : (univ 0 : V) ∈ˢ (univ (([VLevel.succ .zero].map (VLevel.eval [])).getD 0 0) : V) :=
    univ_mem_univ 0
  have hS : appList ((junkBoxModel (V := V)).const `Box
      ([VLevel.succ .zero].map (VLevel.eval []))) [univ 0] = unitSet := by
    rw [junkBox_const]
    exact app_lamV h01
  have hx : (pt : V) ∈ˢ appList ((junkBoxModel (V := V)).const `Box
      ([VLevel.succ .zero].map (VLevel.eval []))) [univ 0] := by
    rw [hS]; exact mem_unitSet_iff.mpr rfl
  have hty : IsTy (appList ((junkBoxModel (V := V)).const `Box
      ([VLevel.succ .zero].map (VLevel.eval []))) [univ 0]) := by
    rw [hS]; exact IsTy_of_mem_univ (unitSet_mem_univ 0)
  have := h (tn := `Box) (ctorNm := `Box.mk) (Δ := mkTel)
    (B := .app (.const `Box [.param 0]) (.bvar 1))
    boxEnv_lookup_Box boxEnv_lookup_mk rfl [.succ .zero] rfl [] [univ 0] pt rfl hty hx
  have hne : lamV (univ 0 : V) (fun a => boxVal a) ≠ pt :=
    lamV_ne_pt_of (empty_mem_univ 0) (boxVal_ne_pt (ne_pt_of_mem_univZero
      (univ_zero (V := V) ▸ empty_mem_univ 0)))
  have hoff : app (lamV (univ 0 : V) fun a => boxVal a) pt = empty := by
    rw [lamV_eq_graph hne]
    exact app_graph_of_not_mem (by rw [univ_zero]; exact pt_not_mem_univZero)
  have hval : appList ((junkBoxModel (V := V)).const `Box.mk
      ([VLevel.succ .zero].map (VLevel.eval [])))
      ([univ 0] ++ (List.range 1).map fun j => (junkBoxModel (V := V)).proj `Box j pt) = empty := by
    rw [junkBox_mk]
    show app (app (lamV _ fun α => lamV α fun a => boxVal a) (univ 0)) (ConLeche.field 1 pt) = empty
    rw [app_lamV h01, ConLeche.Sem.field_pt]
    exact hoff
  rw [hval] at this
  exact ne_pt_of_mem_univZero (univ_zero (V := V) ▸ empty_mem_univ 0) this.symm

end JunkBoxControl

/-! ## The point of a structure in `Prop`: a hand model of `Nonempty` -/

namespace NonemptyControl

/-- `Nonempty.{u} (α : Sort u) : Prop`. -/
def nonemptyTy : Spec.Expr := forallTel [.sort (.param 0)] (.sort .zero)

/-- The constructor's binders: `{α : Sort u} (val : α)`. -/
def mkTel : List Spec.Expr := [.sort (.param 0), .bvar 0]

/-- `Nonempty.intro.{u} : {α : Sort u} → α → Nonempty α`. -/
def mkTy : Spec.Expr := forallTel mkTel (.app (.const `Nonempty [.param 0]) (.bvar 1))

/-- The environment with `Nonempty` and `Nonempty.intro`. -/
def nonemptyEnv : Spec.Env :=
  (Spec.Env.empty.extend (.inductInfo `Nonempty 1 nonemptyTy 1 0 0 [`Nonempty]
    [`Nonempty.intro] false false false))
    |>.extend (.ctorInfo `Nonempty.intro 1 mkTy `Nonempty 0 1 1 false)

/-- **The hand model, without junk**: `Nonempty α` is the truth of `α` having a member, its proof
`Nonempty.intro` is the point, and a projection reads the chain. -/
noncomputable def nonemptyModel : SModel V where
  const c ns :=
    if c = `Nonempty then lamV (univ (ns.getD 0 0)) fun α => truthVal (∃ a, a ∈ˢ α)
    else if c = `Nonempty.intro then lamV (univ (ns.getD 0 0)) fun α => lamV α fun _ => pt
    else empty
  proj _ i x := ConLeche.field (i + 1) x

theorem nonemptyEnv_lookup (n : Lean.Name) : nonemptyEnv.lookup n =
    if n = `Nonempty.intro then some (.ctorInfo `Nonempty.intro 1 mkTy `Nonempty 0 1 1 false)
    else if n = `Nonempty then
      some (.inductInfo `Nonempty 1 nonemptyTy 1 0 0 [`Nonempty] [`Nonempty.intro] false false
        false)
    else none := rfl

theorem nonemptyEnv_lookup_intro : nonemptyEnv.lookup `Nonempty.intro =
    some (.ctorInfo `Nonempty.intro 1 mkTy `Nonempty 0 1 1 false) :=
  Spec.Env.lookup_extend_self _ _

theorem nonemptyEnv_lookup_Nonempty : nonemptyEnv.lookup `Nonempty =
    some (.inductInfo `Nonempty 1 nonemptyTy 1 0 0 [`Nonempty] [`Nonempty.intro] false false
      false) :=
  (Spec.Env.lookup_extend_ne _ _ (by simp [ConstInfo.name])).trans
    (Spec.Env.lookup_extend_self _ _)

theorem truthVal_ne_pt (p : Prop) : (truthVal p : V) ≠ pt :=
  ne_pt_of_mem_univZero (univ_zero (V := V) ▸ truthVal_mem_univ_all p 0)

open Classical in
/-- `Nonempty α` is the truth of `α` having a member, at a type `α`, and empty off the universe. -/
theorem app_nonempty (n : Nat) (α : V) :
    app (lamV (univ n) fun α => (truthVal (∃ a, a ∈ˢ α) : V)) α =
      if α ∈ˢ (univ n : V) then truthVal (∃ a, a ∈ˢ α) else empty := by
  by_cases hα : α ∈ˢ (univ n : V)
  · rw [ite_eq_left hα, app_lamV hα]
  · rw [ite_eq_right hα]
    have hne : lamV (univ n) (fun α => (truthVal (∃ a, a ∈ˢ α) : V)) ≠ pt :=
      lamV_ne_pt_of (empty_mem_univ n) (truthVal_ne_pt _)
    rw [lamV_eq_graph hne]
    exact app_graph_of_not_mem hα

open Classical in
/-- A member of `Nonempty α` is the point, and `α` has a member. -/
theorem mem_nonempty {n : Nat} {α x : V}
    (h : x ∈ˢ app (lamV (univ n) fun α => (truthVal (∃ a, a ∈ˢ α) : V)) α) :
    x = pt ∧ α ∈ˢ (univ n : V) ∧ ∃ a, a ∈ˢ α := by
  rw [app_nonempty] at h
  by_cases hα : α ∈ˢ (univ n : V)
  · rw [ite_eq_left hα] at h
    obtain ⟨ha, rfl⟩ := mem_truthVal.mp h
    exact ⟨rfl, hα, ha⟩
  · rw [ite_eq_right hα] at h
    exact absurd h (not_mem_empty _)

/-- The one structure of the environment: `Nonempty`, with one parameter, no index, the constructor
`Nonempty.intro`, and its declared type. -/
theorem lookup_struct {tn ctorNm : Lean.Name} {indU nP nI nN : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd : Bool} {T : Spec.Expr}
    (h : nonemptyEnv.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl
      uInd)) :
    tn = `Nonempty ∧ ctorNm = `Nonempty.intro ∧ nP = 1 ∧ nI = 0 ∧ T = nonemptyTy := by
  rw [nonemptyEnv_lookup] at h
  by_cases h1 : tn = `Nonempty.intro
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : tn = `Nonempty
  · rw [ite_eq_left h2] at h
    simp only [Option.some.injEq, ConstInfo.inductInfo.injEq] at h
    obtain ⟨-, -, hty, rfl, rfl, -, -, hcs, -⟩ := h
    injection hcs with hcs
    exact ⟨h2, hcs.symm, rfl, rfl, hty.symm⟩
  · rw [ite_eq_right h2] at h; cases h

/-- The one constructor of the environment: `Nonempty.intro`, over `mkTel`. -/
theorem lookup_ctor {ctorNm tn : Lean.Name} {ctorU nP nF : Nat} {uCtor : Bool}
    {Δ : List Spec.Expr} {B : Spec.Expr}
    (h : nonemptyEnv.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel Δ B) tn 0 nP nF uCtor))
    (hΔ : Δ.length = nP + nF) :
    ctorNm = `Nonempty.intro ∧ tn = `Nonempty ∧ nP = 1 ∧ nF = 1 ∧ Δ = mkTel := by
  rw [nonemptyEnv_lookup] at h
  by_cases h1 : ctorNm = `Nonempty.intro
  · rw [ite_eq_left h1] at h
    simp only [Option.some.injEq, ConstInfo.ctorInfo.injEq] at h
    obtain ⟨-, -, hty, rfl, -, rfl, rfl, -⟩ := h
    obtain ⟨rfl, -⟩ := forallTel_inj_of_length (Δ := mkTel) (Δ' := Δ) (by rw [hΔ]; rfl) hty
    exact ⟨h1, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : ctorNm = `Nonempty
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h; cases h

theorem const_nonempty (ns : List Nat) : (nonemptyModel (V := V)).const `Nonempty ns =
    lamV (univ (ns.getD 0 0)) fun α => truthVal (∃ a, a ∈ˢ α) := by
  simp [nonemptyModel]

theorem const_intro (ns : List Nat) : (nonemptyModel (V := V)).const `Nonempty.intro ns =
    lamV (univ (ns.getD 0 0)) fun α => lamV α fun _ => pt := by
  simp [nonemptyModel]

/-- `Nonempty.intro` at a type and a member of it is the point. -/
theorem intro_val {ns : List Nat} {α a : V} (hα : α ∈ˢ (univ (ns.getD 0 0) : V)) (ha : a ∈ˢ α) :
    appList ((nonemptyModel (V := V)).const `Nonempty.intro ns) [α, a] = pt := by
  rw [const_intro]
  show app (app _ α) a = pt
  rw [app_lamV hα, app_lamV ha]

/-- **Positive control: the guarded typing law holds in the model without junk**: a member of
`Nonempty α` is the point, and the structure, declared at `Prop`, is `Prop` at every use, so the
law asks nothing of the point. -/
theorem nonemptyModel_projTypeLaw (pg : ProjGuardPolicy) :
    ProjTypeLawAt (nonemptyModel (V := V)) pg nonemptyEnv false := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B h1 _ hT _ _
    ls _ us _ ps is x hps his _ hx i _ hguard
  obtain ⟨rfl, -, rfl, rfl, rfl⟩ := lookup_struct h1
  obtain ⟨-, rfl⟩ := Spec.Expr.ArityForm.literal_eq (Δ := [.sort (.param 0)]) (l := .zero) hT rfl
  match ps, is, hps, his with
  | [α], [], _, _ =>
    rw [const_nonempty] at hx
    obtain ⟨rfl, -, -⟩ := mem_nonempty (show x ∈ˢ app _ α from hx)
    rcases hguard with hnp | hne
    · exact absurd (VLevel.equiv_def.mpr fun _ => rfl) (not_equiv_zero_of_neverProp hnp)
    · exact absurd rfl hne

/-- **The hand model of `Nonempty` has the field law**: the guard admits its field only where the
field is a proof, a member of a proposition, which is the point, as is the field's reading. -/
theorem nonemptyModel_fieldLaw (pg : ProjGuardPolicy) :
    FieldLawAt (nonemptyModel (V := V)) pg nonemptyEnv false := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B h1 h2 hT hΔ _
    ls _ us _ args hfit i hi structLvl fieldLvl hlink hdom hguard
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := lookup_ctor h2 hΔ
  obtain ⟨-, -, -, rfl, rfl⟩ := lookup_struct h1
  obtain ⟨-, rfl⟩ := Spec.Expr.ArityForm.literal_eq (Δ := [.sort (.param 0)]) (l := .zero) hT rfl
  have hz : structLvl ≈ VLevel.zero :=
    VLevel.equiv_def.mpr fun ns => by rw [VLevel.equiv_def.mp hlink ns]; rfl
  have hfl := hguard.resolve_left fun h => not_equiv_zero_of_neverProp h hz
  rw [univ_eval_of_equiv_zero hfl] at hdom
  generalize ls.map (VLevel.eval us) = ns at hfit hdom ⊢
  match args, hfit, i, hi with
  | [α, a], ⟨hα, ha, _⟩, 0, _ =>
    have hα' : α ∈ˢ (univ (ns.getD 0 0) : V) := by
      simpa [SModel.evalS, Lean4Lean.VLevel.eval, mkTel] using hα
    have ha' : a ∈ˢ α := by simpa [SModel.evalS, mkTel] using ha
    have hα0 : α ∈ˢ (univZero : V) := by simpa [SModel.evalS, mkTel] using hdom
    show ConLeche.field 1 _ = _
    rw [intro_val hα' ha', ConLeche.Sem.field_pt]
    exact (eq_pt_of_mem_univZero hα0 ha').symm

/-- **The point of `Nonempty` is constructed** in the model without junk: a member of `Nonempty α`
makes `α` have a member, and `Nonempty.intro` there is the point. -/
theorem nonemptyModel_pointConstructed :
    PointConstructedAt (nonemptyModel (V := V)) nonemptyEnv false := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Δ B h1 h2 hΔ _ _
    ls _ us ps is hps his hx
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := lookup_struct h1
  obtain ⟨-, -, -, rfl, rfl⟩ := lookup_ctor h2 hΔ
  match ps, is, hps, his with
  | [α], [], _, _ =>
    rw [const_nonempty] at hx
    obtain ⟨-, hα, a, ha⟩ := mem_nonempty (show (pt : V) ∈ˢ app _ α from hx)
    refine ⟨[a], ?_, intro_val hα ha⟩
    show _ ∧ _ ∧ True
    exact ⟨by simpa [SModel.evalS, Lean4Lean.VLevel.eval, mkTel] using hα,
      by simpa [SModel.evalS, mkTel] using ha, trivial⟩

/-- **Positive control: the point of `Nonempty α` projects into `α` at `u := 0`**, by the typing
of projections under the guard at the use (`proj_mem_of_laws`): there the structure is `Prop`, its
field is a proof (admitted by its sort), and the point is `Nonempty.intro` at a member of `α`. -/
theorem nonempty_point_projects (pg : ProjGuardPolicy) {α a : V} (hα : α ∈ˢ (univ 0 : V))
    (ha : a ∈ˢ α) : (nonemptyModel (V := V)).proj `Nonempty 0 pt ∈ˢ α := by
  have hval : appList ((nonemptyModel (V := V)).const `Nonempty
      ([VLevel.zero].map (VLevel.eval []))) ([α] ++ []) = truthVal (∃ a, a ∈ˢ α) := by
    rw [const_nonempty]
    exact app_lamV hα
  have hS : appList ((nonemptyModel (V := V)).const `Nonempty
      ([VLevel.zero].map (VLevel.eval []))) ([α] ++ []) ∈ˢ
        (univ ((VLevel.zero.inst [VLevel.zero]).eval []) : V) := by
    rw [hval]; exact truthVal_mem_univ_all _ _
  have hx : (pt : V) ∈ˢ appList ((nonemptyModel (V := V)).const `Nonempty
      ([VLevel.zero].map (VLevel.eval []))) ([α] ++ []) := by
    rw [hval]; exact mem_truthVal.mpr ⟨⟨a, ha⟩, rfl⟩
  have hdom : (nonemptyModel (V := V)).evalS ([VLevel.zero].map (VLevel.eval []))
      ([α] ++ (List.range 0).map fun j => (nonemptyModel (V := V)).proj `Nonempty j pt).reverse
        (mkTel.getD (1 + 0) (.sort .zero)) ∈ˢ (univ (VLevel.zero.eval []) : V) := by
    simpa [SModel.evalS, mkTel, Lean4Lean.VLevel.eval] using hα
  have h := proj_mem_of_laws (nonemptyModel_projTypeLaw pg) (nonemptyModel_fieldLaw pg)
    nonemptyModel_pointConstructed (tn := `Nonempty) (ctorNm := `Nonempty.intro)
    (Γ := [.sort (.param 0)]) (Δ := mkTel) (l := .zero)
    (B := .app (.const `Nonempty [.param 0]) (.bvar 1))
    nonemptyEnv_lookup_Nonempty nonemptyEnv_lookup_intro (.literal rfl) rfl rfl (ls := [.zero]) rfl
    [] .written rfl rfl hS hx (i := 0) (by decide) hdom (.inr (VLevel.equiv_def.mpr fun _ => rfl))
    (fun _ k hk => absurd hk (Nat.not_lt_zero k))
  simpa [SModel.evalS, mkTel] using h

/-- **Negative control: the typing law needs the guard at the point**: at `u := 1`,
`Nonempty Prop` holds the point (`Prop` has members), and the point's projection, the point, is
not a proposition. The guard refuses this field at this use: the structure's sort there is
`Prop`, the field's is `1`. -/
theorem nonempty_point_not_in_field :
    (pt : V) ∈ˢ appList ((nonemptyModel (V := V)).const `Nonempty [1]) [univ 0] ∧
      ¬ ((nonemptyModel (V := V)).proj `Nonempty 0 pt ∈ˢ (univ 0 : V)) := by
  refine ⟨?_, ?_⟩
  · rw [const_nonempty]
    have h01 : (univ 0 : V) ∈ˢ (univ ([1].getD 0 0) : V) := univ_mem_univ 0
    show (pt : V) ∈ˢ app _ (univ 0)
    rw [app_lamV h01]
    exact mem_truthVal.mpr ⟨⟨empty, empty_mem_univ 0⟩, rfl⟩
  · show ¬ (ConLeche.field 1 (pt : V) ∈ˢ (univ 0 : V))
    rw [ConLeche.Sem.field_pt, univ_zero]
    exact pt_not_mem_univZero

/-- An abstraction whose values are all the point is the point. -/
theorem lamV_pt (A : V) : lamV A (fun _ => (pt : V)) = pt := by
  unfold lamV
  rw [ptN_eq_zero.mpr fun _ _ => rfl, lamR_zero]

/-- **Positive control: the hand model of `Nonempty` has the η law**: a member of `Nonempty α` is
the point, and so is `Nonempty.intro` at `α` and any field. -/
theorem nonemptyModel_etaLaw : EtaLaw (nonemptyModel (V := V)) nonemptyEnv := by
  intro tn ctorNm indU nP nN ctorU nF allNms isRefl uInd uCtor T Δ B h1 h2 hΔ
    ls _ us ps x hps _ hx
  obtain ⟨rfl, rfl, rfl, -, -⟩ := lookup_struct h1
  obtain ⟨-, -, -, rfl, -⟩ := lookup_ctor h2 hΔ
  match ps, hps with
  | [α], _ =>
    rw [const_nonempty] at hx
    obtain ⟨rfl, hα, -⟩ := mem_nonempty (show x ∈ˢ app _ α from hx)
    rw [const_intro]
    show (pt : V) = app (app (lamV _ fun α => lamV α fun _ => pt) α) (ConLeche.field 1 pt)
    rw [app_lamV hα, lamV_pt, app_pt]

end NonemptyControl

/-! ## Negative control: a constructor that is not injective in its parameter and field -/

namespace CollisionControl

/-- Two different propositions. -/
theorem empty_ne_unitSet : (empty : V) ≠ unitSet := fun h =>
  not_mem_empty (pt : V) (h ▸ mem_unitSet_iff.mpr rfl)

theorem empty_mem_univ_zero : (empty : V) ∈ˢ (univ 0 : V) := by
  rw [univ_zero, mem_univZero]; exact empty_subset _

theorem unitSet_mem_univ_zero : (unitSet : V) ∈ˢ (univ 0 : V) := by
  rw [univ_zero, mem_univZero]; exact Subset.refl _

/-- `S : Prop → Type` with `S.mk : (p : Prop) → Prop → S p`. -/
def sTy : Spec.Expr := forallTel [.sort .zero] (.sort (.succ .zero))
def mkTel : List Spec.Expr := [.sort .zero, .sort .zero]
def mkTy : Spec.Expr := forallTel mkTel (.app (.const `S []) (.bvar 1))

def sEnv : Spec.Env :=
  (Spec.Env.empty.extend (.inductInfo `S 0 sTy 1 0 0 [`S] [`S.mk] false false false))
    |>.extend (.ctorInfo `S.mk 0 mkTy `S 0 1 1 false)

open Classical in
/-- **The collision model**: `S.mk p x` is `∅` when `p = x` and `{pt}` otherwise, so
`S.mk ∅ {pt} = S.mk {pt} ∅` with different fields. -/
noncomputable def collisionConst : Lean.Name → List Nat → V := fun c _ =>
  if c = `S.mk then lamV (univ 0) fun p => lamV (univ 0) fun x =>
    if p = x then empty else unitSet
  else empty

theorem sEnv_lookup_mk : sEnv.lookup `S.mk = some (.ctorInfo `S.mk 0 mkTy `S 0 1 1 false) :=
  Spec.Env.lookup_extend_self _ _
theorem sEnv_lookup_S :
    sEnv.lookup `S = some (.inductInfo `S 0 sTy 1 0 0 [`S] [`S.mk] false false false) :=
  (Spec.Env.lookup_extend_ne _ _ (by simp [ConstInfo.name])).trans (Spec.Env.lookup_extend_self _ _)

open Classical in
/-- **Negative control: under no projection reading does the collision model satisfy the field
law**, at a use where the guard admits the field (the structure's sort `1` is never zero). -/
theorem noncollision_fails (pg : ProjGuardPolicy) (pr : Lean.Name → Nat → V → V) :
    ¬ FieldLaw (⟨collisionConst, pr⟩ : SModel V) pg sEnv := fun h => by
  have hguard : projStructNeverProp pg (.succ .zero) := by
    cases pg
    · exact fun ls => by simp [Lean4Lean.VLevel.eval]
    · intro h
      have := Lean4Lean.VLevel.equiv_def.mp h []
      simp [Lean4Lean.VLevel.eval] at this
  have hval : ∀ p x : V, p ∈ˢ (univ 0 : V) → x ∈ˢ (univ 0 : V) →
      appList (collisionConst `S.mk []) [p, x] = if p = x then empty else unitSet :=
    fun p x hp hx => by
      simp only [appList, List.foldl, collisionConst, ↓reduceIte]
      rw [app_lamV hp, app_lamV hx]
  have law := fun (p x : V) (hp : p ∈ˢ (univ 0 : V)) (hx : x ∈ˢ (univ 0 : V)) =>
    h.1 (tn := `S) (ctorNm := `S.mk) (Γ := [.sort .zero]) (Δ := mkTel) (l := .succ .zero)
      sEnv_lookup_S sEnv_lookup_mk (.literal rfl) rfl rfl [] rfl [] .written [p, x]
      (And.intro hp (And.intro hx trivial)) 0
      (by decide) (.succ .zero) (.succ .zero) (Lean4Lean.VLevel.equiv_def.mpr fun _ => rfl)
      (univ_mem_univ 0) (.inl hguard)
  have h₁ := law empty unitSet empty_mem_univ_zero unitSet_mem_univ_zero
  have h₂ := law unitSet empty unitSet_mem_univ_zero empty_mem_univ_zero
  have hc : (⟨collisionConst, pr⟩ : SModel V).const `S.mk
      (List.map (VLevel.eval []) ([] : List VLevel)) = collisionConst `S.mk [] := rfl
  rw [hc, hval _ _ empty_mem_univ_zero unitSet_mem_univ_zero, ite_eq_right empty_ne_unitSet] at h₁
  rw [hc, hval _ _ unitSet_mem_univ_zero empty_mem_univ_zero,
    ite_eq_right (Ne.symm empty_ne_unitSet)] at h₂
  exact empty_ne_unitSet (by simpa using h₂.symm.trans h₁)

end CollisionControl

/-! ## Negative control: a reading that is not the point and not the field -/

namespace BadReadControl

open BoxControl CollisionControl

/-- `boxModel`'s constants with a reading that returns `{pt}` at every field. -/
noncomputable def badReadModel : SModel V where
  const := (boxModel (V := V)).const
  proj _ _ _ := unitSet

/-- **Negative control: the non-point field law is a law**: the constant reading `{pt}` is not the
point, and it is not the field `∅` of `Box.mk ∅` at `α := Prop`, `u := 1`. -/
theorem badRead_fails : ¬ NonPointFieldLawAt (badReadModel (V := V)) boxEnv false := fun h => by
  have hfit : FitsS (teleS (badReadModel (V := V)) ([VLevel.succ .zero].map (VLevel.eval []))
      BoxControl.mkTel []) [univ 0, empty] := by
    show _ ∧ _ ∧ True
    exact ⟨by simpa [SModel.evalS, VLevel.eval, BoxControl.mkTel] using
        (univ_mem_univ 0 : (univ 0 : V) ∈ˢ univ (0 + 1)),
      by simpa [SModel.evalS, BoxControl.mkTel] using (empty_mem_univ 0 : (empty : V) ∈ˢ univ 0),
      trivial⟩
  have hne : (unitSet : V) ≠ pt :=
    ne_pt_of_mem_univZero (univ_zero (V := V) ▸ unitSet_mem_univ_zero)
  have := h (tn := `Box) (ctorNm := `Box.mk) (Δ := BoxControl.mkTel)
    (B := .app (.const `Box [.param 0]) (.bvar 1))
    boxEnv_lookup_Box boxEnv_lookup_mk rfl rfl [.succ .zero] rfl [] [univ 0, empty] hfit 0
    (by decide) hne
  exact empty_ne_unitSet this.symm

end BadReadControl

/-! ## A type former declared at a definition -/

namespace NamedTypeControl

open BoxControl

/-- The definition the structure is declared at: `Named := Type`. -/
def named : Spec.Expr := .const `Named []

/-- The constructor's binders: `(val : Prop)`. -/
def mkTel : List Spec.Expr := [.sort .zero]

/-- The environment with `S : Named` and `S.mk : Prop → S`. -/
def sEnv : Spec.Env :=
  (Spec.Env.empty.extend (.inductInfo `S 0 named 0 0 0 [`S] [`S.mk] false false false))
    |>.extend (.ctorInfo `S.mk 0 (forallTel mkTel (.const `S [])) `S 0 0 1 false)

/-- **The hand model**: `Named` is the universe of types, `S.mk` builds the chain with one field,
and a projection reads the chain. -/
noncomputable def sModel : SModel V where
  const c _ :=
    if c = `Named then univ 1 else if c = `S.mk then lamV (univ 0) fun x => boxVal x else empty
  proj _ i x := ConLeche.field (i + 1) x

theorem lookup_mk : sEnv.lookup `S.mk =
    some (.ctorInfo `S.mk 0 (forallTel mkTel (.const `S [])) `S 0 0 1 false) :=
  Spec.Env.lookup_extend_self _ _

theorem lookup_S :
    sEnv.lookup `S = some (.inductInfo `S 0 named 0 0 0 [`S] [`S.mk] false false false) :=
  (Spec.Env.lookup_extend_ne _ _ (by simp [ConstInfo.name])).trans
    (Spec.Env.lookup_extend_self _ _)

/-- The declared type is not written as a sort, and stands for `Type`. -/
theorem named_form : named.ArityForm 0 0 [] (.succ .zero) :=
  ⟨rfl, .inr ⟨rfl, trivial, trivial⟩⟩

theorem named_stands (ns : List Nat) :
    StandsFor (sModel (V := V)) ns named [] (.succ .zero) := by
  simp [StandsFor, named, sModel, SModel.evalS, VLevel.eval, forallTel]

/-- **Negative control**: it does not stand for `Prop`. -/
theorem named_not_prop (ns : List Nat) : ¬ StandsFor (sModel (V := V)) ns named [] .zero :=
  fun h => by
    have same : (univ 1 : V) = univ 0 := by
      simpa [StandsFor, named, sModel, SModel.evalS, VLevel.eval, forallTel] using h
    have lower : (univ 0 : V) ∈ˢ univ 1 := univ_mem_univ 0
    rw [same] at lower
    exact not_mem_self _ lower

/-- **Positive control: the hand model of `S` has the field law.** -/
theorem sModel_fieldLaw (pg : ProjGuardPolicy) : FieldLaw (sModel (V := V)) pg sEnv := by
  suffices h : ∀ b, FieldLawAt (sModel (V := V)) pg sEnv b from ⟨h false, h true⟩
  intro b tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B _ hc _ hΔ _
    ls _ us _ args hfit i hi _ _ _ _ _
  generalize ls.map (VLevel.eval us) = ns at hfit ⊢
  have found : sEnv.lookup ctorNm = if ctorNm = `S.mk then
      some (.ctorInfo `S.mk 0 (forallTel mkTel (.const `S [])) `S 0 0 1 false)
    else if ctorNm = `S then
      some (.inductInfo `S 0 named 0 0 0 [`S] [`S.mk] false false false) else none := rfl
  rw [found] at hc
  by_cases h1 : ctorNm = `S.mk
  · rw [ite_eq_left h1] at hc
    simp only [Option.some.injEq, ConstInfo.ctorInfo.injEq] at hc
    obtain ⟨-, -, hty, rfl, -, rfl, rfl, -⟩ := hc
    subst h1
    obtain ⟨rfl, -⟩ := forallTel_inj_of_length (Δ := mkTel) (Δ' := Δ) (by rw [hΔ]; rfl) hty
    match args, hfit, i, hi with
    | [a], ⟨ha, _⟩, 0, _ =>
      have ha' : a ∈ˢ (univ 0 : V) := by
        simpa [SModel.evalS, Lean4Lean.VLevel.eval, mkTel] using ha
      have hval : appList ((sModel (V := V)).const `S.mk ns) [a] = boxVal a := by
        show app ((sModel (V := V)).const `S.mk ns) a = _
        simp only [sModel, reduceCtorEq, ↓reduceIte, Lean.Name.str.injEq, String.reduceEq, and_false]
        exact app_lamV ha'
      show ConLeche.field 1 _ = _
      rw [hval]
      simp [boxVal, ConLeche.field, sfst_spair, ssnd_spair]
  · rw [ite_eq_right h1] at hc
    by_cases h2 : ctorNm = `S
    · rw [ite_eq_left h2] at hc; cases hc
    · rw [ite_eq_right h2] at hc; cases hc

/-- The field of `S.mk p`, for a proposition `p`, is `p`: the sort of the telescope that `Named`
stands for is never `Prop`, so the guard admits it. -/
theorem named_field (pg : ProjGuardPolicy) {p : V} (hp : p ∈ˢ (univ 0 : V)) :
    (sModel (V := V)).proj `S 0 (appList ((sModel (V := V)).const `S.mk []) [p]) = p := by
  have hguard : projStructNeverProp pg (.succ .zero) := by
    cases pg
    · exact fun ls => by simp [VLevel.eval]
    · intro h
      have := VLevel.equiv_def.mp h []
      simp [VLevel.eval] at this
  have fits : FitsS (teleS (sModel (V := V)) [] mkTel []) [p] := by
    simpa [mkTel, teleS, FitsS, SModel.evalS, VLevel.eval] using hp
  exact (sModel_fieldLaw pg).1 (tn := `S) (ctorNm := `S.mk) (Γ := []) (Δ := mkTel)
    (l := .succ .zero) (B := .const `S []) lookup_S lookup_mk named_form rfl rfl [] rfl []
    (named_stands _) [p] fits 0 (by decide) (.succ .zero) (.succ .zero)
    (VLevel.equiv_def.mpr fun _ => rfl) (univ_mem_univ 0) (.inl hguard)

end NamedTypeControl

end Mettapedia.Languages.Lean.ConLecheModel
