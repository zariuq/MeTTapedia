module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.TranslatedBlocks
public import Mettapedia.Languages.Lean.ConLecheModel.FieldLaw
public import Mettapedia.Languages.Lean.ConLecheModel.ProjSoundness
public import ConLeche.Model.Inductives.StructBody
public import ConLeche.Model.Rules.Kit
public import ConLeche.Model.Inductives.GenExtraRows
public import ConLeche.Model.IsModelBridge
public import ConLeche.Verify.IsModelRecords
public import ConLeche.Verify.Level

/-!
# The constructor-field and projection typing laws for con-leche's model

**This file and `Upstream.TranslatedBlocks` are the places that read con-leche's internals.**
con-leche's exported `IsModel` states neither the constructor-field law (`FieldLaw`) nor the
projection typing law (`ProjTypeLaw`); its environment model does, through the projection tables of
its structure-like families (`TowerOk`). This file derives both laws from that model, for con-leche
as pinned at commit `442df7eda`. Should con-leche export the laws beside `IsModel`, these two files
are the ones to replace: what follows them uses `laws_of_accepted` and the two theorems that close
this file.

* **A table's typing law at a member** (`typing_of_table`): at a stored projection table, a member
  of the family at parameters the family applies to has its read `field (i + 1)` in the
  projection body, which is the field's domain at the parameters and the earlier reads
  (`eval_structProjBody`), where con-leche's guard holds at the use (`Guarded`) or the member is
  not the point.
* **A table's fields** (`field_of_table`): at a stored projection table, the field read
  `field (i + 1)` of a constructor application fitting the constructor's type is the `i`-th
  field, under the same guard. By induction on the field: the typing law puts the read in the
  field's domain at the earlier reads, which are the earlier fields; where the read is not the
  point, the table's ι law makes it the field; where it is, the domain holds the point, so it is
  a proposition and the field is the point too.
* **The specification's fits, read by con-leche** (`evalTele_exprAt_forallTel`,
  `piDom_exprAt_forallTel`, `evalS_ctorResult`, `ctor_facts`).
* **A family at a member** (`family_at_member`), whatever its declared type is written as. The
  member gives the application clauses of its parameters and their fit of the block's telescope
  (`former_spineOk`, `params_fit_of_mem`): at each step the former is the point or a graph over the
  domain, and off the domain its application is empty, which has no member. Along this fit the
  declared type stands for the block's telescope and for no other length or universe
  (`StandsFor.unique`), so the family has its table.
* **The guard at the use** (`guarded_at_use`). Where the structure's sort at the use is never
  `Prop`, con-leche's guard of the typing law holds, which then covers every member of the family,
  the point included. There are three cases. The level of the telescope that the declared type
  stands for has not the value `0` at the use; under the policy that asks for a level never zero
  this is the only one. Or the value is `0`, and the declared type is written as products over a
  sort that is not always zero (`not_equiv_zero_of_use`), and so is the one con-leche stores
  (`isAlwaysZero_levelAt`). Or the value is `0` and the block is not declared in `Prop`, and the
  domains of its fields are propositions at the use (`ctor_fields_prop`). One case remains under
  the semantic policy: a structure with a field, declared in `Prop`, whose type is not written as
  products over a sort. This model does not refute that such a type stands for products over
  another sort as well, since over an empty domain all function spaces have one value. The laws
  have a premise that excludes these structures (`PropStructuresWritten`).
* **What the laws cover.** The field law covers a field exactly when the
  projection guard admits it at a use (`FieldLawAt`); where the field's sort at the use is `Prop`,
  its domain at the fit is a proposition: a constructed value that is not the point has its field
  read off the table, and the point's field is the point, as is the field. The typing law covers
  a member off the point at every use (`ProjTypeLawAt`); the point of a structure in `Prop` is
  the business of `PointConstructedAt` and `proj_pt_mem_of_fit`, which need no table.
* **A field read at a fit** (`read_at_fit`): where the guard holds at the use or
  the constructed value is not the point, the read is the field. The field law
  (`fieldLawAt_of_model`) and the non-point field law (`nonPointFieldLawAt_of_model`) follow.
* **The η law** (`etaLaw_of_model`): the table's η law, at the parameters' fit a member gives.
* **The laws** (`fieldLawAt_of_model`, `projTypeLawAt_of_model`, `laws_of_accepted`): for a
  stream the specification admits and con-leche's verified check accepts as translated,
  con-leche's model, read by the specification, is a model of the admitted environment and has the
  field, typing and non-point field laws at every family without indices, and the η law.
  With the transfer, a model of the admitted environment with them and with its points
  constructed (`specModel_lawsAt_of_upstream`; `pointConstructedAt_of_admitted` holds in every
  model of the admitted environment), and the whole laws where no indexed single-constructor
  family has a field (`specModel_laws_of_upstream`; the indexed remainder stays a premise). Under
  the semantic policy the premise about the structures in `Prop` is added.
* **The specification with its extensions** (`specModel_of_upstream_ext`,
  `specConsistent_of_upstream_ext`): under the same premises, every judgment over the admitted
  environment, `let`, literals, projections and structure eta included, holds in that model
  (`SModel.holds_ext`), and with ω strongly inaccessible cardinals no closed term has the type
  `∀ p : Prop, p`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream.FieldLawConLeche

open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open Lean4Lean (VLevel)

universe u

variable {V : Type u} [ConLeche.SetTheory V]

/-- A graded type holding the point is a proposition: its members are the point. -/
theorem eq_pt_of_pt_mem {M : ConLeche.Name → List Nat → V} {φ : ConLeche.LevelParam → Nat}
    {σ : Nat → V} {ρ : ConLeche.BVarIdx → V} {e : ConLeche.Expr}
    (hty : WellDenotedTy M φ σ ρ e) (hpt : (pt : V) ∈ˢ eval M φ σ ρ e) {y : V}
    (hy : y ∈ˢ eval M φ σ ρ e) : y = pt := by
  rcases hty.2 with h0 | hs
  · exact eq_pt_of_mem_univZero h0 hy
  · exact absurd hpt hs.2

theorem take_append_take {α : Type _} (ts fs : List α) (i : Nat) :
    (ts ++ fs).take (ts.length + i) = ts ++ fs.take i := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

/-- **The guard of a projection table at a use**: con-leche's guard of the typing law
(`TowerGuardAt`) at every field of the table, for the constructor the environment stores. -/
def Guarded (env : ConLeche.Env) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (tbl : ProjTable) (us : List Level) : Prop :=
  ∀ (cvC : ConstantVal) (iT : ConLeche.Name),
    env.find? tbl.ctor = some (.ctorInfo cvC tbl.numParams tbl.numFields iT) →
      ∀ i < tbl.numFields, TowerGuardAt env M φ (tbl.entry i) us cvC

/-- **A table's typing law at a member**: at a stored projection table, a member of the family at
parameters the family applies to (`FamFit`), where the guard holds at the use or
the member is not the point, has its read `field (i + 1)` in the projection body, which is the
field's domain at the parameters and the earlier reads (`eval_structProjBody`). -/
theorem typing_of_table {env : ConLeche.Env} (m : EnvModel V env) (φ : ConLeche.Name → Nat)
    {T : ConLeche.Name} {tbl : ProjTable} (htbl : env.findTable? T = some tbl)
    {cty : ConLeche.Expr}
    (hb : structProjBodies T tbl.numParams tbl.numFields cty = some tbl.bodies)
    (hcl : cty.looseBVarsBounded 0 = true)
    {us : List Level} (hus : us.length = tbl.levelParams.length)
    {ts : List V} {x : V} (hts : ts.length = tbl.numParams)
    (hfam : FamFit (m.M T (lv φ us)) ts) (hx : x ∈ˢ appList (m.M T (lv φ us)) ts)
    (hguard : Guarded env m.M φ tbl us ∨ x ≠ pt)
    {i : Nat} (hi : i < tbl.numFields) :
    field (i + 1) x ∈ˢ eval m.M (Level.substFn φ tbl.levelParams us) σ₀
      (pushList (ts ++ preFields i x) ρ₀) (piDom (tbl.numParams + i) cty) := by
  obtain ⟨-, -, -, -, cvC, iT, hfC, -, hlaw⟩ :=
    (m.laws.tower_ok φ).entry T i (tbl.entry i) (Env.findProj?_of_table htbl hi)
  obtain ⟨hA, -⟩ := hlaw us hus
  have hguardA : TowerGuardAt env m.M φ (tbl.entry i) us cvC ∨ x ≠ pt :=
    hguard.imp (fun h => h cvC iT hfC i hi) id
  obtain ⟨-, -, hmem⟩ := hA ts x hts hfam.1 hfam.2 hx hguardA
  have hbody : ((tbl.entry i).body.instantiateLevelParams (tbl.entry i).levelParams us) =
      (tbl.bodies.toList.getD i default).instantiateLevelParams tbl.levelParams us := by
    simp [ProjTable.entry, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [hbody, eval_instLevels] at hmem
  obtain ⟨hev, -⟩ := eval_structProjBody (M := m.M) (φ := Level.substFn φ tbl.levelParams us)
    (σ := σ₀) hb hcl hi hts x
  rwa [hev] at hmem

/-- **A table's fields** (see the module docstring). -/
theorem field_of_table {env : ConLeche.Env} (m : EnvModel V env) (φ : ConLeche.Name → Nat)
    {T : ConLeche.Name} {tbl : ProjTable} (htbl : env.findTable? T = some tbl)
    {cty : ConLeche.Expr}
    (hb : structProjBodies T tbl.numParams tbl.numFields cty = some tbl.bodies)
    (hcl : cty.looseBVarsBounded 0 = true)
    (hctor : ∀ cvC iT, env.find? tbl.ctor =
        some (.ctorInfo cvC tbl.numParams tbl.numFields iT) →
      cvC.type = cty ∧ cvC.levelParams = tbl.levelParams)
    {us : List Level} (hus : us.length = tbl.levelParams.length)
    (hwd : WellDenoted m.M (Level.substFn φ tbl.levelParams us) σ₀ ρ₀ cty)
    {ts fs : List V} (hts : ts.length = tbl.numParams) (hfs : fs.length = tbl.numFields)
    (hfit : FitsS (evalTele m.M (Level.substFn φ tbl.levelParams us) σ₀
      (tbl.numParams + tbl.numFields) ρ₀ cty) (ts ++ fs))
    (hfam : FamFit (m.M T (lv φ us)) ts)
    (hxT : appList (m.M tbl.ctor (lv φ us)) (ts ++ fs) ∈ˢ appList (m.M T (lv φ us)) ts)
    (hspC : SpineOk (m.M tbl.ctor (lv φ us)) (ts ++ fs))
    (hguard : Guarded env m.M φ tbl us ∨
      appList (m.M tbl.ctor (lv φ us)) (ts ++ fs) ≠ pt) :
    ∀ i, i < tbl.numFields →
      field (i + 1) (appList (m.M tbl.ctor (lv φ us)) (ts ++ fs)) = fs.getD i empty := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  -- the read lies in the projection body, the field's domain at the earlier reads
  have hmem := typing_of_table m φ htbl hb hcl hus hts hfam hxT hguard hi
  -- the earlier reads are the earlier fields
  have hpre : preFields i (appList (m.M tbl.ctor (lv φ us)) (ts ++ fs)) = fs.take i := by
    apply List.ext_getElem (by simp only [preFields_length, List.length_take, hfs]; omega)
    intro j h1 h2
    simp only [preFields_length] at h1
    simp only [preFields, List.getElem_map, List.getElem_range, List.getElem_take]
    rw [ih j h1 (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hpre] at hmem
  -- the field lies in the same domain
  obtain ⟨⟨hdWD, hdTy⟩, hfmem⟩ :=
    evalTele_fit_dom (tbl.numParams + tbl.numFields) hwd hfit (tbl.numParams + i) (by omega)
  rw [show tbl.numParams + i = ts.length + i by rw [hts], take_append_take] at hdWD hdTy hfmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD] at hfmem
  rw [show tbl.numParams + i = ts.length + i by rw [hts]] at hmem
  by_cases hpt : field (i + 1) (appList (m.M tbl.ctor (lv φ us)) (ts ++ fs)) = pt
  · -- the domain holds the point: a proposition, whose member the field is the point
    rw [hpt] at hmem ⊢
    exact (eq_pt_of_pt_mem ⟨hdWD, hdTy⟩ hmem hfmem).symm
  · -- the ι law
    obtain ⟨-, -, -, -, cvC, iT, hfC, hlpC, hlaw⟩ :=
      (m.laws.tower_ok φ).entry T i (tbl.entry i) (Env.findProj?_of_table htbl hi)
    obtain ⟨-, hB⟩ := hlaw us hus
    obtain ⟨hcty, -⟩ := hctor cvC iT hfC
    have hfitB : FitsS (Model.teleS m.M φ (ts ++ fs).length
        (cvC.type.instantiateLevelParams cvC.levelParams us)) (ts ++ fs) := by
      show FitsS (evalTele m.M φ σ₀ (ts ++ fs).length ρ₀
        (cvC.type.instantiateLevelParams cvC.levelParams us)) (ts ++ fs)
      rw [evalTele_instLevels, hcty, hlpC, show (ts ++ fs).length =
        tbl.numParams + tbl.numFields by simp [hts, hfs]]
      exact hfit
    have h := hB (ts ++ fs) (by simp [hts, hfs]; rfl) hspC hfitB hpt
    simp only [ProjTable.entry] at h
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show tbl.numParams + i - ts.length = i by omega, ← List.getD_eq_getElem?_getD]

/-! ## The specification's fits read by con-leche

A con-leche model reads a translated telescope as the specification reads the telescope
(`evalTele_exprAt_forallTel`), and the result of a structure-like constructor's type at a fit as
the family at the parameters (`evalS_ctorResult`). -/

theorem rho0_env : (ρ₀ : BVarIdx → V) = env [] := by
  funext i
  simp [ρ₀, env]

theorem pushList_env : ∀ (as ρ : List V), pushList as (env ρ) = env (as.reverse ++ ρ)
  | [], ρ => rfl
  | a :: as, ρ => by
    show pushList as (push a (env ρ)) = _
    rw [push_env, pushList_env as (a :: ρ)]
    simp

/-- **A translated telescope, read by con-leche, is the specification's.** -/
theorem evalTele_exprAt_forallTel (model : ConLeche.Name → List Nat → V) {k U : Nat}
    {ns : List Nat} (hn : ns.length = U) (σ : Nat → V) (B : Spec.Expr) :
    ∀ (Δ : List Spec.Expr) (ρ : List V),
      evalTele model (assignAt k U ns) σ Δ.length (env ρ) (exprAt k (Spec.Expr.forallTel Δ B)) =
        teleS (toSModel model) ns Δ ρ
  | [], _ => rfl
  | A :: Δ, ρ => by
    show TeleS.cons (eval model (assignAt k U ns) σ (env ρ) (exprAt k A))
        (fun a => evalTele model (assignAt k U ns) σ Δ.length (push a (env ρ))
          (exprAt k (Spec.Expr.forallTel Δ B))) =
      TeleS.cons ((toSModel model).evalS ns ρ A) (fun x => teleS (toSModel model) ns Δ (x :: ρ))
    congr 1
    · exact eval_exprAt_evalS model hn σ A ρ
    · funext a
      rw [push_env]
      exact evalTele_exprAt_forallTel model hn σ B Δ (a :: ρ)

/-- A fit of the first `n` binders of a translated telescope, read by con-leche, is a fit of the
specification's first `n` binders. -/
theorem fitsS_take_of_evalTele (model : ConLeche.Name → List Nat → V) {k U : Nat} {ns : List Nat}
    (hn : ns.length = U) (σ : Nat → V) (B : Spec.Expr) {Δ : List Spec.Expr} {ρ : List V} {n : Nat}
    (hle : n ≤ Δ.length) {zs : List V}
    (h : FitsS (evalTele model (assignAt k U ns) σ n (env ρ)
      (exprAt k (Spec.Expr.forallTel Δ B))) zs) :
    FitsS (teleS (toSModel model) ns (Δ.take n) ρ) zs := by
  obtain ⟨Δ₁, Δ₂, rfl, rfl⟩ : ∃ Δ₁ Δ₂ : List Spec.Expr, Δ = Δ₁ ++ Δ₂ ∧ Δ₁.length = n :=
    ⟨Δ.take n, Δ.drop n, (List.take_append_drop _ _).symm, by simpa using hle⟩
  rw [Spec.Expr.forallTel_append, evalTele_exprAt_forallTel model hn σ] at h
  rw [List.take_left]
  exact h

theorem piBody_exprAt_forallTel (k : Nat) (B : Spec.Expr) :
    ∀ Δ : List Spec.Expr, piBody Δ.length (exprAt k (Spec.Expr.forallTel Δ B)) = exprAt k B
  | [] => rfl
  | _ :: Δ => piBody_exprAt_forallTel k B Δ

theorem piResult_exprAt_forallTel_sort (k : Nat) (l : VLevel) :
    ∀ Γ : List Spec.Expr, (exprAt k (Spec.Expr.forallTel Γ (.sort l))).piResult =
      .sort (levelAt k l)
  | [] => rfl
  | _ :: Γ => piResult_exprAt_forallTel_sort k l Γ

/-- A translated telescope's `p`-th domain, as con-leche reads it, is the specification's. -/
theorem piDom_exprAt_forallTel (k : Nat) (B : Spec.Expr) :
    ∀ (Δ : List Spec.Expr) (p : Nat), p < Δ.length →
      piDom p (exprAt k (Spec.Expr.forallTel Δ B)) = exprAt k (Δ.getD p (.sort .zero))
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: Δ, p + 1, h => piDom_exprAt_forallTel k B Δ p (by simpa using h)

/-- **A structure-like constructor's result at a fit is the family at the parameters.** -/
theorem evalS_ctorResult (M : SModel V) {ns : List Nat} {U : Nat} (hn : ns.length = U)
    (tn : Lean.Name) (ts fs : List V) :
    M.evalS ns (ts ++ fs).reverse (Spec.Expr.appN (.const tn (VLevel.params U))
      (Spec.Expr.bvarsFrom fs.length ts.length ++ [])) = appList (M.const tn ns) ts := by
  rw [evalS_appN, List.append_nil]
  have := bvarsFrom_evalS M ns fs.reverse ts []
  rw [List.length_reverse, List.append_nil] at this
  rw [List.reverse_append, this]
  simp only [SModel.evalS, params_eval hn]

/-! ## The level parameters at a use -/

theorem substFn_params (φ : ConLeche.Name → Nat) (ks : List ConLeche.Name) :
    Level.substFn φ ks (ks.map Level.param) = φ :=
  funext fun _ => ConLeche.Level.substFn_map_param

theorem piBody_instantiateLevelParams (ks : List ConLeche.Name) (us : List Level) :
    ∀ (n : Nat) (e : Expr),
      piBody n (e.instantiateLevelParams ks us) = (piBody n e).instantiateLevelParams ks us
  | 0, _ => rfl
  | n + 1, .forallE _ B => piBody_instantiateLevelParams ks us n B
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .app _ _
  | _ + 1, .lam _ _ | _ + 1, .letE _ _ _ | _ + 1, .lit _ | _ + 1, .proj _ _ _ => rfl

/-- A telescope's domains commute with the instantiation of level parameters. -/
theorem piDom_instantiateLevelParams (ks : List ConLeche.Name) (us : List Level) (n : Nat)
    (e : Expr) :
    piDom n (e.instantiateLevelParams ks us) = (piDom n e).instantiateLevelParams ks us := by
  unfold piDom
  rw [piBody_instantiateLevelParams]
  cases piBody n e <;> rfl

theorem lv_assignAt {k U : Nat} {ns : List Nat} (hn : ns.length = U) :
    lv (assignAt k U ns) ((paramNamesAt k U).map Level.param) = ns := by
  subst hn
  apply List.ext_getElem (by simp [lv, paramNamesAt_length])
  intro i h1 h2
  simp only [lv, List.map_map, List.getElem_map, paramNamesAt, List.getElem_range]
  show assignAt k ns.length ns (paramName (i + k)) = ns[i]
  rw [assignAt_paramName rfl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

/-- A level that is not always zero is not always zero for con-leche either. -/
theorem isAlwaysZero_levelAt {l : VLevel} (k : Nat) (hne : ¬ l ≈ VLevel.zero) :
    (levelAt k l).isAlwaysZero = false := by
  cases hz : (levelAt k l).isAlwaysZero
  · rfl
  · exfalso
    apply hne
    funext ls
    have hs := ConLeche.PropWhen.zeronessOf_sound (assignAt k ls.length ls) (levelAt k l)
    unfold ConLeche.Level.isAlwaysZero at hz
    split at hz
    · next hzo =>
      rw [hzo, levelAt_eval rfl] at hs
      simp only [ConLeche.PropWhen.holds, List.all_nil] at hs
      exact (beq_iff_eq.mp hs.symm)
    · cases hz

/-- **A constructor applied along a fit of its type**, in a con-leche environment model: where
the type's result is the family `T` applied to arguments reading the parameters, the application
is a member of the family at the parameters, its application clauses hold, and the family at the
parameters is a graded type with its clauses. -/
theorem ctor_facts {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {cty : Expr}
    {n : Nat} {C T : ConLeche.Name} {ns : List Nat} {ts fs : List V} {lvls : List Level}
    {args : List Expr} (hs : (cty.stripPis n).isSome = true)
    (hwd : WellDenotedTy M φ σ₀ ρ₀ cty) (hmem : M C ns ∈ˢ eval M φ σ₀ ρ₀ cty)
    (hfit : FitsS (evalTele M φ σ₀ n ρ₀ cty) (ts ++ fs))
    (hbody : piBody n cty = Expr.mkAppN (.const T lvls) args)
    (hlv : lvls.map (Level.eval φ) = ns)
    (hargs : args.map (eval M φ σ₀ (pushList (ts ++ fs) ρ₀)) = ts) :
    appList (M C ns) (ts ++ fs) ∈ˢ appList (M T ns) ts ∧ SpineOk (M C ns) (ts ++ fs) ∧
      FamFit (M T ns) ts := by
  rw [eval_piTele n ρ₀ hs] at hmem
  have happ := appList_mem _ hmem hfit
  have hsp := spineOk_of_mem _ hmem (teleTy_of_WD n hs hwd.1) hfit
  have hbt := WDTy_piBody_of_fit n ρ₀ cty (ts ++ fs) hwd hfit
  rw [hbody] at happ hbt
  have hev : eval M φ σ₀ (pushList (ts ++ fs) ρ₀) (Expr.mkAppN (.const T lvls) args) =
      appList (M T ns) ts := by
    rw [eval_mkAppN_appList, eval_const, hlv, hargs]
  rw [hev] at happ
  refine ⟨happ, hsp, ?_, ?_⟩
  · obtain ⟨-, -, hsp'⟩ := (WD_mkAppN_iff args (.const T lvls)).mp hbt.1
    rw [eval_const, hlv, hargs] at hsp'
    exact hsp'
  · rw [← hev]
    exact hbt.2.ne_pt

/-! ## A structure-like family at a member -/

/-- **A structure-like family at a member**, in con-leche's model of an accepted check, whatever the
family's declared type is written as. The member gives the application clauses of its parameters and
their fit of the block's telescope; the declared type stands for this telescope, over the block's
level; so where the type is written as products over a sort it has the parameters' binders alone,
and the environment has the family's table and its record, with the parameter count. -/
theorem family_at_member {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) (hM : (toSModel m.M).Models (admitted ds).1 (admitted ds).2 .safe)
    {D : Spec.InductDecl} (hd : Spec.Check.Decl.inductDecl false D ∈ ds)
    (hnd : ((D.types.take D.norig).map fun t => name t.name).Nodup)
    (hord : D.norig = D.types.length)
    {j : Nat} (hj : j < D.norig) {t : Spec.InductiveType} (ht : D.types[j]? = some t)
    {c : Spec.Constructor} (hc : t.ctors = [c]) (hti : t.indices = [])
    (hps' : c.params.length = D.nparams)
    {ns : List Nat} (hns : ns.length = D.uvars) {ps : List V} {x : V}
    (hps : ps.length = D.nparams) (hne : appList (m.M (name t.name) ns) ps ≠ pt)
    (hx : x ∈ˢ appList (m.M (name t.name) ns) ps) :
    SpineOk (m.M (name t.name) ns) ps ∧
    FitsS (teleS (toSModel m.M) ns D.params []) ps ∧
    (∃ bodies, E.findTable? (name t.name) = some ⟨name t.name,
        paramNamesAt (blockShift D) D.uvars, D.nparams, name c.name, c.fields.length, bodies⟩ ∧
      structProjBodies (name t.name) D.nparams c.fields.length
        (exprAt (blockShift D) (D.ctorType j c)) = some bodies) ∧
    ∃ caps, E.find? (name t.name) =
        some (.indInfo (constValAt (blockShift D) t.name D.uvars t.type) caps) ∧
      caps.nparams + caps.nIdx = D.nparams := by
  obtain ⟨E₀, ET, eqs₀, inEnv, hwf, hM₀, hE₀, -, -, -, hfound⟩ :=
    admitted_block_model hcheck hM hd
  have hx' : x ∈ˢ appList ((toSModel m.M).const t.name ns) (ps ++ []) := by
    rw [List.append_nil]; exact hx
  have hsp := former_spineOk hwf hM₀ hE₀ hM hfound hj ht hns (is := []) hps (by simp [hti]) hx'
  have hfit := (params_fit_of_mem hwf hM₀ hE₀ hM hfound hj ht hns (is := []) hps (by simp [hti])
    (by rw [List.append_nil]; exact hne) hx').1
  have hst := former_standsFor hwf hM₀ hE₀ hj ht ns
  rw [hti, List.append_nil] at hst
  rw [List.append_nil] at hsp
  refine ⟨hsp, hfit, accepted_table h hd hnd hj ht hc hti hord (fun Γ l hty => ?_) hps'⟩
  have hw : StandsFor (toSModel m.M) ns t.type Γ l := by rw [hty]; exact .written
  exact (hw.unique hst hfit).1

/-! ## The guard at a use -/

/-- **The structures of a list of declarations that are declared in `Prop` and have a field show
their sort**: the type of the type former is written as products over a sort. The laws have this
premise only under the semantic policy (`semEqZero`), which admits a projection where the declared
level is not always zero. There the level can be zero at the use, and for a type that is not
written so (a type former declared at a definition) this model does not refute that it stands for
products over another sort as well, since over an empty domain all function spaces have one value.
Under the policy that asks for a level never zero (`strictNeverZero`, the rule of Lean 4.38) the
premise is not needed. -/
def PropStructuresWritten (ds : List Spec.Check.Decl) : Prop :=
  ∀ D, Spec.Check.Decl.inductDecl false D ∈ ds → ∀ t ∈ D.types.take D.norig, t.indices = [] →
    ∀ c, t.ctors = [c] → c.fields ≠ [] → t.level ≈ VLevel.zero →
      (t.type.arity? D.nparams).isSome = true

/-- **A structure's sort at a use is not `Prop`**, for the declared type `T` of a type former with
`n` parameters: the level of the telescope that `T` stands for has not the value `0` there; or it
is a level that has not always the value `0`, in a list of declarations whose structures in `Prop`
show their sort. -/
def NeverPropAt (M : SModel V) (ds : List Spec.Check.Decl) (T : Spec.Expr) (U n : Nat)
    (ns : List Nat) : Prop :=
  ∃ (Γ : List Spec.Expr) (l : VLevel), T.ArityForm U n Γ l ∧ StandsFor M ns T Γ l ∧
    (l.eval ns ≠ 0 ∨ ¬ l ≈ VLevel.zero ∧ PropStructuresWritten ds)

/-- **What the guard's condition on the structure's sort says at a use**: the declared level has not
the value `0` there, or the policy is the semantic one and the level has not always the value
`0`. -/
theorem neverProp_at_use {pg : Spec.ProjGuardPolicy} {l structLvl : VLevel} {ls : List VLevel}
    (h : Spec.projStructNeverProp pg structLvl) (hs : structLvl ≈ l.inst ls) (us : List Nat) :
    l.eval (ls.map (VLevel.eval us)) ≠ 0 ∨ pg = .semEqZero ∧ ¬ l ≈ VLevel.zero := by
  cases pg with
  | strictNeverZero =>
    left
    have h0 : structLvl.eval us ≠ 0 := h us
    rwa [VLevel.equiv_def.mp hs us, VLevel.eval_inst] at h0
  | semEqZero => exact .inr ⟨rfl, not_equiv_zero_of_use h hs⟩

theorem towerEndsPt_of_towerEnds : ∀ {n : Nat} {X : V} {w : Nat},
    TowerEnds n X w → TowerEndsPt n X w
  | 0, _, _, h => .inr h
  | _ + 1, _, _, ⟨A, B, h, hB⟩ => .inr ⟨A, B, h, fun a ha => towerEndsPt_of_towerEnds (hB a ha)⟩

/-- **con-leche's guard holds at a use where the structure's sort is not `Prop`**, at parameters
that fit the block's telescope. Either the level of the telescope the declared type stands for has
not the value `0` at the use. Or it has, and the declared type is written as products over a sort
that is not always zero. Or the block is not declared in `Prop`, its level has the value `0` too
(`StandsFor.unique`), and the domains of its fields are propositions (`ctor_fields_prop`). -/
theorem guarded_at_use {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true) {E : Env}
    (m : EnvModel V E) (hM : (toSModel m.M).Models (admitted ds).1 (admitted ds).2 .safe)
    {D : Spec.InductDecl} (hd : Spec.Check.Decl.inductDecl false D ∈ ds)
    {j : Nat} (hj : j < D.norig) {t : Spec.InductiveType} (ht : D.types[j]? = some t)
    {c : Spec.Constructor} (hc : t.ctors = [c]) (hti : t.indices = [])
    (hps' : c.params.length = D.nparams) {k nF' : Nat} {T' : ConLeche.Name} {caps : IndCaps}
    (hfC : E.find? (name c.name) = some (.ctorInfo
      (constValAt k c.name D.uvars (D.ctorType j c)) D.nparams nF' T'))
    (hfT : E.find? (name t.name) = some (.indInfo (constValAt k t.name D.uvars t.type) caps))
    (hcaps : caps.nparams + caps.nIdx = D.nparams)
    {ns : List Nat} (hns : ns.length = D.uvars) {ps : List V}
    (hfit : FitsS (teleS (toSModel m.M) ns D.params []) ps)
    (hl : NeverPropAt (toSModel m.M) ds t.type D.uvars D.nparams ns) (bodies : Array Expr) :
    Guarded E m.M (assignAt k D.uvars ns) ⟨name t.name, paramNamesAt k D.uvars, D.nparams,
      name c.name, c.fields.length, bodies⟩ ((paramNamesAt k D.uvars).map Level.param) := by
  intro cvC iT hfC' i hi
  have hi' : i < c.fields.length := hi
  obtain ⟨Γ, l, hform, hst, hl⟩ := hl
  obtain rfl : cvC = constValAt k c.name D.uvars (D.ctorType j c) := by
    have h1 : E.find? (name c.name) =
        some (ConstantInfo.ctorInfo cvC D.nparams c.fields.length iT) := hfC'
    rw [hfC] at h1
    cases h1
    rfl
  by_cases h0 : l.eval ns = 0
  · obtain ⟨hne, hw⟩ := hl.resolve_left (not_not_intro h0)
    by_cases hwr : (t.type.arity? D.nparams).isSome = true
    · -- the type is written as products over a sort that is not always zero
      refine .inl ⟨_, caps, levelAt k l, hfT, ?_, isAlwaysZero_levelAt k hne⟩
      show formerResSort (exprAt k t.type) = _
      rw [hform.eq_of_written hwr]
      unfold formerResSort
      rw [piResult_exprAt_forallTel_sort]
    · -- the block is not declared in `Prop`, and its level has the value `0`
      obtain ⟨E₀, ET, eqs₀, inEnv, hwf, hM₀, hE₀, hMT₀, hET₀, -, -⟩ :=
        admitted_block_model hcheck hM hd
      have htm : t ∈ D.types.take D.norig :=
        List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact ht)
      have hlev : t.level ≈ D.resultLevel := by
        obtain ⟨-, -, -, hwfT, -⟩ := hwf
        obtain ⟨-, hlev, -, -⟩ := hwfT t (List.mem_of_getElem? ht)
        exact hlev
      have hstD := former_standsFor hwf hM₀ hE₀ hj ht ns
      rw [hti, List.append_nil] at hstD
      have hres0 : D.resultLevel.eval ns = 0 := by
        rw [← VLevel.equiv_def.mp hlev ns, ← (hst.unique hstD hfit).2]
        exact h0
      have hresne : ¬ D.resultLevel ≈ VLevel.zero := fun hz =>
        hwr (hw D hd t htm hti c hc (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi'))
          (VLevel.equiv_def.mpr fun us =>
            (VLevel.equiv_def.mp hlev us).trans (VLevel.equiv_def.mp hz us)))
      have hdc : (j, c) ∈ D.ctors := by
        have : (j, c) ∈ D.ctors.filter (fun p => p.1 == j) := by
          rw [ctors_filter_eq ht, hc]; exact List.mem_singleton_self _
        exact List.mem_of_mem_filter this
      refine .inr (.inl fun _ i' hi'' _ zs hzs => ?_)
      have hiF : i' < c.fields.length := Nat.lt_of_le_of_lt hi'' hi'
      have hlt : D.nparams + i' < (c.params ++ c.fields.map (·.dom)).length := by
        simp only [List.length_append, List.length_map, hps']; omega
      have hz : FitsS (evalTele m.M (assignAt k D.uvars ns) σ₀ (D.nparams + i') ρ₀
          ((exprAt k (D.ctorType j c)).instantiateLevelParams (paramNamesAt k D.uvars)
            ((paramNamesAt k D.uvars).map Level.param))) zs := hzs
      rw [evalTele_instLevels, substFn_params, rho0_env] at hz
      have hdom := ctor_fields_prop hwf hM₀ hE₀ hMT₀ hET₀ hdc (containerOf_declared hj) hresne
        hres0 hiF (fitsS_take_of_evalTele m.M hns σ₀ _ (Nat.le_of_lt hlt) hz)
      show eval m.M (assignAt k D.uvars ns) σ₀ (pushList zs ρ₀) (piDom (D.nparams + i')
        ((exprAt k (D.ctorType j c)).instantiateLevelParams (paramNamesAt k D.uvars)
          ((paramNamesAt k D.uvars).map Level.param))) ∈ˢ (univ 0 : V)
      rw [piDom_instantiateLevelParams, eval_instLevels, substFn_params,
        show D.ctorType j c = Spec.Expr.forallTel (c.params ++ c.fields.map (·.dom)) _ from rfl,
        piDom_exprAt_forallTel k _ _ _ hlt, rho0_env, pushList_env, List.append_nil,
        eval_exprAt_evalS m.M hns σ₀]
      exact hdom
  · -- the level has not the value `0`
    refine .inr (.inr ⟨_, caps, l.eval ns, hfT, ?_, .inl h0⟩)
    show TowerEndsPt (caps.nparams + caps.nIdx) (eval m.M (assignAt k D.uvars ns) σ₀ ρ₀
      ((exprAt k t.type).instantiateLevelParams (paramNamesAt k D.uvars)
        ((paramNamesAt k D.uvars).map Level.param))) (l.eval ns)
    rw [eval_instLevels, substFn_params, rho0_env, eval_exprAt_evalS m.M hns σ₀,
      show (toSModel m.M).evalS ns [] t.type = _ from hst, evalS_forallTel, hcaps, ← hform.length]
    exact towerEndsPt_of_towerEnds (towerEnds_piTele_univ (l.eval ns) _)

/-! ## The law for con-leche's model -/

/-- **A field read at a fit of a structure-like constructor**, in con-leche's model of an accepted
check: where the structure's sort at the use is not `Prop` or the constructed value is not the
point, the read is the field (`field_of_table`, at the table of the translated block). -/
theorem read_at_fit {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) (hM : (toSModel m.M).Models (admitted ds).1 (admitted ds).2 .safe)
    {tn ctorNm : Lean.Name} {indU nP nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {T : Spec.Expr} {Δ : List Spec.Expr} {B : Spec.Expr}
    (h1 : (admitted ds).1.lookup tn =
      some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] isRec isRefl uInd))
    (h2 : (admitted ds).1.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Spec.Expr.forallTel Δ B) tn 0 nP nF uCtor))
    (hΔ : Δ.length = nP + nF)
    {ns : List Nat} (hns : ns.length = ctorU) {args : List V}
    (hfit : FitsS (teleS (toSModel m.M) ns Δ []) args) {i : Nat} (hi : i < nF)
    (hg : NeverPropAt (toSModel m.M) ds T indU nP ns ∨
      appList (m.M (name ctorNm) ns) args ≠ pt) :
    field (i + 1) (appList (m.M (name ctorNm) ns) args) = args.getD (nP + i) empty := by
  obtain ⟨-, -, -, -, hrec⟩ := accepted_facts h
  have hrec' : RecordsStored (· ∈ constantsOf (ds.flatMap decl)) E := by
    simpa [decls] using hrec
  obtain ⟨D, j, t, c, hd, hj, ht, hc, rfl, rfl, rfl, hord, rfl, rfl, rfl, hti, rfl, hct, hps, hret,
    hnd⟩ := admitted_struct hcheck h1 h2
  set k := blockShift D with hk
  set U := D.uvars with hU
  -- the constructor's type, at the fit
  have hlenΔ : Δ.length = (c.params ++ c.fields.map (·.dom)).length := by simp [hΔ, hps]
  obtain ⟨-, hB⟩ := forallTel_inj_of_length hlenΔ (hct.symm.trans rfl)
  rw [hret, typeName_of ht] at hB
  set cty := exprAt k (D.ctorType j c) with hcty
  have hctyΔ : cty = exprAt k (Spec.Expr.forallTel Δ B) := by rw [hcty, hct]
  -- the stored constructor
  obtain ⟨ci, hfC, hst, -⟩ := hrec' _ (blockConstAt_mem hd (ctorInfo_mem_blockInfos hj ht hc))
  obtain ⟨nF', T', rfl⟩ := hst.2.2.2 _ _ _ _ rfl
  set φ := assignAt k U ns with hφ
  set us := (paramNamesAt k U).map Level.param with hus
  have hlvns : lv φ us = ns := lv_assignAt hns
  have hsubst : Level.substFn φ (paramNamesAt k U) us = φ := substFn_params φ _
  obtain ⟨hWDTy, hmem⟩ := m.const_ty _ _ hfC ns (by
    show ns.length = (paramNamesAt k U).length
    rw [paramNamesAt_length]; exact hns)
  have hcl : cty.looseBVarsBounded 0 = true := (m.wf.consts _ (Env.find?_mem hfC)).2.2.2.1
  -- the arguments
  have hlen : args.length = D.nparams + c.fields.length := by
    rw [FitsS.length hfit, hΔ]
  set ts := args.take D.nparams with hts_def
  set fs := args.drop D.nparams with hfs_def
  have hargs : args = ts ++ fs := (List.take_append_drop _ _).symm
  have hts : ts.length = D.nparams := by simp [hts_def, hlen]
  have hfs : fs.length = c.fields.length := by simp [hfs_def, hlen]
  have hfitC : FitsS (evalTele m.M φ σ₀ (D.nparams + c.fields.length) ρ₀ cty) (ts ++ fs) := by
    rw [rho0_env, hctyΔ, ← hΔ, evalTele_exprAt_forallTel m.M hns σ₀ B Δ [], ← hargs]
    exact hfit
  have hs : (cty.stripPis (D.nparams + c.fields.length)).isSome = true := by
    obtain ⟨bs, hbs⟩ := stripPis_exprAt_forallTel k B Δ Δ.length (Nat.le_refl _)
    rw [hctyΔ, ← hΔ, hbs]; rfl
  have hbody : piBody (D.nparams + c.fields.length) cty = Expr.mkAppN
      (.const (name t.name) ((VLevel.params U).map (levelAt k)))
      ((Spec.Expr.bvarsFrom c.fields.length D.nparams ++ []).map (exprAt k)) := by
    rw [hctyΔ, ← hΔ, piBody_exprAt_forallTel, hB, exprAt_appN]
    rfl
  have hlv : ((VLevel.params U).map (levelAt k)).map (Level.eval φ) = ns := by
    rw [levelsAt_eval hns, params_eval hns]
  have hargv : ((Spec.Expr.bvarsFrom c.fields.length D.nparams ++ []).map (exprAt k)).map
      (eval m.M φ σ₀ (pushList (ts ++ fs) ρ₀)) = ts := by
    rw [rho0_env, pushList_env, List.append_nil, List.append_nil, List.map_map]
    have he : ((fun e => eval m.M φ σ₀ (env (ts ++ fs).reverse) e) ∘ exprAt k) =
        (toSModel m.M).evalS ns (ts ++ fs).reverse :=
      funext fun e => eval_exprAt_evalS m.M hns σ₀ e _
    rw [he, List.reverse_append]
    have := bvarsFrom_evalS (toSModel m.M) ns fs.reverse ts []
    rw [List.length_reverse, List.append_nil, hfs, hts] at this
    exact this
  obtain ⟨hxT, hspC, hfam⟩ := ctor_facts hs hWDTy hmem hfitC hbody hlv hargv
  -- the family at the constructed value: its table and its record
  obtain ⟨-, hfitD, ⟨bodies, htbl, hb⟩, caps, hfT, hcaps⟩ :=
    family_at_member hcheck h m hM hd hnd hord hj ht hc hti hps hns hts hfam.2 hxT
  -- the law at the table
  have hlaw : field (i + 1) (appList (m.M (name c.name) ns) (ts ++ fs)) = fs.getD i empty := by
    have hguard : Guarded E m.M φ ⟨name t.name, paramNamesAt k U, D.nparams, name c.name,
        c.fields.length, bodies⟩ us ∨ appList (m.M (name c.name) ns) (ts ++ fs) ≠ pt :=
      hg.imp (fun hl => guarded_at_use hcheck m hM hd hj ht hc hti hps hfC hfT hcaps hns hfitD hl
        bodies) (fun hx => by rwa [hargs] at hx)
    have := field_of_table m φ htbl hb hcl
      (fun cvC iT hf => by
        have h1 : E.find? (name c.name) =
            some (ConstantInfo.ctorInfo cvC D.nparams c.fields.length iT) := hf
        have h2 : E.find? (name c.name) = some (ConstantInfo.ctorInfo
            (constValAt k c.name U (D.ctorType j c)) D.nparams nF' T') := hfC
        rw [h2] at h1
        cases h1
        exact ⟨rfl, rfl⟩)
      (us := us) (List.length_map _) (by rw [hsubst]; exact hWDTy.1) hts hfs
      (by rw [hsubst]; exact hfitC) (by rw [hlvns]; exact hfam) (by rw [hlvns]; exact hxT)
      (by rw [hlvns]; exact hspC) (by rw [hlvns]; exact hguard) i hi
    rw [hlvns] at this
    exact this
  -- the reading of the projection
  show field (i + 1) (appList (m.M (name c.name) ns) args) = args.getD (D.nparams + i) empty
  have hget : args.getD (D.nparams + i) empty = fs.getD i empty := by
    rw [hargs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show D.nparams + i - ts.length = i by omega, ← List.getD_eq_getElem?_getD]
  rw [hget, hargs]
  exact hlaw

/-- **The constructor-field law of con-leche's model, at its structure-like families**: for a
stream the specification admits and con-leche's verified check accepts as translated, the reading
of an environment model of the check's environment by the specification (`toSModel`), a model of the
admitted environment, has the
constructor-field law at every family without indices: where the structure's sort at the use is
never `Prop` the guard of its table holds (`guarded_at_use`); where the field's sort is `Prop` its
domain at the fit is a proposition, and a constructed point has the point for its field. Under the
semantic policy the structures of the stream that are declared in `Prop` and have a field are to
show their sort. -/
theorem fieldLawAt_of_model {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) (hM : (toSModel m.M).Models (admitted ds).1 (admitted ds).2 .safe)
    (hprop : pg = .semEqZero → PropStructuresWritten ds) :
    FieldLawAt (toSModel m.M) pg (admitted ds).1 false := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B h1 h2 hT hΔ hix
    ls hls us hst args hfit i hi structLvl fieldLvl hlink hdom hguard
  have hnI : nI = 0 := by simpa using hix
  subst hnI
  have hns : (ls.map (VLevel.eval us)).length = ctorU := by rw [List.length_map]; exact hls
  have hnp : Spec.projStructNeverProp pg structLvl →
      NeverPropAt (toSModel m.M) ds T indU nP (ls.map (VLevel.eval us)) := fun hnp =>
    ⟨Γ, l, hT, hst, (neverProp_at_use hnp hlink us).imp_right fun hs => ⟨hs.2, hprop hs.1⟩⟩
  generalize ls.map (VLevel.eval us) = ns at hns hfit hdom hnp ⊢
  show field (i + 1) (appList (m.M (name ctorNm) ns) args) = args.getD (nP + i) empty
  rcases hguard with hs | hzero
  · exact read_at_fit hcheck h m hM h1 h2 hΔ hns hfit hi (.inl (hnp hs))
  · rw [univ_eval_of_equiv_zero hzero] at hdom
    by_cases hx : appList (m.M (name ctorNm) ns) args = pt
    · rw [hx, field_pt]
      have hmemF := fitsS_teleS_getD (toSModel m.M) ns Δ [] args hfit (nP + i)
        (by rw [hΔ]; omega)
      rw [List.append_nil] at hmemF
      exact (eq_pt_of_mem_univZero hdom hmemF).symm
    · exact read_at_fit hcheck h m hM h1 h2 hΔ hns hfit hi (.inr hx)

/-- **The non-point field law of con-leche's model, at its structure-like families**: a read that is
not the point comes from a constructed value that is not the point, where the table's ι law makes
it the field. -/
theorem nonPointFieldLawAt_of_model {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) (hM : (toSModel m.M).Models (admitted ds).1 (admitted ds).2 .safe) :
    NonPointFieldLawAt (toSModel m.M) (admitted ds).1 false := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Δ B h1 h2 hΔ hix
    ls hls us args hfit i hi hne
  have hns : (ls.map (VLevel.eval us)).length = ctorU := by rw [List.length_map]; exact hls
  generalize ls.map (VLevel.eval us) = ns at hns hfit hne ⊢
  have hnI : nI = 0 := by simpa using hix
  subst hnI
  exact read_at_fit hcheck h m hM h1 h2 hΔ hns hfit hi (.inr fun hx => hne (by
    show field (i + 1) (appList (m.M (name ctorNm) ns) args) = pt
    rw [hx, field_pt]))

/-! ## The projection typing law for con-leche's model -/

/-- **The projection typing law of con-leche's model, at its structure-like families**: for a
stream the specification admits and con-leche's verified check accepts as translated, a member of a
family without indices projects into its field's domain at the parameters and the earlier
projections, wherever the structure's sort at the use is never `Prop` or the member is not the
point: the table's typing law (`typing_of_table`), at the parameters' fit that the membership
itself gives (`family_at_member`, the family at the parameters being a type). Under the semantic
policy the structures of the stream that are declared in `Prop` and have a field are to show their
sort. -/
theorem projTypeLawAt_of_model {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) (hM : (toSModel m.M).Models (admitted ds).1 (admitted ds).2 .safe)
    (hprop : pg = .semEqZero → PropStructuresWritten ds) :
    ProjTypeLawAt (toSModel m.M) pg (admitted ds).1 false := by
  obtain ⟨-, -, -, -, hrec⟩ := accepted_facts h
  have hrec' : RecordsStored (· ∈ constantsOf (ds.flatMap decl)) E := by
    simpa [decls] using hrec
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Γ Δ l B h1 h2 hT hΔ hix
    ls hls us hst ps is x hps his hS hx i hi hguard
  have hnI : nI = 0 := by simpa using hix
  subst hnI
  obtain rfl : is = [] := List.eq_nil_of_length_eq_zero his
  rw [List.append_nil] at hS hx
  -- the family at the parameters is a type, so not the point
  have hne : appList ((toSModel m.M).const tn (ls.map (VLevel.eval us))) ps ≠ pt :=
    (IsTy_of_mem_univ hS).ne_pt
  -- the guard at the use
  have hguard' : NeverPropAt (toSModel m.M) ds T indU nP (ls.map (VLevel.eval us)) ∨ x ≠ pt :=
    hguard.imp (fun hnp => ⟨Γ, l, hT, hst,
      (neverProp_at_use hnp (VLevel.equiv_def.mpr fun _ => rfl) us).imp_right fun hs =>
        ⟨hs.2, hprop hs.1⟩⟩) id
  have hns : (ls.map (VLevel.eval us)).length = ctorU := by rw [List.length_map]; exact hls
  generalize ls.map (VLevel.eval us) = ns at hns hx hne hguard' ⊢
  obtain ⟨D, j, t, c, hd, hj, ht, hc, rfl, rfl, rfl, hord, rfl, rfl, rfl, hti, rfl, hct, hps', -,
    hnd⟩ := admitted_struct hcheck h1 h2
  set k := blockShift D with hk
  set U := D.uvars with hU
  -- the parameters meet the application clauses and fit the block's telescope; the table
  obtain ⟨hsp, hfitD, ⟨bodies, htbl, hb⟩, caps, hfT, hcaps⟩ :=
    family_at_member hcheck h m hM hd hnd hord hj ht hc hti hps' hns hps hne hx
  -- the stored constructor's type is closed
  obtain ⟨ci, hfC, hst, -⟩ := hrec' _ (blockConstAt_mem hd (ctorInfo_mem_blockInfos hj ht hc))
  obtain ⟨nF', T', rfl⟩ := hst.2.2.2 _ _ _ _ rfl
  have hcl : (exprAt k (D.ctorType j c)).looseBVarsBounded 0 = true :=
    (m.wf.consts _ (Env.find?_mem hfC)).2.2.2.1
  set φ := assignAt k U ns with hφ
  set us' := (paramNamesAt k U).map Level.param with hus'
  have hlvns : lv φ us' = ns := lv_assignAt hns
  have hsubst : Level.substFn φ (paramNamesAt k U) us' = φ := substFn_params φ _
  -- the table's typing law, at the field's domain
  have hmem : field (i + 1) x ∈ˢ eval m.M (Level.substFn φ (paramNamesAt k U) us') σ₀
      (pushList (ps ++ preFields i x) ρ₀) (piDom (D.nparams + i) (exprAt k (D.ctorType j c))) :=
    typing_of_table m φ htbl hb hcl (us := us') (List.length_map _) hps
      (by rw [hlvns]; exact ⟨hsp, hne⟩) (by rw [hlvns]; exact hx)
      (hguard'.imp (fun hl => guarded_at_use hcheck m hM hd hj ht hc hti hps' hfC hfT hcaps hns
        hfitD hl bodies) id) hi
  have hev : eval m.M φ σ₀ (pushList (ps ++ preFields i x) ρ₀)
      (exprAt k (Δ.getD (D.nparams + i) (.sort .zero))) =
      (toSModel m.M).evalS ns (ps ++ preFields i x).reverse
        (Δ.getD (D.nparams + i) (.sort .zero)) := by
    rw [rho0_env, pushList_env, List.append_nil]
    exact eval_exprAt_evalS m.M hns σ₀ _ _
  rw [hsubst, hct, piDom_exprAt_forallTel k B Δ _ (by omega), hev] at hmem
  exact hmem

/-! ## The η law for con-leche's model -/

theorem projS_eq_field : ∀ (i : Nat) (x : V), Tower.projS i x = field i x
  | 0, _ => rfl
  | i + 1, x => projS_eq_field i (ssnd x)

/-- **The η law of con-leche's model**: for a stream the specification admits and con-leche's
verified check accepts as translated, a member of a structure-like family at parameters, where the
family there is a type, is the constructor at the parameters and its projections: the table's η
law (`TowerEtaLaw`), at the parameters' application clauses that the membership gives
(`family_at_member`). -/
theorem etaLaw_of_model {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) (hM : (toSModel m.M).Models (admitted ds).1 (admitted ds).2 .safe) :
    EtaLaw (toSModel m.M) (admitted ds).1 := by
  intro tn ctorNm indU nP nN ctorU nF allNms isRefl uInd uCtor T Δ B h1 h2 hΔ
    ls hls us ps x hps hty hx
  have hns : (ls.map (VLevel.eval us)).length = indU := by rw [List.length_map]; exact hls
  generalize ls.map (VLevel.eval us) = ns at hns hty hx ⊢
  obtain ⟨D, j, t, c, hd, hj, ht, hc, rfl, rfl, rfl, hord, rfl, hUC, rfl, hti, rfl, -, hps', -,
    hnd⟩ := admitted_struct hcheck h1 h2
  set k := blockShift D with hk
  set U := D.uvars with hU
  -- the parameters meet the application clauses of the family, which is no point
  obtain ⟨hsp, -, ⟨bodies, htbl, -⟩, caps, hfT, -⟩ :=
    family_at_member hcheck h m hM hd hnd hord hj ht hc hti hps' hns hps hty.ne_pt hx
  set φ := assignAt k U ns with hφ
  set us' := (paramNamesAt k U).map Level.param with hus'
  have hlvns : lv φ us' = ns := lv_assignAt hns
  -- the table's η law
  obtain ⟨-, heta⟩ := (m.laws.tower_ok φ).table _ _ htbl
  have hfam : FamFit (m.M (name t.name) ns) ps := ⟨hsp, hty.ne_pt⟩
  have hη := (heta _ caps hfT us' (List.length_map _)).1 ps x hps
    (by rw [hlvns]; exact hfam) (by rw [hlvns]; exact hx)
  rw [hlvns] at hη
  refine hη.trans ?_
  show appList (m.M (name c.name) ns) (etaSpine c.fields.length ps x) =
    appList (m.M (name c.name) ns) (ps ++ (List.range c.fields.length).map fun j => field (j + 1) x)
  simp only [etaSpine, projS_eq_field]

/-! ## The model with the laws -/

/-- **con-leche's model has the projection laws**: for a stream the specification admits and
con-leche's verified check accepts as translated, con-leche's model is a model of the stream's
records (`IsModel`, as `ConLeche.model_exists` gives) whose reading by the specification
(`toSModel`) is a model of the admitted environment, a closed one, and has the constructor-field
law, the projection typing law and the non-point field law
at every family without indices, and the η law. The hole names no record of the stream; under the
semantic policy its structures that are declared in `Prop` and have a field show their sort. -/
theorem laws_of_accepted {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
    (hprop : pg = .semEqZero → PropStructuresWritten ds)
    {pins : List NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk) :
    ∃ model : ConLeche.Name → List Nat → V,
      IsModel V model (· ∈ constantsOf (ds.flatMap decl)) ∧
      (toSModel model).Models (admitted ds).1 (admitted ds).2 .safe ∧
      Spec.EnvClosed (admitted ds).1 (admitted ds).2 ∧
      FieldLawAt (toSModel model) pg (admitted ds).1 false ∧
      ProjTypeLawAt (toSModel model) pg (admitted ds).1 false ∧
      NonPointFieldLawAt (toSModel model) (admitted ds).1 false ∧
      EtaLaw (toSModel model) (admitted ds).1 := by
  cases h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) with
  | error e => rw [h] at accepted; cases accepted
  | ok E =>
  obtain ⟨m⟩ := ConLeche.Cached.checkDecls_sound (V := V) h
  obtain ⟨-, -, -, -, hrec⟩ := accepted_facts h
  have hrec' : RecordsStored (· ∈ constantsOf (ds.flatMap decl)) E := by
    simpa [decls] using hrec
  have hIs := isModel_of_envModelS m hrec'
  obtain ⟨⟨venv, -, hM⟩, hE⟩ := extendS (pg := pg) (fuel := fuel) (rcis := []) (q := false)
    (eqs := fun _ => False) (eqL := []) hIs hhole (fun d hd => hd) (fun _ h => nomatch h)
    (show SpecHolds m.M (Spec.Check.envOf [] false) (fun _ => False) from SpecHolds.empty m.M)
    (show Spec.EnvClosed (Spec.Check.envOf [] false) (fun _ => False) from Spec.envClosed_empty)
    Spec.Env.NoUnsafe.empty (fun _ h => nomatch h) hcheck
  exact ⟨m.M, hIs, hM, hE, fieldLawAt_of_model hcheck h m hM hprop,
    projTypeLawAt_of_model hcheck h m hM hprop, nonPointFieldLawAt_of_model hcheck h m hM,
    etaLaw_of_model hcheck h m hM⟩

/-- **A stream the specification admits and con-leche accepts has a model in the specification's
set semantics with the field and projection typing laws at its families without indices**, and
its point constructed there: con-leche's model, read by the specification
(`laws_of_accepted`; the point by
`pointConstructedAt_of_admitted`, which holds in every model of the admitted environment). Under the
semantic policy the structures of the stream that are declared in `Prop` and have a field are to
show their sort. -/
theorem specModel_lawsAt_of_upstream {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
    (hprop : pg = .semEqZero → PropStructuresWritten ds)
    {pins : List NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk) :
    ∃ M : SModel V, M.Models (admitted ds).1 (admitted ds).2 .safe ∧
      Spec.EnvClosed (admitted ds).1 (admitted ds).2 ∧ FieldLawAt M pg (admitted ds).1 false ∧
      ProjTypeLawAt M pg (admitted ds).1 false ∧ PointConstructedAt M (admitted ds).1 false ∧
      NonPointFieldLawAt M (admitted ds).1 false ∧ EtaLaw M (admitted ds).1 := by
  obtain ⟨model, -, hM, hE, hFL, hPT, hNP, hEta⟩ :=
    laws_of_accepted (V := V) hcheck hhole hprop accepted
  exact ⟨toSModel model, hM, hE, hFL, hPT, pointConstructedAt_of_admitted hcheck hM, hNP, hEta⟩

/-- **The whole projection laws** (`ProjLaws`), where no indexed single-constructor family of the
stream has a field (the indexed remainder, a premise; on `Init.Prelude` its indexed
single-constructor families, `Eq` and `HEq`, have none), and, under the semantic policy, the
structures of the stream that are declared in `Prop` and have a field show their sort. -/
theorem specModel_laws_of_upstream {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
    (hprop : pg = .semEqZero → PropStructuresWritten ds)
    (hidx : ∀ {ctorNm : Lean.Name} {ctorU : Nat} {ctorTy : Spec.Expr} {tn : Lean.Name}
      {nP nF : Nat} {uCtor : Bool} {indU : Nat} {indTy : Spec.Expr} {nI nN : Nat}
      {allNms : List Lean.Name} {isRec isRefl uInd : Bool},
      (admitted ds).1.lookup tn =
        some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      (admitted ds).1.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor) →
      nI ≠ 0 → nF = 0)
    {pins : List NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk) :
    ∃ M : SModel V, M.Models (admitted ds).1 (admitted ds).2 .safe ∧
      Spec.EnvClosed (admitted ds).1 (admitted ds).2 ∧ ProjLaws M pg (admitted ds).1 := by
  obtain ⟨M, hM, hE, hFL, hPT, hPC, hNP, hEta⟩ :=
    specModel_lawsAt_of_upstream (V := V) hcheck hhole hprop accepted
  exact ⟨M, hM, hE, ⟨⟨hFL, fieldLawAt_indexed_of_noFields hidx⟩,
    ⟨hPT, projTypeLawAt_indexed_of_noFields hidx⟩,
    ⟨hPC, pointConstructedAt_indexed_of_noFields hidx⟩,
    ⟨hNP, nonPointFieldLawAt_indexed_of_noFields hidx⟩, hEta⟩⟩

/-- **A stream the specification admits and con-leche accepts has a model of the specification
with its extensions**, where no indexed single-constructor family of the stream has a field (the
indexed premise), and, under the semantic policy, its structures that are declared in `Prop` and
have a field show their sort: every judgment over the admitted environment, `let`, literals,
projections and structure eta included, holds in it at all universe values. -/
theorem specModel_of_upstream_ext {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
    (hprop : pg = .semEqZero → PropStructuresWritten ds)
    (hidx : ∀ {ctorNm : Lean.Name} {ctorU : Nat} {ctorTy : Spec.Expr} {tn : Lean.Name}
      {nP nF : Nat} {uCtor : Bool} {indU : Nat} {indTy : Spec.Expr} {nI nN : Nat}
      {allNms : List Lean.Name} {isRec isRefl uInd : Bool},
      (admitted ds).1.lookup tn =
        some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      (admitted ds).1.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor) →
      nI ≠ 0 → nF = 0)
    {pins : List NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk) :
    ∃ M : SModel V, M.Models (admitted ds).1 (admitted ds).2 .safe ∧
      ∀ {ext : Bool} {U : Nat} {Γ : List Spec.LocalDecl} {e₁ e₂ A : Spec.Expr},
        Spec.TypedDefEq ext pg (admitted ds).1 (admitted ds).2 U .safe Γ e₁ e₂ A →
        ∀ ns : List Nat, M.Holds ns Γ e₁ e₂ A := by
  obtain ⟨M, hM, hE, hL⟩ :=
    specModel_laws_of_upstream (V := V) hcheck hhole hprop hidx accepted
  exact ⟨M, hM, fun H ns => SModel.holds_ext hM hE hL ns H⟩

/-- **No stream the specification admits and con-leche accepts proves `False` with the
extensions on**, where no indexed single-constructor family of the stream has a field and, under
the semantic policy, its structures that are declared in `Prop` and have a field show their sort,
with ω strongly inaccessible cardinals: every judgment holds in the model
(`SModel.no_false_ext`). -/
theorem specConsistent_of_upstream_ext (hω : OmegaInaccessibles.{u}) {pg : Spec.ProjGuardPolicy}
    {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
    (hprop : pg = .semEqZero → PropStructuresWritten ds)
    (hidx : ∀ {ctorNm : Lean.Name} {ctorU : Nat} {ctorTy : Spec.Expr} {tn : Lean.Name}
      {nP nF : Nat} {uCtor : Bool} {indU : Nat} {indTy : Spec.Expr} {nI nN : Nat}
      {allNms : List Lean.Name} {isRec isRefl uInd : Bool},
      (admitted ds).1.lookup tn =
        some (.inductInfo tn indU indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      (admitted ds).1.lookup ctorNm = some (.ctorInfo ctorNm ctorU ctorTy tn 0 nP nF uCtor) →
      nI ≠ 0 → nF = 0)
    {pins : List NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk)
    (ext : Bool) (U : Nat) :
    ¬ ∃ e, Spec.TypedHasType ext pg (admitted ds).1 (admitted ds).2 U .safe [] e
      Spec.falseExpr := by
  obtain ⟨κ, mono, inacc⟩ := hω
  let _inst : ConLeche.SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ mono inacc
  obtain ⟨M, hM, hE, hL⟩ :=
    specModel_laws_of_upstream (V := ZFSet.{u}) hcheck hhole hprop hidx accepted
  rintro ⟨e, H⟩
  exact SModel.no_false_ext hM hE hL H

end Mettapedia.Languages.Lean.ConLecheModel.Upstream.FieldLawConLeche
