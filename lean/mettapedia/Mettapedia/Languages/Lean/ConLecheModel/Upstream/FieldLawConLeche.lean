module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.AdmittedBlocks
public import Mettapedia.Languages.Lean.ConLecheModel.FieldLaw
public import Mettapedia.Languages.Lean.ConLecheModel.ProjSoundness
public import ConLeche.Model.Inductives.StructBody
public import ConLeche.Model.Rules.Kit
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.IsModelRecords
public import ConLeche.Verify.Cached.DeclPushes
public import ConLeche.Verify.Cached.WalkersC
public import ConLeche.Verify.Cached.MainC
public import ConLeche.Verify.Cached.PushChain
public import ConLeche.Model.IsModelBridge
public import ConLeche.Model.Modular.Valid
public import ConLeche.Verify.Inductives.DirectInv
public import ConLeche.Verify.Inductives.BlockShapeInv
public import ConLeche.Model.Inductives.GenExtraRows
public import ConLeche.Verify.PropWhen
public import ConLeche.Verify.Level

/-!
# The constructor-field and projection typing laws for con-leche's model

**This file is the one place that reads con-leche's internals.** con-leche's exported `IsModel`
states neither the constructor-field law (`FieldLaw`) nor the projection typing law
(`ProjTypeLaw`); its environment model does, through the projection tables of its
structure-like families (`TowerOk`). This file derives both laws from that model, for con-leche as
pinned at commit `442df7eda`. Should con-leche export the laws beside `IsModel`, this file is the
one to replace: what follows it uses `laws_of_accepted` and the two theorems that close the file.

* **A table's typing law at a member** (`typing_of_table`): at a stored projection table, a member
  of the family at parameters the family applies to has its read `field (i + 1)` in the
  projection body, which is the field's domain at the parameters and the earlier reads
  (`eval_structProjBody`), where the family's stored sort is not always zero or the member is not
  the point.
* **A table's fields** (`field_of_table`): at a stored projection table, the field read
  `field (i + 1)` of a constructor application fitting the constructor's type is the `i`-th
  field, under the same guard. By induction on the field: the typing law puts the read in the
  field's domain at the earlier reads, which are the earlier fields; where the read is not the
  point, the table's ι law makes it the field; where it is, the domain holds the point, so it is
  a proposition and the field is the point too.
* **An accepted check** (`accepted_facts`): its environment is the stream's, its names are
  distinct, its records are stored, and every block it read has its tables (`declsRun_tables`:
  the block check computes them before installing them).
* **A translated block, as con-leche reads it** (`blockSplit_translated`, `translated_member`,
  `blockTables_find`): a type former of a specification block with one constructor and no index
  is a member with that constructor, no index and projections, alone under its name, and its
  table holds the bodies read off the translated constructor type (`accepted_table`). In a mutual
  block, a constructor belongs to the member its result names (`ctorMember?_translated`).
* **The specification's fits, read by con-leche** (`evalTele_exprAt_forallTel`,
  `piDom_exprAt_forallTel`, `evalS_ctorResult`, `ctor_facts`). A member of the family at
  parameters gives the parameters' application clauses itself (`spineOk_of_mem_appList`): at
  each step the former is the point or a graph over the domain, and off the domain its
  application is empty, which has no member.
* **The guard at the use.** Where the structure's sort at the use is never `Prop`, its declared
  sort is not always zero (`not_equiv_zero_of_use`), so neither is the sort con-leche stores
  (`isAlwaysZero_levelAt`): that is the guard of the table's typing law, which then holds at every
  member of the family, the point included. The field law covers a field exactly when the
  projection guard admits it at a use (`FieldLawAt`); where the field's sort at the use is `Prop`,
  its domain at the fit is a proposition: a constructed value that is not the point has its field
  read off the table, and the point's field is the point, as is the field. The typing law covers
  a member off the point at every use (`ProjTypeLawAt`); the point of a structure in `Prop` is
  the business of `PointConstructedAt` and `proj_pt_mem_of_fit`, which need no table.
* **A field read at a fit** (`read_at_fit`): where the family's declared sort is not always zero or
  the constructed value is not the point, the read is the field. The field law
  (`fieldLawAt_of_model`) and the non-point field law (`nonPointFieldLawAt_of_model`) follow.
* **The η law** (`etaLaw_of_model`): the table's η law, at the parameters' fit a member gives
  (`spineOk_of_former`).
* **The laws** (`fieldLawAt_of_model`, `projTypeLawAt_of_model`, `laws_of_accepted`): for a
  stream the specification admits and con-leche's verified check accepts as translated,
  con-leche's model, read by the specification, has the field, typing and non-point field laws at
  every family without indices, and the η law.
  With the transfer, a model of the admitted environment with them and with its points
  constructed (`specModel_lawsAt_of_upstream`; `pointConstructedAt_of_admitted` holds in every
  model of the admitted environment), and the whole laws where no indexed single-constructor
  family has a field (`specModel_laws_of_upstream`; the indexed remainder stays this premise).
* **The specification with its extensions** (`specModel_of_upstream_ext`,
  `specConsistent_of_upstream_ext`): under the same premise, every judgment over the admitted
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

/-- **A table's typing law at a member**: at a stored projection table, a member of the family at
parameters the family applies to (`FamFit`), where the family's stored sort is not always zero or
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
    (hguard : (∃ cvT caps s, env.find? T = some (.indInfo cvT caps) ∧
        formerResSort cvT.type = some s ∧ s.isAlwaysZero = false) ∨ x ≠ pt)
    {i : Nat} (hi : i < tbl.numFields) :
    field (i + 1) x ∈ˢ eval m.M (Level.substFn φ tbl.levelParams us) σ₀
      (pushList (ts ++ preFields i x) ρ₀) (piDom (tbl.numParams + i) cty) := by
  have hsn := (Env.findTable?_mem htbl).2.1
  obtain ⟨-, -, -, -, cvC, iT, -, -, hlaw⟩ :=
    (m.laws.tower_ok φ).entry T i (tbl.entry i) (Env.findProj?_of_table htbl hi)
  obtain ⟨hA, -⟩ := hlaw us hus
  have hguardA : TowerGuardAt env m.M φ (tbl.entry i) us cvC ∨ x ≠ pt := by
    rcases hguard with h | h
    · left; left
      simpa [ProjTable.entry, hsn] using h
    · exact .inr h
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
    (hguard : (∃ cvT caps s, env.find? T = some (.indInfo cvT caps) ∧
        formerResSort cvT.type = some s ∧ s.isAlwaysZero = false) ∨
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

/-! ## The tables of an accepted run

An accepted run read every block (`declsRun_blockRead`) and installed its projection tables, which
its block check computed (`blockTables`): at a recognised block they exist. -/

open ConLeche.Cached in
/-- **An accepted block check computed its tables.** -/
theorem checkBlockKS_tables (mode : CheckMode) (fe : FEnv) (block : List ConstantInfo)
    (p : BlockShape) :
    Yields (checkBlockKS mode fe block p) (fun _ => ∃ Q, blockTables p p.projMembers = some Q) := by
  unfold checkBlockKS
  rw [blockTablesC_eq]
  refine Yields.ofDecCases (fun _ => Yields.ofThrowBind) (fun _ => ?_)
  refine Yields.ofDecCases (fun _ => Yields.ofThrowBind) (fun _ => ?_)
  ybind
  ybind
  ybind
  exact Yields.bind' Yields.unwrapOr fun Q hQ => Yields.const ⟨Q, hQ⟩

open ConLeche.Cached in
/-- **An accepted block step computed the tables of the block it read.** -/
theorem checkDeclStepC_tables (mode : CheckMode) (pins : List NatOpPinSet) (fe : FEnv)
    (block : List ConstantInfo) (nP : Nat) :
    Yields (checkDeclStepC mode pins fe (.indDecl block nP))
      (fun _ => ∀ p, readBlock nP block = .ok p → ∃ Q, blockTables p p.projMembers = some Q) := by
  unfold checkDeclStepC
  ybind
  unfold checkDeclC
  ybind
  refine Yields.bind' (Q := fun _ => ∀ p, readBlock nP block = .ok p →
    ∃ Q, blockTables p p.projMembers = some Q) ?_ fun _ h => ?_
  · unfold checkDeclKindC
    simp only []
    unfold checkIndDeclC
    split
    · cases hbp : readBlock nP block with
      | error e => exact Yields.ofThrow
      | ok p =>
        refine Yields.bind' (checkBlockKS_tables mode _ block p) fun _ h => ?_
        split
        · exact Yields.pure fun p' hp' => by cases hp'; exact h
        · exact Yields.ofThrow
    · exact Yields.ofThrow
  · ybind
    yields
    exact Yields.pure h

open ConLeche.Cached in
/-- **Every block of an accepted run has its tables.** -/
theorem declsRun_tables {mode : CheckMode} {pins : List NatOpPinSet} {maxNatSize : Nat}
    {J : Option Solution} {ds : List Declaration} {p q : Nat × FEnv}
    (h : DeclsRun mode pins maxNatSize J ds p q) :
    ∀ d ∈ ds, ∀ block nP, d = .indDecl block nP → ∀ b, readBlock nP block = .ok b →
      ∃ Q, blockTables b b.projMembers = some Q := by
  induction h with
  | nil => intro _ h; exact nomatch h
  | @cons pd ds p p₁ q hstep rest ih =>
    intro d hd block nP hdb
    rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨fe₁, s₁, -, hC⟩ := declStep_ok hstep
      subst hdb
      rw [checkRecordC_own mode J _ rfl] at hC
      exact checkDeclStepC_tables mode pins _ block nP _ fe₁ s₁ hC
    · exact ih d hd block nP hdb

open ConLeche.Cached in
/-- **What an accepted check gives**: its environment is the stream's, its constants' names are
distinct, its blocks were read and have their tables, and its records are stored. -/
theorem accepted_facts {pins : List NatOpPinSet} {maxNatSize : Nat} {ds : Array Declaration}
    {env : Env} (h : ConLeche.Cached.checkDecls .verified pins maxNatSize ds = .ok env) :
    env = streamEnv ds.toList ∧ NodupNames env ∧
      (∀ d ∈ ds.toList, ∀ block nP, d = .indDecl block nP → BlockRead nP block) ∧
      (∀ d ∈ ds.toList, ∀ block nP, d = .indDecl block nP → ∀ b, readBlock nP block = .ok b →
        ∃ Q, blockTables b b.projMembers = some Q) ∧
      RecordsStored (· ∈ constantsOf ds.toList) env := by
  obtain ⟨n, fe, run, hfe⟩ := checkDecls_run .verified h
  have henv : fe.env = streamEnv ds.toList := declsRun_env .verified run
  have hnd : NodupNames fe.env :=
    (declsRun_chain .verified run (PushChain.refl Env.empty)).2.2.1 List.nodup_nil
  subst hfe
  exact ⟨henv, hnd, declsRun_blockRead run, declsRun_tables run, checkDecls_recordsStored h⟩

/-! ## A translated block, as con-leche reads it

A block of the specification is given to con-leche as its records in order, the type formers, the
constructors and the recursors (`blockConstAt`). con-leche's reader splits them (`blockSplit`):
the formers' common data, the constructors' with their counts, the recursors. -/

theorem blockSplit_indInfo (cv : ConstantVal) (caps : IndCaps) (rest : List ConstantInfo) :
    blockSplit (ConstantInfo.indInfo cv caps :: rest) =
      (blockSplit rest).map fun q => (cv :: q.1, q.2) := rfl

theorem blockSplitCtors_ctorInfo (cv : ConstantVal) (nP nF : Nat) (T : ConLeche.Name)
    (rest : List ConstantInfo) :
    blockSplitCtors (ConstantInfo.ctorInfo cv nP nF T :: rest) =
      (blockSplitCtors rest).map fun q => ((cv, nP, nF) :: q.1, q.2) := rfl

theorem blockSplit_formers : ∀ (cvs : List ConstantVal) (rest : List ConstantInfo),
    blockSplit ((cvs.map fun cv => ConstantInfo.indInfo cv {}) ++ rest) =
      (blockSplit rest).map fun q => (cvs ++ q.1, q.2)
  | [], rest => by
    rw [List.map_nil, List.nil_append]
    cases blockSplit rest <;> rfl
  | cv :: cvs, rest => by
    rw [List.map_cons, List.cons_append, blockSplit_indInfo, blockSplit_formers cvs rest,
      Option.map_map]
    rfl

theorem blockSplit_of_head {l : List ConstantInfo}
    (h : ∀ cv caps rest, l ≠ ConstantInfo.indInfo cv caps :: rest) :
    blockSplit l = (blockSplitCtors l).map fun q => ([], q.1, q.2) := by
  cases l with
  | nil => rfl
  | cons c rest => cases c <;> first | rfl | exact absurd rfl (h _ _ _)

theorem blockSplitCtors_ctors : ∀ (cs : List (ConstantVal × Nat × Nat × ConLeche.Name))
    (rest : List ConstantInfo),
    blockSplitCtors ((cs.map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2.1 c.2.2.2) ++ rest) =
      (blockSplitCtors rest).map fun q => ((cs.map fun c => (c.1, c.2.1, c.2.2.1)) ++ q.1, q.2)
  | [], rest => by
    rw [List.map_nil, List.nil_append]
    cases blockSplitCtors rest <;> rfl
  | c :: cs, rest => by
    rw [List.map_cons, List.cons_append, blockSplitCtors_ctorInfo, blockSplitCtors_ctors cs rest,
      Option.map_map]
    rfl

theorem blockSplitCtors_of_head {l : List ConstantInfo}
    (h : ∀ cv nP nF T rest, l ≠ ConstantInfo.ctorInfo cv nP nF T :: rest) :
    blockSplitCtors l = (blockSplitRecs l).map fun rs => ([], rs) := by
  cases l with
  | nil => rfl
  | cons c rest => cases c <;> first | rfl | exact absurd rfl (h _ _ _ _ _)

theorem blockSplitRecs_of_recs : ∀ {l : List ConstantInfo},
    (∀ c ∈ l, ∃ cv mI rP isK rules, c = ConstantInfo.recInfo cv mI rP isK rules) →
    ∃ rs, blockSplitRecs l = some rs
  | [], _ => ⟨[], rfl⟩
  | c :: l, h => by
    obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := h c List.mem_cons_self
    obtain ⟨rs, hrs⟩ := blockSplitRecs_of_recs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    exact ⟨_, by show (blockSplitRecs l).map _ = _; rw [hrs]; rfl⟩

/-- The translated records of a block's recursors are recursor records. -/
theorem blockConstAt_recInfo (D : Spec.InductDecl) (k d : Nat) :
    ∃ cv mI rP isK rules, blockConstAt k (Spec.Block.recInfo D false d) =
      ConstantInfo.recInfo cv mI rP isK rules :=
  ⟨_, _, _, _, _, rfl⟩

/-- **con-leche's split of a translated block**: the formers' and the constructors' data as
translated, and some recursors. -/
theorem blockSplit_translated (D : Spec.InductDecl) (k : Nat) :
    ∃ rs, blockSplit ((Spec.Block.blockInfos D false).map (blockConstAt k)) =
      some ((D.types.take D.norig).map (fun t => constValAt k t.name D.uvars t.type),
        (D.ctors.filter (·.1 < D.norig)).map (fun p =>
          (constValAt k p.2.name D.uvars (D.ctorType p.1 p.2), D.nparams, p.2.fields.length)),
        rs) := by
  let A := D.types.take D.norig
  let B := D.ctors.filter (·.1 < D.norig)
  let C := List.range D.ntypes
  let Bd := B.map fun p => (constValAt k p.2.name D.uvars (D.ctorType p.1 p.2), D.nparams,
    p.2.fields.length, name (D.typeName p.1))
  let R := (C.map (Spec.Block.recInfo D false)).map (blockConstAt k)
  have hA : (A.map (Spec.Block.typeInfo D false)).map (blockConstAt k) =
      (A.map fun t => constValAt k t.name D.uvars t.type).map
        fun cv => ConstantInfo.indInfo cv {} := by
    simp only [List.map_map]; rfl
  have hB : (B.map fun p => Spec.Block.ctorInfo D false p.1 p.2).map (blockConstAt k) =
      Bd.map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    simp only [Bd, List.map_map]; rfl
  have hC : ∀ c ∈ R, ∃ cv mI rP isK rules, c = ConstantInfo.recInfo cv mI rP isK rules := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc'
    exact blockConstAt_recInfo D k d
  obtain ⟨rs, hrs⟩ := blockSplitRecs_of_recs hC
  refine ⟨rs, ?_⟩
  show blockSplit ((A.map (Spec.Block.typeInfo D false) ++
    (B.map fun p => Spec.Block.ctorInfo D false p.1 p.2) ++
    C.map (Spec.Block.recInfo D false)).map (blockConstAt k)) = _
  rw [List.map_append, List.map_append, List.append_assoc, hA, blockSplit_formers, hB]
  have hhead : ∀ cv caps rest, (Bd.map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2.1 c.2.2.2) ++
      R ≠ ConstantInfo.indInfo cv caps :: rest := by
    intro cv caps rest he
    cases hb : B with
    | cons p B' => simp only [Bd, hb, List.map_cons, List.cons_append] at he; cases he
    | nil =>
      simp only [Bd, hb, List.map_nil, List.nil_append] at he
      have hm : ConstantInfo.indInfo cv caps ∈ R := by rw [he]; exact List.mem_cons_self
      obtain ⟨cv', mI, rP, isK, rules, hr⟩ := hC _ hm
      cases hr
  rw [blockSplit_of_head hhead, blockSplitCtors_ctors]
  have hhead' : ∀ cv nP nF T rest, R ≠ ConstantInfo.ctorInfo cv nP nF T :: rest := by
    intro cv nP nF T rest he
    have hm : ConstantInfo.ctorInfo cv nP nF T ∈ R := by rw [he]; exact List.mem_cons_self
    obtain ⟨cv', mI, rP, isK, rules, hr⟩ := hC _ hm
    cases hr
  rw [blockSplitCtors_of_head hhead', hrs]
  simp only [Bd, Option.map_some, List.append_nil, List.map_map]
  rfl

/-! ### Translated telescopes, syntactically -/

theorem exprAt_appN (k : Nat) : ∀ (f : Spec.Expr) (as : List Spec.Expr),
    exprAt k (Spec.Expr.appN f as) = Expr.mkAppN (exprAt k f) (as.map (exprAt k))
  | _, [] => rfl
  | f, a :: as => exprAt_appN k (.app f a) as

theorem getAppFn_mkAppN_of : ∀ (as : List Expr) (f : Expr),
    (Expr.mkAppN f as).getAppFn = f.getAppFn
  | [], _ => rfl
  | a :: as, f => getAppFn_mkAppN_of as (.app f a)

theorem mkAppN_const_ne_forallE (n : ConLeche.Name) (ls : List Level) (as : List Expr)
    (A B : Expr) : Expr.mkAppN (.const n ls) as ≠ .forallE A B := by
  have key : ∀ (as : List Expr) (f : Expr), (∀ A B, f ≠ .forallE A B) →
      ∀ A B, Expr.mkAppN f as ≠ .forallE A B := by
    intro as
    induction as with
    | nil => intro f hf; exact hf
    | cons a as ih => intro f _; exact ih (.app f a) (fun _ _ h => by cases h)
  exact key as (.const n ls) (fun _ _ h => by cases h) A B

theorem stripPis_succ_of_ne {e : Expr} (h : ∀ A B, e ≠ .forallE A B) (m : Nat) :
    e.stripPis (m + 1) = none := by
  cases e with
  | forallE A B => exact absurd rfl (h A B)
  | _ => rfl

theorem stripPis_exprAt_forallTel (k : Nat) (B : Spec.Expr) :
    ∀ (Δ : List Spec.Expr) (m : Nat), m ≤ Δ.length →
      ∃ bs, (exprAt k (Spec.Expr.forallTel Δ B)).stripPis m =
        some (bs, exprAt k (Spec.Expr.forallTel (Δ.drop m) B))
  | _, 0, _ => ⟨[], rfl⟩
  | [], m + 1, h => absurd h (by simp)
  | A :: Δ, m + 1, h => by
    obtain ⟨bs, hbs⟩ := stripPis_exprAt_forallTel k B Δ m (by simpa using h)
    refine ⟨exprAt k A :: bs, ?_⟩
    show ((exprAt k (Spec.Expr.forallTel Δ B)).stripPis m).map _ = _
    rw [hbs]
    rfl

theorem stripPis_exprAt_forallTel_gt (k : Nat) {B : Spec.Expr}
    (hB : ∀ m, (exprAt k B).stripPis (m + 1) = none) :
    ∀ (Δ : List Spec.Expr) (m : Nat), Δ.length < m →
      (exprAt k (Spec.Expr.forallTel Δ B)).stripPis m = none
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | [], m + 1, _ => hB m
  | A :: Δ, m + 1, h => by
    show ((exprAt k (Spec.Expr.forallTel Δ B)).stripPis m).map _ = none
    rw [stripPis_exprAt_forallTel_gt k hB Δ m (by simp at h; omega)]
    rfl

theorem piBinders_exprAt_forallTel_sort (k : Nat) (l : VLevel) :
    ∀ Γ : List Spec.Expr, (exprAt k (Spec.Expr.forallTel Γ (.sort l))).piBinders =
      (Γ.map (exprAt k), .sort (levelAt k l))
  | [] => rfl
  | A :: Γ => by
    show Expr.piBinders (.forallE (exprAt k A) (exprAt k (Spec.Expr.forallTel Γ (.sort l)))) = _
    simp only [Expr.piBinders, piBinders_exprAt_forallTel_sort k l Γ, List.map_cons]

/-! ### The reader's counts and groups at a translated block -/

theorem blockCounts_translated {nPd K nC nR : Nat} {cvT : ConstantVal}
    {r : Option (ConLeche.Name × Nat × Nat)} {c : Nat × Nat} {k : Nat} {Γ : List Spec.Expr}
    {l : VLevel} (hty : cvT.type = exprAt k (Spec.Expr.forallTel Γ (.sort l)))
    (h : blockCounts nPd K nC nR cvT r = .ok c) : c.2 = Γ.length - nPd := by
  unfold blockCounts at h
  rw [hty, piBinders_exprAt_forallTel_sort] at h
  simp only [List.length_map] at h
  split at h
  · cases h; rfl
  · cases h

theorem blockMemberCounts_getD {nPd K nC : Nat} {names : List ConLeche.Name}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)} :
    ∀ (cvTs : List ConstantVal) (m : Nat) (nIdxs : List Nat),
      blockMemberCounts nPd K nC names rs m cvTs = .ok nIdxs →
      ∀ j cvT, cvTs[j]? = some cvT →
        ∃ r c, blockCounts nPd K nC rs.length cvT r = .ok c ∧ c.2 = nIdxs.getD j 0
  | [], _, _, _, j, cvT, hj => by simp at hj
  | cvT :: ts, m, nIdxs, h, j, cvT', hj => by
    unfold blockMemberCounts at h
    dsimp only at h
    split at h
    · next c hc =>
      cases hrest : blockMemberCounts nPd K nC names rs (m + 1) ts with
      | error e => rw [hrest] at h; cases h
      | ok ns =>
        rw [hrest] at h
        cases h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact ⟨_, c, hc, rfl⟩
        | succ j =>
          obtain ⟨r, c', h1, h2⟩ := blockMemberCounts_getD ts (m + 1) ns hrest j cvT'
            (by simpa using hj)
          exact ⟨r, c', h1, by rw [h2]; rfl⟩
    · cases h

/-- The translated level arguments of a block's constants are its level parameters. -/
theorem levels_params_translated (k U : Nat) :
    (VLevel.params U).map (levelAt k) = (paramNamesAt k U).map Level.param := by
  simp only [VLevel.params, paramNamesAt, List.map_map]
  exact List.map_congr_left fun i _ => rfl

/-- The names con-leche reads off a translated block's formers. -/
theorem names_getElem {D : Spec.InductDecl} {d : Nat} (hd : d < D.norig) {t : Spec.InductiveType}
    (ht : D.types[d]? = some t) :
    ((D.types.take D.norig).map fun t => name t.name)[d]? = some (name t.name) := by
  rw [List.getElem?_map, List.getElem?_take_of_lt hd, ht]
  rfl

theorem eq_of_getElem?_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} {x : α} (hi : xs[i]? = some x) (hj : xs[j]? = some x) : i = j := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hj⟩ := List.getElem?_eq_some_iff.mp hj
  have h1 := List.Nodup.idxOf_getElem hnd i hi'
  have h2 := List.Nodup.idxOf_getElem hnd j hj'
  rw [hj] at h2
  omega

/-- **The member a translated constructor names** (`ctorMember?`): none, or the type former it
constructs. -/
theorem ctorMember?_translated {D : Spec.InductDecl} {k : Nat} {names lps : List ConLeche.Name}
    (hnames : names = (D.types.take D.norig).map fun t => name t.name) (hnd : names.Nodup)
    {d : Nat} (hd : d < D.norig) {c : Spec.Constructor} {m : Nat}
    (h : ctorMember? names lps D.nparams
      (constValAt k c.name D.uvars (D.ctorType d c), c.fields.length) = some m) : m = d := by
  obtain ⟨t, ht⟩ := exists_type_of_lt_norig hd
  unfold ctorMember? at h
  dsimp only [constValAt] at h
  have hct : D.ctorType d c = Spec.Expr.forallTel (c.params ++ c.fields.map (·.dom))
      (Spec.Expr.appN (.const (D.typeName d) (VLevel.params D.uvars))
        (Spec.Expr.bvarsFrom c.fields.length D.nparams ++ c.ret)) := rfl
  rw [hct] at h
  generalize hB : Spec.Expr.appN (.const (D.typeName d) (VLevel.params D.uvars))
      (Spec.Expr.bvarsFrom c.fields.length D.nparams ++ c.ret) = B at h
  generalize hΔ : c.params ++ c.fields.map (·.dom) = Δ at h
  have hBe : exprAt k B = Expr.mkAppN (.const (name (D.typeName d))
      ((VLevel.params D.uvars).map (levelAt k)))
      ((Spec.Expr.bvarsFrom c.fields.length D.nparams ++ c.ret).map (exprAt k)) := by
    rw [← hB, exprAt_appN]; rfl
  have hBs : ∀ m, (exprAt k B).stripPis (m + 1) = none := fun m => by
    rw [hBe]; exact stripPis_succ_of_ne (mkAppN_const_ne_forallE _ _ _) m
  by_cases hle : D.nparams + c.fields.length ≤ Δ.length
  · obtain ⟨bs, hbs⟩ := stripPis_exprAt_forallTel k B Δ _ hle
    rw [hbs] at h
    dsimp only at h
    cases hdrop : Δ.drop (D.nparams + c.fields.length) with
    | cons A Δ' =>
      rw [hdrop] at h
      simp [Spec.Expr.forallTel, exprAt, Expr.getAppFn, memberIdxAt?] at h
    | nil =>
      rw [hdrop] at h
      have hfn : (exprAt k (Spec.Expr.forallTel [] B)).getAppFn = .const (name (D.typeName d))
          ((VLevel.params D.uvars).map (levelAt k)) := by
        show (exprAt k B).getAppFn = _
        rw [hBe, getAppFn_mkAppN_of]; rfl
      rw [hfn] at h
      simp only [memberIdxAt?] at h
      split at h
      · obtain ⟨hm, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
        have hm' : names[m]? = some (name (D.typeName d)) := by
          rw [List.getElem?_eq_getElem hm]
          simpa using hp
        have hd' : names[d]? = some (name (D.typeName d)) := by
          rw [hnames, typeName_of ht]; exact names_getElem hd ht
        exact eq_of_getElem?_nodup hnd hm' hd'
      · cases h
  · rw [stripPis_exprAt_forallTel_gt k hBs Δ _ (by omega)] at h
    cases h

/-- **A translated constructor names its own type former**, where its parameters are the
block's. -/
theorem ctorMember?_translated_self {D : Spec.InductDecl} {k : Nat} {names : List ConLeche.Name}
    (hnames : names = (D.types.take D.norig).map fun t => name t.name) (hnd : names.Nodup)
    {d : Nat} (hd : d < D.norig) {c : Spec.Constructor} (hps : c.params.length = D.nparams) :
    ctorMember? names (paramNamesAt k D.uvars) D.nparams
      (constValAt k c.name D.uvars (D.ctorType d c), c.fields.length) = some d := by
  obtain ⟨t, ht⟩ := exists_type_of_lt_norig hd
  unfold ctorMember?
  dsimp only [constValAt]
  have hct : D.ctorType d c = Spec.Expr.forallTel (c.params ++ c.fields.map (·.dom))
      (Spec.Expr.appN (.const (D.typeName d) (VLevel.params D.uvars))
        (Spec.Expr.bvarsFrom c.fields.length D.nparams ++ c.ret)) := rfl
  rw [hct]
  obtain ⟨bs, hbs⟩ := stripPis_exprAt_forallTel k (Spec.Expr.appN (.const (D.typeName d)
    (VLevel.params D.uvars)) (Spec.Expr.bvarsFrom c.fields.length D.nparams ++ c.ret))
    (c.params ++ c.fields.map (·.dom)) (D.nparams + c.fields.length) (by simp [hps])
  rw [hbs]
  dsimp only
  rw [List.drop_eq_nil_of_le (by simp [hps])]
  show memberIdxAt? names ((paramNamesAt k D.uvars).map Level.param)
    (exprAt k (Spec.Expr.appN _ _)).getAppFn = _
  rw [exprAt_appN, getAppFn_mkAppN_of]
  show memberIdxAt? names ((paramNamesAt k D.uvars).map Level.param)
    (.const (name (D.typeName d)) ((VLevel.params D.uvars).map (levelAt k))) = _
  rw [levels_params_translated]
  simp only [memberIdxAt?, beq_self_eq_true, ↓reduceIte]
  rw [List.findIdx?_eq_some_iff_getElem]
  have hd' : names[d]? = some (name (D.typeName d)) := by
    rw [hnames, typeName_of ht]; exact names_getElem hd ht
  obtain ⟨hdl, hdv⟩ := List.getElem?_eq_some_iff.mp hd'
  refine ⟨hdl, by simp [hdv], fun i hi hpi => ?_⟩
  have hi' : names[i]? = some (name (D.typeName d)) := by
    rw [List.getElem?_eq_getElem (Nat.lt_trans hi hdl)]
    simpa using hpi
  have := eq_of_getElem?_nodup hnd hi' hd'
  omega

/-! ### The tables of a read block -/

/-- **A structure-like member's table**, among a block's tables: read off its constructor's type,
found under its name where no other member has it. -/
theorem blockTables_find (b : BlockShape) {c : ConstantVal × Nat} :
    ∀ (l : List MemberShape) (i j : Nat) (ms : MemberShape) (Q : List ProjTable),
      blockTables b (projMembersFrom b i l) = some Q → l[j]? = some ms →
      b.projAllowed (i + j) = true → ms.structCtor? = some c →
      (∀ j' ms', l[j']? = some ms' → ms'.declared.name = ms.declared.name → j' = j) →
      ∃ bodies, structProjBodies ms.declared.name b.nP c.2 c.1.type = some bodies ∧
        Q.find? (·.structName == ms.declared.name) =
          some ⟨ms.declared.name, b.lps, b.nP, c.1.name, c.2, bodies⟩
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | m :: l, i, j, ms, Q, hQ, hj, hpa, hsc, hnd => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rw [Nat.add_zero] at hpa
      unfold projMembersFrom at hQ
      simp only [hpa, ↓reduceIte] at hQ
      obtain ⟨bodies, Qr, hb, -, rfl⟩ := blockTables_cons_some hsc hQ
      exact ⟨bodies, hb, by simp⟩
    | succ j =>
      have hj' : l[j]? = some ms := by simpa using hj
      have hpa' : b.projAllowed (i + 1 + j) = true := by
        rwa [show i + 1 + j = i + (j + 1) by omega]
      have hnd' : ∀ j' ms', l[j']? = some ms' → ms'.declared.name = ms.declared.name → j' = j :=
        fun j' ms' h1 h2 => by
          have := hnd (j' + 1) ms' (by simpa using h1) h2
          omega
      have hne : m.declared.name ≠ ms.declared.name := fun h => by
        have := hnd 0 m rfl h
        omega
      unfold projMembersFrom at hQ
      split at hQ
      · cases hmc : m.structCtor? with
        | none =>
          rw [blockTables_cons_none hmc] at hQ
          exact blockTables_find b l (i + 1) j ms Q hQ hj' hpa' hsc hnd'
        | some c' =>
          obtain ⟨bodies', Qr, -, hQr, rfl⟩ := blockTables_cons_some hmc hQ
          obtain ⟨bodies, hb, hf⟩ := blockTables_find b l (i + 1) j ms Qr hQr hj' hpa' hsc hnd'
          refine ⟨bodies, hb, ?_⟩
          rw [List.find?_cons_of_neg (by simpa using hne)]
          exact hf
      · exact blockTables_find b l (i + 1) j ms Q hQ hj' hpa' hsc hnd'

/-- The flags of a block whose first record is a type former without declared flags. -/
theorem blockFlagsOf_indInfo (cv : ConstantVal) (rest : List ConstantInfo) :
    blockFlagsOf (ConstantInfo.indInfo cv {} :: rest) = none := rfl

/-- **A structure-like type former of a translated block, as con-leche reads it**: its member, at
the block's parameter count and level parameters, with its one constructor and no index, allowed
projections and alone under its name. -/
theorem translated_member {D : Spec.InductDecl} {k : Nat} {b : BlockShape}
    (hrd : readBlock D.nparams ((Spec.Block.blockInfos D false).map (blockConstAt k)) = .ok b)
    (hnd : ((D.types.take D.norig).map fun t => name t.name).Nodup)
    {j : Nat} (hj : j < D.norig) {t : Spec.InductiveType} (ht : D.types[j]? = some t)
    {c : Spec.Constructor} (hc : t.ctors = [c]) {Γ : List Spec.Expr} {l : VLevel}
    (hty : t.type = Spec.Expr.forallTel Γ (.sort l)) (hΓ : Γ.length = D.nparams)
    (hps : c.params.length = D.nparams) :
    b.nP = D.nparams ∧ b.lps = paramNamesAt k D.uvars ∧
    ∃ ms, b.members[j]? = some ms ∧ ms.declared = constValAt k t.name D.uvars t.type ∧
      ms.structCtor? = some (constValAt k c.name D.uvars (D.ctorType j c), c.fields.length) ∧
      b.projAllowed j = true ∧
      (∀ j' ms', b.members[j']? = some ms' → ms'.declared.name = ms.declared.name → j' = j) := by
  obtain ⟨rs, hsp⟩ := blockSplit_translated D k
  obtain ⟨hnP, -, -, hlpsM, -, -, -, cvTs, cs, rs', nIdxs, hsp', hk, -, hnl, hmc, -, hmem, -⟩ :=
    readBlock_inv hrd
  rw [hsp] at hsp'
  simp only [Option.some.injEq, Prod.mk.injEq] at hsp'
  obtain ⟨rfl, rfl, rfl⟩ := hsp'
  set cvTs := (D.types.take D.norig).map (fun t => constValAt k t.name D.uvars t.type) with hcvTs
  have hlenT : cvTs.length = D.norig := by
    simp only [hcvTs, List.length_map, List.length_take]
    exact Nat.min_eq_left (norig_le D)
  have hK : b.k = D.norig := by rw [← hk, hlenT]
  set groups := blockGroups b.memberNames b.lps b.nP b.k
    (((D.ctors.filter (·.1 < D.norig)).map (fun p =>
      (constValAt k p.2.name D.uvars (D.ctorType p.1 p.2), D.nparams, p.2.fields.length))).map
      (fun c => (c.1, c.2.2))) with hgroups
  have hlenG : groups.length = b.k := by
    simp only [hgroups, blockGroups]
    split
    · next h => simp only [List.length_singleton]; exact (beq_iff_eq.mp h).symm
    · simp
  -- the members' names and level parameters
  have hcvTj : cvTs[j]? = some (constValAt k t.name D.uvars t.type) := by
    rw [hcvTs, List.getElem?_map, List.getElem?_take_of_lt hj, ht]; rfl
  have hmemNames : b.memberNames = cvTs.map (·.name) := by
    show b.members.map (·.cvT.name) = _
    rw [hmem, List.map_map]
    have h1 : (cvTs.zip nIdxs).length ≤ groups.length := by
      simp only [List.length_zip, hnl, hlenG, ← hk]; omega
    have h2 : cvTs.length ≤ nIdxs.length := by rw [hnl, hk]
    rw [show ((fun ms : MemberShape => ms.cvT.name) ∘ fun a : (ConstantVal × Nat) ×
        List (ConstantVal × Nat) => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : MemberShape)) =
        (fun a : ConstantVal × Nat => a.1.name) ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip h1,
      show (fun a : ConstantVal × Nat => a.1.name) = (fun x : ConstantVal => x.name) ∘ Prod.fst
        from rfl, ← List.map_map, List.map_fst_zip h2]
  have hnames : b.memberNames = (D.types.take D.norig).map fun t => name t.name := by
    rw [hmemNames, hcvTs, List.map_map]; rfl
  have hnd' : b.memberNames.Nodup := by rw [hnames]; exact hnd
  -- member `j`
  have hjK : j < b.k := by rw [hK]; exact hj
  have hnIj : nIdxs[j]? = some (nIdxs.getD j 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hnl]; exact hjK)]; rfl
  have hgj : groups[j]? = some (groups.getD j []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenG]; exact hjK)]; rfl
  have hmj : b.members[j]? = some ⟨constValAt k t.name D.uvars t.type,
      constValAt k t.name D.uvars t.type, nIdxs.getD j 0, groups.getD j []⟩ := by
    rw [hmem, List.getElem?_map]
    have : ((cvTs.zip nIdxs).zip groups)[j]? =
        some ((constValAt k t.name D.uvars t.type, nIdxs.getD j 0), groups.getD j []) := by
      rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]
      exact ⟨⟨hcvTj, hnIj⟩, hgj⟩
    rw [this]; rfl
  have hlps : b.lps = paramNamesAt k D.uvars := by
    rw [← hlpsM _ (List.mem_of_getElem? hmj)]; rfl
  -- its index count
  have hnIdx : nIdxs.getD j 0 = 0 := by
    obtain ⟨r, c', hc', h2⟩ := blockMemberCounts_getD cvTs 0 nIdxs hmc j _ hcvTj
    have := blockCounts_translated (k := k) (Γ := Γ) (l := l) (by rw [← hty]; rfl) hc'
    omega
  -- its constructors
  have hfilt : D.ctors.filter (fun p => p.1 == j) = [(j, c)] := by
    rw [ctors_filter_eq ht, hc]; rfl
  have hgroup : groups.getD j [] =
      [(constValAt k c.name D.uvars (D.ctorType j c), c.fields.length)] := by
    simp only [hgroups, blockGroups, List.map_map]
    split
    · next h1 =>
      have hK1 : D.norig = 1 := by rw [← hK]; exact beq_iff_eq.mp h1
      have hj0 : j = 0 := by omega
      subst hj0
      have : D.ctors.filter (fun p => decide (p.1 < D.norig)) = [(0, c)] := by
        rw [← hfilt]
        refine List.filter_congr fun p _ => ?_
        rw [hK1]
        cases p.1 with
        | zero => rfl
        | succ n => simp
      rw [this]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hK]; exact hj)]
      simp only [Option.map_some, Option.getD_some]
      rw [← List.map_map (g := fun c : ConstantVal × Nat × Nat => (c.1, c.2.2)), List.map_map,
        List.filter_map]
      have : (D.ctors.filter fun p => decide (p.1 < D.norig)).filter
          ((fun c' => ctorMember? b.memberNames b.lps b.nP c' == some j) ∘
            ((fun c : ConstantVal × Nat × Nat => (c.1, c.2.2)) ∘ fun p =>
              (constValAt k p.2.name D.uvars (D.ctorType p.1 p.2), D.nparams, p.2.fields.length))) =
          [(j, c)] := by
        rw [← hfilt, List.filter_filter]
        refine List.filter_congr fun p hp => ?_
        simp only [Function.comp_apply]
        by_cases hpj : p.1 = j
        · have hpm : p ∈ D.ctors.filter (fun p => p.1 == j) :=
            List.mem_filter.mpr ⟨hp, by simpa using hpj⟩
          rw [hfilt, List.mem_singleton] at hpm
          subst hpm
          rw [hnP, hlps, ctorMember?_translated_self hnames hnd' hj hps]
          simp [hj]
        · have hfalse : (p.1 == j) = false := by simpa using hpj
          rw [hfalse]
          by_cases hpo : p.1 < D.norig
          · have hne : (ctorMember? b.memberNames b.lps b.nP
                (constValAt k p.2.name D.uvars (D.ctorType p.1 p.2), p.2.fields.length) ==
                  some j) = false := by
              rw [beq_eq_false_iff_ne]
              intro hm
              rw [hnP] at hm
              exact hpj (ctorMember?_translated hnames hnd' hpo hm).symm
            rw [hne, Bool.false_and]
          · simp [hpo]
      rw [this]; rfl
  -- the member
  refine ⟨hnP, hlps, _, hmj, rfl, ?_, ?_, ?_⟩
  · rw [hnIdx, hgroup]; rfl
  · have hfl : b.flags = none := by
      obtain ⟨b₀, -, rfl⟩ := readBlock_shape hrd
      show blockFlagsOf _ = none
      obtain ⟨t0, ts', htk⟩ : ∃ t0 ts', D.types.take D.norig = t0 :: ts' := by
        cases h : D.types.take D.norig with
        | nil =>
          have := congrArg List.length h
          simp only [List.length_take, List.length_nil] at this
          have := norig_le D
          omega
        | cons t0 ts' => exact ⟨t0, ts', rfl⟩
      simp only [Spec.Block.blockInfos, htk, List.map_cons, List.cons_append, List.map_append]
      exact blockFlagsOf_indInfo _ _
    unfold BlockShape.projAllowed BlockShape.flagsAt
    rw [hfl]
    have hgd : b.members.getD j default = ⟨constValAt k t.name D.uvars t.type,
        constValAt k t.name D.uvars t.type, nIdxs.getD j 0, groups.getD j []⟩ := by
      rw [List.getD_eq_getElem?_getD, hmj]; rfl
    simp only [BlockShape.derivedFlags, hgd, hnIdx, hgroup]
    rfl
  · intro j' ms' hj' hn
    have h1 : (b.members.map (·.declared.name))[j']? = some ms'.declared.name := by
      rw [List.getElem?_map, hj']; rfl
    have h2 : (b.members.map (·.declared.name))[j]? = some ms'.declared.name := by
      rw [List.getElem?_map, hmj, hn]; rfl
    have hndD : (b.members.map (·.declared.name)).Nodup := by
      have : b.members.map (·.declared.name) = b.memberNames := by
        unfold BlockShape.memberNames
        refine List.map_congr_left fun ms hms => ?_
        rw [readBlock_declared hrd ms hms]
      rw [this]; exact hnd'
    exact eq_of_getElem?_nodup hndD h1 h2

/-! ## A structure-like family's table in the accepted environment -/

/-- **The table of a structure-like type former of an admitted block, in the environment
con-leche's check of the translated stream built**: under its name, at the block's level
parameters and parameter count, its constructor and field count, the bodies read off the
translated constructor type. -/
theorem accepted_table {pins : List NatOpPinSet} {maxNatSize : Nat} {ds : List Spec.Check.Decl}
    {env : Env} (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok env)
    {D : Spec.InductDecl} (hd : Spec.Check.Decl.inductDecl false D ∈ ds)
    (hnd : ((D.types.take D.norig).map fun t => name t.name).Nodup)
    {j : Nat} (hj : j < D.norig) {t : Spec.InductiveType} (ht : D.types[j]? = some t)
    {c : Spec.Constructor} (hc : t.ctors = [c]) {Γ : List Spec.Expr} {l : VLevel}
    (hty : t.type = Spec.Expr.forallTel Γ (.sort l)) (hΓ : Γ.length = D.nparams)
    (hps : c.params.length = D.nparams) :
    ∃ bodies, env.findTable? (name t.name) = some ⟨name t.name,
        paramNamesAt (blockShift D) D.uvars, D.nparams, name c.name, c.fields.length, bodies⟩ ∧
      structProjBodies (name t.name) D.nparams c.fields.length
        (exprAt (blockShift D) (D.ctorType j c)) = some bodies := by
  obtain ⟨henv, hndE, hbr, htab, -⟩ := accepted_facts h
  set k := blockShift D
  set blk := (Spec.Block.blockInfos D false).map (blockConstAt k) with hblk
  have he : Declaration.indDecl blk D.nparams ∈ (decls ds).toList := by
    simp only [decls, List.toList_toArray]
    exact List.mem_flatMap.mpr ⟨_, hd, List.mem_singleton_self _⟩
  obtain ⟨b, hrd, -, -⟩ := hbr _ he blk D.nparams rfl
  obtain ⟨Q, hQ⟩ := htab _ he blk D.nparams rfl b hrd
  obtain ⟨hbnP, hblps, ms, hmsj, hdecl, hsc, hpa, huniq⟩ :=
    translated_member hrd hnd hj ht hc hty hΓ hps
  obtain ⟨bodies, hb, hf⟩ := blockTables_find b b.members 0 j ms Q hQ hmsj
    (by rw [Nat.zero_add]; exact hpa) hsc huniq
  rw [hdecl, hbnP, hblps] at hf
  rw [hdecl, hbnP] at hb
  refine ⟨bodies, ?_, hb⟩
  -- the table lookup is the block's
  have htm : t ∈ D.types.take D.norig :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact ht)
  have hc0 : ConstantInfo.indInfo (constValAt k t.name D.uvars t.type) {} ∈ blk := by
    rw [hblk]
    refine List.mem_map.mpr ⟨Spec.Block.typeInfo D false t, ?_, rfl⟩
    simp only [Spec.Block.blockInfos, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨t, htm, rfl⟩)
  obtain ⟨ci, hci, hst⟩ := blockRecords_stored (hbr _ he blk D.nparams rfl) _ hc0
  have hn : name t.name ∈ (declConstants (.indDecl blk D.nparams)).map (·.name) :=
    List.mem_map.mpr ⟨ci, hci, by show ci.toConstantVal.name = _; rw [hst.1]; rfl⟩
  rw [henv] at hndE ⊢
  rw [ConLeche.Model.Modular.streamEnv_findTable? hndE he hn]
  simp only [declTables, hrd, hQ, Option.getD_some]
  exact hf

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

/-! ## The law for con-leche's model -/

/-- **A field read at a fit of a structure-like constructor**, in con-leche's model of an accepted
check: where the family's declared sort is not always zero or the constructed value is not the
point, the read is the field (`field_of_table`, at the table of the translated block). -/
theorem read_at_fit {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E)
    {tn ctorNm : Lean.Name} {indU nP nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {Γ Δ : List Spec.Expr} {l : VLevel} {B : Spec.Expr}
    (h1 : (admitted ds).1.lookup tn = some (.inductInfo tn indU (Spec.Expr.forallTel Γ (.sort l))
      nP 0 nN allNms [ctorNm] isRec isRefl uInd))
    (h2 : (admitted ds).1.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Spec.Expr.forallTel Δ B) tn 0 nP nF uCtor))
    (hΓ : Γ.length = nP + 0) (hΔ : Δ.length = nP + nF)
    {ns : List Nat} (hns : ns.length = ctorU) {args : List V}
    (hfit : FitsS (teleS (toSModel m.M) ns Δ []) args) {i : Nat} (hi : i < nF)
    (hg : ¬ l ≈ VLevel.zero ∨ appList (m.M (name ctorNm) ns) args ≠ pt) :
    field (i + 1) (appList (m.M (name ctorNm) ns) args) = args.getD (nP + i) empty := by
  obtain ⟨-, -, -, -, hrec⟩ := accepted_facts h
  have hrec' : RecordsStored (· ∈ constantsOf (ds.flatMap decl)) E := by
    simpa [decls] using hrec
  obtain ⟨D, j, t, c, hd, hj, ht, hc, rfl, rfl, hty, rfl, rfl, rfl, -, rfl, hct, hps, hret, hnd⟩ :=
    admitted_struct hcheck h1 h2
  set k := blockShift D with hk
  set U := D.uvars with hU
  -- the table
  obtain ⟨bodies, htbl, hb⟩ := accepted_table h hd hnd hj ht hc hty
    (by rw [hΓ, Nat.add_zero]) hps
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
  -- the law at the table
  have hlaw : (∃ cvT caps s, E.find? (name t.name) = some (.indInfo cvT caps) ∧
        formerResSort cvT.type = some s ∧ s.isAlwaysZero = false) ∨
      appList (m.M (name c.name) ns) (ts ++ fs) ≠ pt →
      field (i + 1) (appList (m.M (name c.name) ns) (ts ++ fs)) = fs.getD i empty := by
    intro hg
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
      (by rw [hlvns]; exact hspC) (by rw [hlvns]; exact hg) i hi
    rw [hlvns] at this
    exact this
  -- the reading of the projection
  show field (i + 1) (appList (m.M (name c.name) ns) args) = args.getD (D.nparams + i) empty
  have hget : args.getD (D.nparams + i) empty = fs.getD i empty := by
    rw [hargs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show D.nparams + i - ts.length = i by omega, ← List.getD_eq_getElem?_getD]
  rw [hget, hargs]
  apply hlaw
  rcases hg with hl0 | hx
  · -- the declared sort is not always zero, and so neither is the stored one
    left
    obtain ⟨⟨cvT, capsT, hfT, -⟩, -⟩ := (m.laws.tower_ok φ).table _ _ htbl
    obtain ⟨ci0, hf0, hst0, -⟩ := hrec' _ (blockConstAt_mem hd (typeInfo_mem_blockInfos hj ht))
    have hcv : cvT = constValAt k t.name U t.type := by
      have : ci0 = .indInfo cvT capsT := by
        have h0 : E.find? (name t.name) = some ci0 := hf0
        rw [hfT] at h0
        exact (Option.some.inj h0).symm
      subst this
      exact hst0.1
    refine ⟨cvT, capsT, levelAt k l, hfT, ?_, isAlwaysZero_levelAt k hl0⟩
    rw [hcv]
    show formerResSort (exprAt k t.type) = _
    rw [hty]
    unfold formerResSort
    rw [piResult_exprAt_forallTel_sort]
  · right
    rwa [hargs] at hx

/-- **The constructor-field law of con-leche's model, at its structure-like families**: for a
stream the specification admits and con-leche's verified check accepts as translated, the reading
of an environment model of the check's environment by the specification (`toSModel`) has the
constructor-field law at every family without indices: where the structure's sort at the use is
never `Prop` its declared sort is not always zero; where the field's sort is `Prop` its domain at
the fit is a proposition, and a constructed point has the point for its field. -/
theorem fieldLawAt_of_model {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) :
    FieldLawAt (toSModel m.M) pg (admitted ds).1 false := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor Γ Δ l B h1 h2 hΓ hΔ hix
    ls hls us args hfit i hi structLvl fieldLvl hlink hdom hguard
  have hns : (ls.map (VLevel.eval us)).length = ctorU := by rw [List.length_map]; exact hls
  generalize ls.map (VLevel.eval us) = ns at hns hfit hdom ⊢
  have hnI : nI = 0 := by simpa using hix
  subst hnI
  show field (i + 1) (appList (m.M (name ctorNm) ns) args) = args.getD (nP + i) empty
  rcases hguard with hnp | hzero
  · exact read_at_fit hcheck h m h1 h2 hΓ hΔ hns hfit hi (.inl (not_equiv_zero_of_use hnp hlink))
  · rw [univ_eval_of_equiv_zero hzero] at hdom
    by_cases hx : appList (m.M (name ctorNm) ns) args = pt
    · rw [hx, field_pt]
      have hmemF := fitsS_teleS_getD (toSModel m.M) ns Δ [] args hfit (nP + i)
        (by rw [hΔ]; omega)
      rw [List.append_nil] at hmemF
      exact (eq_pt_of_mem_univZero hdom hmemF).symm
    · exact read_at_fit hcheck h m h1 h2 hΓ hΔ hns hfit hi (.inr hx)

/-- **The non-point field law of con-leche's model, at its structure-like families**: a read that is
not the point comes from a constructed value that is not the point, where the table's ι law makes
it the field. -/
theorem nonPointFieldLawAt_of_model {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) :
    NonPointFieldLawAt (toSModel m.M) (admitted ds).1 false := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor Γ Δ l B h1 h2 hΓ hΔ hix
    ls hls us args hfit i hi hne
  have hns : (ls.map (VLevel.eval us)).length = ctorU := by rw [List.length_map]; exact hls
  generalize ls.map (VLevel.eval us) = ns at hns hfit hne ⊢
  have hnI : nI = 0 := by simpa using hix
  subst hnI
  exact read_at_fit hcheck h m h1 h2 hΓ hΔ hns hfit hi (.inr fun hx => hne (by
    show field (i + 1) (appList (m.M (name ctorNm) ns) args) = pt
    rw [hx, field_pt]))

/-! ## The projection typing law for con-leche's model -/

/-- **A member of a structure-like family gives the parameters' application clauses** in
con-leche's model: the stored former is a member of its declared type, a product over a literal
telescope ending in a sort (`spineOk_of_mem_appList`). -/
theorem spineOk_of_former {E : Env} (m : EnvModel V E) {k U : Nat} {t : Spec.InductiveType}
    {capsT : IndCaps}
    (hfT : E.find? (name t.name) = some (.indInfo (constValAt k t.name U t.type) capsT))
    {Γ : List Spec.Expr} {l : VLevel} (hty : t.type = Spec.Expr.forallTel Γ (.sort l))
    {ns : List Nat} (hns : ns.length = U) {ps : List V} {x : V} (hps : ps.length = Γ.length)
    (hx : x ∈ˢ appList (m.M (name t.name) ns) ps) : SpineOk (m.M (name t.name) ns) ps := by
  obtain ⟨hWDT, hmemT⟩ := m.const_ty _ _ hfT ns (by
    show ns.length = (paramNamesAt k U).length
    rw [paramNamesAt_length]; exact hns)
  have hsT : ((exprAt k t.type).stripPis Γ.length).isSome = true := by
    obtain ⟨bs, hbs⟩ := stripPis_exprAt_forallTel k (.sort l) Γ Γ.length (Nat.le_refl _)
    rw [hty, hbs]; rfl
  have hmemT' : m.M (name t.name) ns ∈ˢ eval m.M (assignAt k U ns) σ₀ ρ₀ (exprAt k t.type) :=
    hmemT
  rw [eval_piTele Γ.length ρ₀ hsT] at hmemT'
  exact spineOk_of_mem_appList _ hmemT' (teleTy_of_WD Γ.length hsT hWDT.1) (by omega) hx


/-- **The projection typing law of con-leche's model, at its structure-like families**: for a
stream the specification admits and con-leche's verified check accepts as translated, a member of a
family without indices projects into its field's domain at the parameters and the earlier
projections, wherever the structure's sort at the use is never `Prop` or the member is not the
point: the table's typing law (`typing_of_table`), at the parameters' fit that the membership
itself gives (`spineOk_of_mem_appList`, the family at the parameters being a type). -/
theorem projTypeLawAt_of_model {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) :
    ProjTypeLawAt (toSModel m.M) pg (admitted ds).1 false := by
  obtain ⟨-, -, -, -, hrec⟩ := accepted_facts h
  have hrec' : RecordsStored (· ∈ constantsOf (ds.flatMap decl)) E := by
    simpa [decls] using hrec
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor Γ Δ l B h1 h2 hΓ hΔ hix
    ls hls us ps is x hps his hS hx i hi hguard
  have hnI : nI = 0 := by simpa using hix
  subst hnI
  obtain rfl : is = [] := List.eq_nil_of_length_eq_zero his
  rw [List.append_nil] at hS hx
  -- the family at the parameters is a type, so not the point
  have hne : appList ((toSModel m.M).const tn (ls.map (VLevel.eval us))) ps ≠ pt :=
    (IsTy_of_mem_univ hS).ne_pt
  -- the guard at the use: where the structure's sort there is never `Prop`, its declared sort
  -- is not always zero
  have hguard' : ¬ l ≈ VLevel.zero ∨ x ≠ pt :=
    hguard.imp (fun hnp => not_equiv_zero_of_use hnp (VLevel.equiv_def.mpr fun _ => rfl)) id
  have hns : (ls.map (VLevel.eval us)).length = ctorU := by rw [List.length_map]; exact hls
  generalize ls.map (VLevel.eval us) = ns at hns hx hne ⊢
  obtain ⟨D, j, t, c, hd, hj, ht, hc, rfl, rfl, hty, rfl, rfl, rfl, -, rfl, hct, hps', -, hnd⟩ :=
    admitted_struct hcheck h1 h2
  set k := blockShift D with hk
  set U := D.uvars with hU
  -- the table
  obtain ⟨bodies, htbl, hb⟩ := accepted_table h hd hnd hj ht hc hty
    (by rw [hΓ, Nat.add_zero]) hps'
  -- the stored constructor's type is closed
  obtain ⟨ci, hfC, hst, -⟩ := hrec' _ (blockConstAt_mem hd (ctorInfo_mem_blockInfos hj ht hc))
  obtain ⟨nF', T', rfl⟩ := hst.2.2.2 _ _ _ _ rfl
  have hcl : (exprAt k (D.ctorType j c)).looseBVarsBounded 0 = true :=
    (m.wf.consts _ (Env.find?_mem hfC)).2.2.2.1
  set φ := assignAt k U ns with hφ
  set us' := (paramNamesAt k U).map Level.param with hus'
  have hlvns : lv φ us' = ns := lv_assignAt hns
  have hsubst : Level.substFn φ (paramNamesAt k U) us' = φ := substFn_params φ _
  -- the stored former, a member of its type
  obtain ⟨⟨cvT, capsT, hfT, -⟩, -⟩ := (m.laws.tower_ok φ).table _ _ htbl
  obtain ⟨ci0, hf0, hst0, -⟩ := hrec' _ (blockConstAt_mem hd (typeInfo_mem_blockInfos hj ht))
  obtain rfl : cvT = constValAt k t.name U t.type := by
    have : ci0 = .indInfo cvT capsT := by
      have h0 : E.find? (name t.name) = some ci0 := hf0
      rw [hfT] at h0
      exact (Option.some.inj h0).symm
    subst this
    exact hst0.1
  -- the parameters meet the application clauses of the former's telescope
  have hsp : SpineOk (m.M (name t.name) ns) ps := spineOk_of_former m hfT hty hns (by omega) hx
  -- the table's typing law, at the field's domain
  have hmem : field (i + 1) x ∈ˢ eval m.M (Level.substFn φ (paramNamesAt k U) us') σ₀
      (pushList (ps ++ preFields i x) ρ₀) (piDom (D.nparams + i) (exprAt k (D.ctorType j c))) :=
    typing_of_table m φ htbl hb hcl (us := us') (List.length_map _) hps
      (by rw [hlvns]; exact ⟨hsp, hne⟩) (by rw [hlvns]; exact hx) (by
        rcases hguard' with hl0 | hxp
        · refine .inl ⟨_, capsT, levelAt k l, hfT, ?_, isAlwaysZero_levelAt k hl0⟩
          show formerResSort (exprAt k t.type) = _
          rw [hty]
          unfold formerResSort
          rw [piResult_exprAt_forallTel_sort]
        · exact .inr hxp) hi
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
law (`TowerEtaLaw`), at the parameters' fit that the membership gives (`spineOk_of_former`). -/
theorem etaLaw_of_model {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat} {E : Env}
    (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok E)
    (m : EnvModel V E) :
    EtaLaw (toSModel m.M) (admitted ds).1 := by
  obtain ⟨-, -, -, -, hrec⟩ := accepted_facts h
  have hrec' : RecordsStored (· ∈ constantsOf (ds.flatMap decl)) E := by
    simpa [decls] using hrec
  intro tn ctorNm indU nP nN ctorU nF allNms isRefl uInd uCtor Γ Δ l B h1 h2 hΓ hΔ
    ls hls us ps x hps hty hx
  have hns : (ls.map (VLevel.eval us)).length = indU := by rw [List.length_map]; exact hls
  generalize ls.map (VLevel.eval us) = ns at hns hty hx ⊢
  obtain ⟨D, j, t, c, hd, hj, ht, hc, rfl, rfl, hty', rfl, hUC, rfl, -, rfl, -, hps', -, hnd⟩ :=
    admitted_struct hcheck h1 h2
  set k := blockShift D with hk
  set U := D.uvars with hU
  obtain ⟨bodies, htbl, -⟩ := accepted_table h hd hnd hj ht hc hty'
    (by rw [hΓ]) hps'
  set φ := assignAt k U ns with hφ
  set us' := (paramNamesAt k U).map Level.param with hus'
  have hlvns : lv φ us' = ns := lv_assignAt hns
  -- the stored former, and the table's η law
  obtain ⟨⟨cvT, capsT, hfT, -⟩, heta⟩ := (m.laws.tower_ok φ).table _ _ htbl
  obtain ⟨ci0, hf0, hst0, -⟩ := hrec' _ (blockConstAt_mem hd (typeInfo_mem_blockInfos hj ht))
  obtain rfl : cvT = constValAt k t.name U t.type := by
    have : ci0 = .indInfo cvT capsT := by
      have h0 : E.find? (name t.name) = some ci0 := hf0
      rw [hfT] at h0
      exact (Option.some.inj h0).symm
    subst this
    exact hst0.1
  -- the parameters fit the family, which is no point
  have hsp : SpineOk (m.M (name t.name) ns) ps :=
    spineOk_of_former m hfT hty' hns (by omega) hx
  have hfam : FamFit (m.M (name t.name) ns) ps := ⟨hsp, hty.ne_pt⟩
  have hη := (heta _ capsT hfT us' (List.length_map _)).1 ps x hps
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
(`toSModel`) has the constructor-field law, the projection typing law and the non-point field law
at every family without indices, and the η law. -/
theorem laws_of_accepted {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {pins : List NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk) :
    ∃ model : ConLeche.Name → List Nat → V,
      IsModel V model (· ∈ constantsOf (ds.flatMap decl)) ∧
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
  exact ⟨m.M, isModel_of_envModelS m hrec', fieldLawAt_of_model hcheck h m,
    projTypeLawAt_of_model hcheck h m, nonPointFieldLawAt_of_model hcheck h m,
    etaLaw_of_model hcheck h m⟩

/-- **A stream the specification admits and con-leche accepts has a model in the specification's
set semantics with the field and projection typing laws at its families without indices**, and
its point constructed there: con-leche's model, read by the specification
(`specModel_of_upstream`'s, with `laws_of_accepted`; the point by
`pointConstructedAt_of_admitted`, which holds in every model of the admitted environment). -/
theorem specModel_lawsAt_of_upstream {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
    {pins : List NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk) :
    ∃ M : SModel V, M.Models (admitted ds).1 (admitted ds).2 .safe ∧
      Spec.EnvClosed (admitted ds).1 (admitted ds).2 ∧ FieldLawAt M pg (admitted ds).1 false ∧
      ProjTypeLawAt M pg (admitted ds).1 false ∧ PointConstructedAt M (admitted ds).1 false ∧
      NonPointFieldLawAt M (admitted ds).1 false ∧ EtaLaw M (admitted ds).1 := by
  obtain ⟨model, hIs, hFL, hPT, hNP, hEta⟩ := laws_of_accepted (V := V) hcheck accepted
  obtain ⟨⟨venv, -, hM⟩, hE⟩ := extendS (pg := pg) (fuel := fuel) (rcis := []) (q := false)
    (eqs := fun _ => False) (eqL := []) hIs hhole (fun d hd => hd) (fun _ h => nomatch h)
    (show SpecHolds model (Spec.Check.envOf [] false) (fun _ => False) from SpecHolds.empty model)
    (show Spec.EnvClosed (Spec.Check.envOf [] false) (fun _ => False) from Spec.envClosed_empty)
    Spec.Env.NoUnsafe.empty (fun _ h => nomatch h) hcheck
  exact ⟨toSModel model, hM, hE, hFL, hPT, pointConstructedAt_of_admitted hcheck hM, hNP, hEta⟩

/-- **The whole projection laws** (`ProjLaws`), where no indexed single-constructor family of the
stream has a field (the indexed remainder, a premise; on `Init.Prelude` its indexed
single-constructor families, `Eq` and `HEq`, have none). -/
theorem specModel_laws_of_upstream {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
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
    specModel_lawsAt_of_upstream (V := V) hcheck hhole accepted
  exact ⟨M, hM, hE, ⟨⟨hFL, fieldLawAt_indexed_of_noFields hidx⟩,
    ⟨hPT, projTypeLawAt_indexed_of_noFields hidx⟩,
    ⟨hPC, pointConstructedAt_indexed_of_noFields hidx⟩,
    ⟨hNP, nonPointFieldLawAt_indexed_of_noFields hidx⟩, hEta⟩⟩

/-- **A stream the specification admits and con-leche accepts has a model of the specification
with its extensions**, where no indexed single-constructor family of the stream has a field (the
indexed premise): every judgment over the admitted environment, `let`, literals, projections and
structure eta included, holds in it at all universe values. -/
theorem specModel_of_upstream_ext {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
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
  obtain ⟨M, hM, hE, hL⟩ := specModel_laws_of_upstream (V := V) hcheck hhole hidx accepted
  exact ⟨M, hM, fun H ns => SModel.holds_ext hM hE hL ns H⟩

/-- **No stream the specification admits and con-leche accepts proves `False` with the
extensions on**, where no indexed single-constructor family of the stream has a field, with ω
strongly inaccessible cardinals: every judgment holds in the model (`SModel.no_false_ext`). -/
theorem specConsistent_of_upstream_ext (hω : OmegaInaccessibles.{u}) {pg : Spec.ProjGuardPolicy}
    {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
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
    specModel_laws_of_upstream (V := ZFSet.{u}) hcheck hhole hidx accepted
  rintro ⟨e, H⟩
  exact SModel.no_false_ext hM hE hL H

end Mettapedia.Languages.Lean.ConLecheModel.Upstream.FieldLawConLeche
