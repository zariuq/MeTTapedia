module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.AdmittedBlocks
public import ConLeche.Model.Modular.Valid
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.IsModelRecords
public import ConLeche.Verify.Cached.DeclPushes
public import ConLeche.Verify.Cached.WalkersC
public import ConLeche.Verify.Cached.MainC
public import ConLeche.Verify.Cached.PushChain
public import ConLeche.Verify.Inductives.DirectInv
public import ConLeche.Verify.Inductives.BlockShapeInv
public import ConLeche.Verify.PropWhen

/-!
# Translated blocks, as con-leche reads them

What con-leche's checker computes from a block of the specification that it receives in translation
(`blockConstAt`), for con-leche as pinned at commit `442df7eda`. The projection laws need one result:
a type former with one constructor and no index has a projection table with the bodies that are read
off the translated constructor type.

* **An accepted check** (`accepted_facts`): its environment is the stream's, its names are
  distinct, its records are stored, and every block it read has its tables (`declsRun_tables`:
  the block check computes them before installing them).
* **The split of a block** (`blockSplit_translated`): the records come back as the type formers, the
  constructors with their counts, and the recursors with the position of the major premise.
* **The count of the indices** (`blockCounts_translated`): on the declared type of a type former,
  where it is written as products over a sort, and else on the recursor whose major premise names the
  type former (`recTargetOf_translated`).
* **A member with one constructor and no index** (`translated_member`, `blockTables_find`): it has that
  constructor, no index and projections, alone under its name. In a mutual block, a constructor
  belongs to the member that its result names (`ctorMember?_translated`).
* **The table in the accepted environment** (`accepted_table`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream.FieldLawConLeche

open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open Lean4Lean (VLevel)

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

theorem blockSplitRecs_recs :
    ∀ rs : List (ConstantVal × Nat × Nat × Bool × List ConLeche.RecRule),
      blockSplitRecs (rs.map fun r =>
        ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) = some rs
  | [] => rfl
  | r :: rs => by
    rw [List.map_cons]
    show (blockSplitRecs _).map _ = _
    rw [blockSplitRecs_recs rs]
    rfl

/-- **What con-leche's reader takes from the record of a translated recursor**: its common data, the
position of its major premise, the length of its rules' prefix, whether it has rule K, and its
rules. -/
def recDataAt (D : Spec.InductDecl) (d : Nat) :
    ConstantVal × Nat × Nat × Bool × List ConLeche.RecRule :=
  (constVal (D.recNameOf d) D.recUvars (D.recType d),
    D.nparams + D.ntypes + D.nminors + (D.indicesOf d).length,
    D.nparams + D.ntypes + D.nminors, Spec.Block.kTarget D, (Spec.Block.recRules D d).map rule)

/-- **con-leche's split of a translated block**: the formers', the constructors' and the recursors'
data as translated. -/
theorem blockSplit_translated (D : Spec.InductDecl) (k : Nat) :
    blockSplit ((Spec.Block.blockInfos D false).map (blockConstAt k)) =
      some ((D.types.take D.norig).map (fun t => constValAt k t.name D.uvars t.type),
        (D.ctors.filter (·.1 < D.norig)).map (fun p =>
          (constValAt k p.2.name D.uvars (D.ctorType p.1 p.2), D.nparams, p.2.fields.length)),
        (List.range D.ntypes).map (recDataAt D)) := by
  let A := D.types.take D.norig
  let B := D.ctors.filter (·.1 < D.norig)
  let C := List.range D.ntypes
  let Bd := B.map fun p => (constValAt k p.2.name D.uvars (D.ctorType p.1 p.2), D.nparams,
    p.2.fields.length, name (D.typeName p.1))
  let R := (C.map (recDataAt D)).map fun r =>
    ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
  have hA : (A.map (Spec.Block.typeInfo D false)).map (blockConstAt k) =
      (A.map fun t => constValAt k t.name D.uvars t.type).map
        fun cv => ConstantInfo.indInfo cv {} := by
    simp only [List.map_map]; rfl
  have hB : (B.map fun p => Spec.Block.ctorInfo D false p.1 p.2).map (blockConstAt k) =
      Bd.map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    simp only [Bd, List.map_map]; rfl
  have hR : (C.map (Spec.Block.recInfo D false)).map (blockConstAt k) = R := by
    simp only [R, List.map_map]; rfl
  have hC : ∀ c ∈ R, ∃ cv mI rP isK rules, c = ConstantInfo.recInfo cv mI rP isK rules := by
    intro c hc
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hc
    exact ⟨_, _, _, _, _, rfl⟩
  have hrs : blockSplitRecs R = some (C.map (recDataAt D)) := blockSplitRecs_recs _
  show blockSplit ((A.map (Spec.Block.typeInfo D false) ++
    (B.map fun p => Spec.Block.ctorInfo D false p.1 p.2) ++
    C.map (Spec.Block.recInfo D false)).map (blockConstAt k)) = _
  rw [List.map_append, List.map_append, List.append_assoc, hA, blockSplit_formers, hB, hR]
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

/-- A type that con-leche reads as products over a sort is written so. -/
theorem piBinders_exprAt {k : Nat} : ∀ {T : Spec.Expr} {bs : List Expr} {s : Level},
    (exprAt k T).piBinders = (bs, .sort s) →
      ∃ (Γ : List Spec.Expr) (l : VLevel),
        T = Spec.Expr.forallTel Γ (.sort l) ∧ Γ.length = bs.length
  | .sort l, bs, s, h => by
    simp only [exprAt, Expr.piBinders, Prod.mk.injEq] at h
    exact ⟨[], l, rfl, by rw [← h.1]; rfl⟩
  | .forallE A B, bs, s, h => by
    rw [exprAt, Expr.piBinders] at h
    cases hb : (exprAt k B).piBinders with
    | mk bs' e =>
      rw [hb] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨Γ, l, rfl, hl⟩ := piBinders_exprAt hb
      exact ⟨A :: Γ, l, rfl, by simp [hl]⟩
  | .bvar _, _, _, h | .const _ _, _, _, h | .app _ _, _, _, h | .lam _ _, _, _, h
  | .letE _ _ _, _, _, h | .lit (.natVal _), _, _, h | .lit (.strVal _), _, _, h
  | .proj _ _ _, _, _, h => by
    simp [exprAt, strExpr, Expr.piBinders] at h

/-! ### The reader's counts and groups at a translated block -/

/-- **con-leche's reader counts no index of a translated type former** whose type, where it is
written as products over a sort, has the parameters' binders alone, and the recursor that is asked
otherwise has no index. -/
theorem blockCounts_translated {nPd K nC nR : Nat} {cvT : ConstantVal}
    {r : Option (ConLeche.Name × Nat × Nat)} {c : Nat × Nat} {k : Nat} {T : Spec.Expr}
    (hty : cvT.type = exprAt k T)
    (written : ∀ Γ l, T = Spec.Expr.forallTel Γ (.sort l) → Γ.length = nPd)
    (counted : ∀ q, r = some q → q.2.1 = q.2.2)
    (h : blockCounts nPd K nC nR cvT r = .ok c) : c.2 = 0 := by
  unfold blockCounts at h
  rw [hty] at h
  split at h
  · next bs s hb =>
    obtain ⟨Γ, l, hT, hl⟩ := piBinders_exprAt hb
    have hbs : bs.length = nPd := hl ▸ written Γ l hT
    split at h
    · cases h
      show bs.length - nPd = 0
      omega
    · cases h
  · cases r with
    | none => cases h
    | some q =>
      obtain ⟨rn, mI, rP⟩ := q
      have hq : mI = rP := counted _ rfl
      subst hq
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
          exact Nat.sub_self _
        · split at h
          · cases h
            exact Nat.sub_self _
          · cases h

theorem blockMemberCounts_getD {nPd K nC : Nat} {names : List ConLeche.Name}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)} :
    ∀ (cvTs : List ConstantVal) (m : Nat) (nIdxs : List Nat),
      blockMemberCounts nPd K nC names rs m cvTs = .ok nIdxs →
      ∀ j cvT, cvTs[j]? = some cvT →
        ∃ c, blockCounts nPd K nC rs.length cvT
            ((rs.find? fun q => recTargetOf names q.2.1 q.1.type == m + j).map
              fun q => (q.1.name, q.2.1, q.2.2.1)) = .ok c ∧ c.2 = nIdxs.getD j 0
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
          exact ⟨c, hc, rfl⟩
        | succ j =>
          obtain ⟨c', h1, h2⟩ := blockMemberCounts_getD ts (m + 1) ns hrest j cvT'
            (by simpa using hj)
          rw [show m + 1 + j = m + (j + 1) by omega] at h1
          exact ⟨c', h1, by rw [h2]; rfl⟩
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

/-- A declared type former is found under its name among the names of a block. -/
theorem findIdx?_typeName {D : Spec.InductDecl} {names : List ConLeche.Name}
    (hnames : names = (D.types.take D.norig).map fun t => name t.name) (hnd : names.Nodup)
    {d : Nat} (hd : d < D.norig) :
    names.findIdx? (· == name (D.typeName d)) = some d := by
  obtain ⟨t, ht⟩ := exists_type_of_lt_norig hd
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

/-- A declared type former has no container. -/
theorem containerOf_declared {D : Spec.InductDecl} {d : Nat} (hd : d < D.norig) :
    D.containerOf d = none := by
  obtain ⟨t, ht⟩ := exists_type_of_lt_norig hd
  have htm : t ∈ D.types.take D.norig :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hd]; exact ht)
  simp only [Spec.InductDecl.containerOf, ht, Option.bind_some, container_of_declared htm]

/-- **The member that a translated recursor's major premise names** (`recTargetOf`): the declared type
former that the recursor eliminates. -/
theorem recTargetOf_translated {D : Spec.InductDecl} {names : List ConLeche.Name}
    (hnames : names = (D.types.take D.norig).map fun t => name t.name) (hnd : names.Nodup)
    {d : Nat} (hd : d < D.norig) :
    recTargetOf names (recDataAt D d).2.1 (recDataAt D d).1.type = d := by
  -- the recursor's type: the parameters, motives, minor premises and indices, then the major premise
  obtain ⟨C, hC⟩ : ∃ C, D.recType d = Spec.Expr.forallTel (D.params.map D.toRec ++ (D.motives ++
      (D.minors ++ Spec.Expr.liftTel (D.ntypes + D.nminors) 0 ((D.indicesOf d).map D.toRec))))
      (.forallE (D.toRec (D.typeApp d (((D.indicesOf d).map D.toRec).length + D.nminors + D.ntypes)
        (Spec.Expr.bvarsFrom 0 ((D.indicesOf d).map D.toRec).length))) C) :=
    ⟨_, by rw [Spec.Expr.forallTel_append, Spec.Expr.forallTel_append, Spec.Expr.forallTel_append]
           rfl⟩
  have hty : (recDataAt D d).1.type = exprAt 0 (D.recType d) := (exprAt_zero _).symm
  have hmI : (recDataAt D d).2.1 = (D.params.map D.toRec ++ (D.motives ++ (D.minors ++
      Spec.Expr.liftTel (D.ntypes + D.nminors) 0 ((D.indicesOf d).map D.toRec)))).length := by
    simp only [recDataAt, List.length_append, List.length_map, D.motives_length, D.minors_length,
      Spec.Expr.length_liftTel, Spec.InductDecl.nparams]
    omega
  obtain ⟨bs, hbs⟩ := stripPis_exprAt_forallTel 0
    (.forallE (D.toRec (D.typeApp d (((D.indicesOf d).map D.toRec).length + D.nminors + D.ntypes)
      (Spec.Expr.bvarsFrom 0 ((D.indicesOf d).map D.toRec).length))) C)
    (D.params.map D.toRec ++ (D.motives ++ (D.minors ++
      Spec.Expr.liftTel (D.ntypes + D.nminors) 0 ((D.indicesOf d).map D.toRec)))) _
    (Nat.le_refl _)
  rw [List.drop_length] at hbs
  -- the head of the major premise's type is the type former
  have hfn : (exprAt 0 (D.toRec (D.typeApp d
      (((D.indicesOf d).map D.toRec).length + D.nminors + D.ntypes)
      (Spec.Expr.bvarsFrom 0 ((D.indicesOf d).map D.toRec).length)))).getAppFn =
      .const (name (D.typeName d))
        (((VLevel.params D.uvars).map (·.inst D.blockLevels)).map (levelAt 0)) := by
    simp only [Spec.InductDecl.typeApp, containerOf_declared hd, Spec.InductDecl.toRec,
      Spec.Expr.instL_appN, exprAt_appN, getAppFn_mkAppN_of]
    rfl
  unfold recTargetOf
  rw [hty, hC, hmI, hbs]
  show (match (exprAt 0 _).getAppFn with
    | .const n _ => names.findIdx? (· == n)
    | _ => none).getD names.length = d
  rw [hfn]
  show (names.findIdx? (· == name (D.typeName d))).getD names.length = d
  rw [findIdx?_typeName hnames hnd hd]
  rfl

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
  exact findIdx?_typeName hnames hnd hd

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
projections and alone under its name. Its type, where it is written as products over a sort, has
the parameters' binders alone; it may be a definition that stands for such a type. -/
theorem translated_member {D : Spec.InductDecl} {k : Nat} {b : BlockShape}
    (hrd : readBlock D.nparams ((Spec.Block.blockInfos D false).map (blockConstAt k)) = .ok b)
    (hnd : ((D.types.take D.norig).map fun t => name t.name).Nodup)
    {j : Nat} (hj : j < D.norig) {t : Spec.InductiveType} (ht : D.types[j]? = some t)
    {c : Spec.Constructor} (hc : t.ctors = [c]) (hti : t.indices = [])
    (hord : D.norig = D.types.length)
    (hcount : ∀ Γ l, t.type = Spec.Expr.forallTel Γ (.sort l) → Γ.length = D.nparams)
    (hps : c.params.length = D.nparams) :
    b.nP = D.nparams ∧ b.lps = paramNamesAt k D.uvars ∧
    ∃ ms, b.members[j]? = some ms ∧ ms.declared = constValAt k t.name D.uvars t.type ∧
      ms.nIdx = 0 ∧
      ms.structCtor? = some (constValAt k c.name D.uvars (D.ctorType j c), c.fields.length) ∧
      b.projAllowed j = true ∧
      (∀ j' ms', b.members[j']? = some ms' → ms'.declared.name = ms.declared.name → j' = j) := by
  have hsp := blockSplit_translated D k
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
    obtain ⟨c', hc', h2⟩ := blockMemberCounts_getD cvTs 0 nIdxs hmc j _ hcvTj
    rw [← h2]
    refine blockCounts_translated (k := k) rfl hcount (fun q hq => ?_) hc'
    -- the recursor that names the member is the member's, which has no index
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hr)
    have hdn : d < D.norig := by rw [hord]; exact List.mem_range.mp hd
    have hdj := List.find?_some hr
    rw [Nat.zero_add, beq_iff_eq, recTargetOf_translated hnames hnd' hdn] at hdj
    subst hdj
    simp [recDataAt, Spec.InductDecl.indicesOf, ht, hti]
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
  refine ⟨hnP, hlps, _, hmj, rfl, hnIdx, ?_, ?_, ?_⟩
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

/-- The counts con-leche stores with a type former are the block's parameters and the member's
indices. -/
theorem blockCapsAt_counts (b : BlockShape) {j : Nat} {ms : MemberShape}
    (hj : b.members[j]? = some ms) (isRec : Bool) :
    (blockCapsAt b j isRec).nparams + (blockCapsAt b j isRec).nIdx = b.nP + ms.nIdx := by
  have hg : b.members.getD j default = ms := by
    rw [List.getD_eq_getElem?_getD, hj]; rfl
  unfold blockCapsAt
  rw [hg]
  split <;> rfl

/-- **The table and the record of a structure-like type former of an admitted block, in the
environment con-leche's check of the translated stream built**: the table under its name, at the
block's level parameters and parameter count, its constructor and field count, the bodies read off
the translated constructor type; the record with its declared type and the block's parameter
count. -/
theorem accepted_table {pins : List NatOpPinSet} {maxNatSize : Nat} {ds : List Spec.Check.Decl}
    {env : Env} (h : ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds) = .ok env)
    {D : Spec.InductDecl} (hd : Spec.Check.Decl.inductDecl false D ∈ ds)
    (hnd : ((D.types.take D.norig).map fun t => name t.name).Nodup)
    {j : Nat} (hj : j < D.norig) {t : Spec.InductiveType} (ht : D.types[j]? = some t)
    {c : Spec.Constructor} (hc : t.ctors = [c]) (hti : t.indices = [])
    (hord : D.norig = D.types.length)
    (hcount : ∀ Γ l, t.type = Spec.Expr.forallTel Γ (.sort l) → Γ.length = D.nparams)
    (hps : c.params.length = D.nparams) :
    (∃ bodies, env.findTable? (name t.name) = some ⟨name t.name,
        paramNamesAt (blockShift D) D.uvars, D.nparams, name c.name, c.fields.length, bodies⟩ ∧
      structProjBodies (name t.name) D.nparams c.fields.length
        (exprAt (blockShift D) (D.ctorType j c)) = some bodies) ∧
    ∃ caps, env.find? (name t.name) =
        some (.indInfo (constValAt (blockShift D) t.name D.uvars t.type) caps) ∧
      caps.nparams + caps.nIdx = D.nparams := by
  obtain ⟨henv, hndE, hbr, htab, -⟩ := accepted_facts h
  set k := blockShift D
  set blk := (Spec.Block.blockInfos D false).map (blockConstAt k) with hblk
  have he : Declaration.indDecl blk D.nparams ∈ (decls ds).toList := by
    simp only [decls, List.toList_toArray]
    exact List.mem_flatMap.mpr ⟨_, hd, List.mem_singleton_self _⟩
  obtain ⟨b, hrd, -, -⟩ := hbr _ he blk D.nparams rfl
  obtain ⟨Q, hQ⟩ := htab _ he blk D.nparams rfl b hrd
  obtain ⟨hbnP, hblps, ms, hmsj, hdecl, hnI, hsc, hpa, huniq⟩ :=
    translated_member hrd hnd hj ht hc hti hord hcount hps
  obtain ⟨bodies, hb, hf⟩ := blockTables_find b b.members 0 j ms Q hQ hmsj
    (by rw [Nat.zero_add]; exact hpa) hsc huniq
  rw [hdecl, hbnP, hblps] at hf
  rw [hdecl, hbnP] at hb
  -- the former's record, as the block installs it
  have hci : ConstantInfo.indInfo (constValAt k t.name D.uvars t.type)
      (blockCapsAt b j (blockIsRec b)) ∈ declConstants (.indDecl blk D.nparams) := by
    rw [show declConstants (.indDecl blk D.nparams) = blockConstants b by
      simp only [declConstants, hrd]]
    unfold blockConstants blockFormers
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(constValAt k t.name D.uvars t.type, j), ?_, rfl⟩))
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_map, hmsj, Option.map_some, hdecl]
  have hn : name t.name ∈ (declConstants (.indDecl blk D.nparams)).map (·.name) :=
    List.mem_map.mpr ⟨_, hci, rfl⟩
  rw [henv] at hndE ⊢
  refine ⟨⟨bodies, ?_, hb⟩, _, ConLeche.Model.Modular.streamEnv_find?_of_mem hndE he hci, by
    rw [blockCapsAt_counts b hmsj, hnI, hbnP, Nat.add_zero]⟩
  -- the table lookup is the block's
  rw [ConLeche.Model.Modular.streamEnv_findTable? hndE he hn]
  simp only [declTables, hrd, hQ, Option.getD_some]
  exact hf

end Mettapedia.Languages.Lean.ConLecheModel.Upstream.FieldLawConLeche
