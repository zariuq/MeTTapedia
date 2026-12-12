module

public import Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
public import Mettapedia.Languages.MM0.RuleModuleSemanticSoundness

/-!
# Phase B Semantic Route Refinement (`MM0Kernel.module` → `RuleModuleSemanticSoundness`)

Refines the source-bound Phase B semantic functions of `MM0Kernel.module`
(`RuleModuleSourceSemDefs`) directly onto the accepted semantic checker in
`RuleModuleSemanticSoundness`:
- Canonical encoders (`ofSortInfo`, `ofSemBinder`, `ofSemCtx`, `ofSemExpr`, `ofSemConv`,
  `ofSemProofW`) and table/trie invariants (`SortTableRel`, `TermTableRel`, `SttRel`,
  `ThmTableRel`, `ThySemRel`).
- Snapshot preservation (`semTtSnapFn_rel`) and table append preservation
  (`sortTableRel_put`, `termTableRel_put`, `thmTableRel_put`).
- Exact 1-to-1 refinement of `sem.check-ctx`, `sem.check-dummies`, `sem.check-term-hdr`,
  `sem.infer.m`, `sem.check-stmt.m`, `sem.check-stmts.m`, `sem.fv.m`, `sem.subst`,
  `sem.infer-list.m`, `sem.check-args-info`, `sem.check-admissible-infos`,
  `sem.check-fresh-dummies`, `sem.conv-check.m`, `sem.proof-check.m`, and all 5 admissions
  `sem.admit-{sort,term,def,axiom,thm}` onto `RuleModuleSemanticSoundness.semAdmit`.
- Multi-step composition onto `semRun_from_empty_theorem_derives`, delivering
  `Kernel.Theory.WellFormed`, `Kernel.Admission.Authorized`, `Kernel.ProofWitness.Checks`,
  `Kernel.Derives`, and `Kernel.Preterm.IsStatement`.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSemRefine

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleSemanticSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemDefs

/-! ## Section 1: Canonical Arithmetic & Bitset Bridge Lemmas -/

theorem natIncFn_ofNat (a : Nat) : natIncFn (MM0Nat.ofNat a) = MM0Nat.ofNat (a + 1) :=
  (natIncFn_eq_iff _ _).mpr (natInc_ofNat a)

theorem natPred?_ofNat_pos {a : Nat} (hp : a > 0) :
    natPred? (MM0Nat.ofNat a) = some (MM0Nat.ofNat (a - 1)) :=
  (natPred?_eq_some_iff _ _).mpr (natPred_ofNat_pos hp)

theorem natEqFn_ofNat (a b : Nat) :
    natEqFn (MM0Nat.ofNat a) (MM0Nat.ofNat b) = MBool.ofBool (decide (a = b)) :=
  (natEqFn_eq_iff _ _ _).mpr ((natEq_iff a b _).mpr rfl)

theorem natLtFn_ofNat (a b : Nat) :
    natLtFn (MM0Nat.ofNat a) (MM0Nat.ofNat b) = MBool.ofBool (decide (a < b)) :=
  (natLtFn_eq_iff _ _ _).mpr ((natLt_iff a b _).mpr rfl)

theorem dsOrFn_ofNat (a b : Nat) :
    dsOrFn (DepSet.ofNat a) (DepSet.ofNat b) = DepSet.ofNat (a ||| b) :=
  (dsOrFn_eq_iff _ _ _).mpr ((dsOr_binding a b _).mpr rfl)

theorem dsAndFn_ofNat (a b : Nat) :
    dsAndFn (DepSet.ofNat a) (DepSet.ofNat b) = DepSet.ofNat (a &&& b) :=
  (dsAndFn_eq_iff _ _ _).mpr ((dsAnd_binding a b _).mpr rfl)

theorem dsAndnotFn_ofNat (a b : Nat) :
    dsAndnotFn (DepSet.ofNat a) (DepSet.ofNat b) = DepSet.ofNat (bitAndnot a b) := by
  rw [bitAndnot_eq_natAndnot]
  exact (dsAndnotFn_eq_iff _ _ _).mpr ((dsAndnot_binding a b _).mpr rfl)

theorem dsDisjointFn_ofNat (a b : Nat) :
    dsDisjointFn (DepSet.ofNat a) (DepSet.ofNat b) = MBool.ofBool (dsDisjointMask a b) := by
  unfold dsDisjointFn dsDisjointMask
  rw [dsAndFn_ofNat, dsIsZeroFn_ofNat]

theorem dsSubsetFn_ofNat (a b : Nat) :
    dsSubsetFn (DepSet.ofNat a) (DepSet.ofNat b) = MBool.ofBool (dsSubsetMask a b) := by
  unfold dsSubsetFn dsSubsetMask
  rw [dsAndnotFn_ofNat, dsIsZeroFn_ofNat]

theorem dsSingle?_ofNat (k : Nat) : dsSingle? (MM0Nat.ofNat k) = some (DepSet.ofNat (2 ^ k)) :=
  (dsSingle?_eq_some_iff _ _).mpr ((dsSingle_val k _).mpr rfl)

theorem dsMask?_ofNat (k : Nat) : dsMask? (MM0Nat.ofNat k) = some (DepSet.ofNat (2 ^ k - 1)) :=
  (dsMask?_eq_some_iff _ _).mpr ((dsMask_val k _).mpr rfl)

theorem dsBelow?_ofNat (d k : Nat) :
    dsBelow? (DepSet.ofNat d) (MM0Nat.ofNat k) = some (MBool.ofBool (decide (d < 2 ^ k))) :=
  (dsBelow?_eq_some_iff _ _ _).mpr ((dsBelow_iff d k _).mpr rfl)

/-! ## Section 2: Canonical Encoders (`RuleModuleSemanticSoundness` → `M0*`) -/

def ofSortInfo (i : SortInfo) : M0SortMods :=
  .sm (.ofBool i.pure) (.ofBool i.strict) (.ofBool i.provable) (.ofBool i.free)

def ofSemBinder : SemBinder → M0SemBinder
  | .bound s => .bound (MM0Nat.ofNat s)
  | .reg s d => .reg (MM0Nat.ofNat s) (DepSet.ofNat d)

def ofSemCtx : SemCtx → M0SemBinderList
  | [] => .nil
  | b :: rest => .cons (ofSemBinder b) (ofSemCtx rest)

def ofNatList : List Nat → M0NatList
  | [] => .nil
  | n :: rest => .cons (MM0Nat.ofNat n) (ofNatList rest)

mutual
def ofSemExpr : SemExpr → M0Expr
  | .var idx => .var (MM0Nat.ofNat idx)
  | .app tid args => .app (MM0Nat.ofNat tid) (ofSemExprList args)

def ofSemExprList : List SemExpr → M0ExprList
  | [] => .nil
  | e :: rest => .cons (ofSemExpr e) (ofSemExprList rest)
end

def ofSemDefBody? : Option SemDefBody → M0DefBody
  | none => .none
  | some b => .some (ofNatList b.dummies) (ofSemExpr b.body)

def ofSemTermEntry (te : SemTermEntry) (isLocal : MBool) : M0TermEntry :=
  .sem (ofSemCtx te.args) (MM0Nat.ofNat te.retSort) (DepSet.ofNat te.retDeps)
    (ofSemDefBody? te.body) isLocal

def ofSemThmEntry (ke : SemThmEntry) (auth : M0KnownAuth) (d : Deps) (isLocal : MBool) : M0ThmEntry :=
  .sem (ofSemCtx ke.args) (ofSemExprList ke.hyps) (ofSemExpr ke.concl) auth d isLocal

mutual
def ofSemConv : SemConv → M0Conv
  | .refl e => .refl (ofSemExpr e)
  | .symm c => .symm (ofSemConv c)
  | .trans c1 c2 => .trans (ofSemConv c1) (ofSemConv c2)
  | .cong tid cs => .cong (MM0Nat.ofNat tid) (ofSemConvList cs)
  | .unfold tid args imgs => .unfold (MM0Nat.ofNat tid) (ofSemExprList args) (ofNatList imgs)

def ofSemConvList : List SemConv → M0ConvList
  | [] => .nil
  | c :: rest => .cons (ofSemConv c) (ofSemConvList rest)
end

mutual
def ofSemProofW : SemProofW → M0ProofW
  | .hyp idx => .hyp (MM0Nat.ofNat idx)
  | .conv c kid => .conv (ofSemConv c) (ofSemProofW kid)
  | .thm tid args kids => .thmK (MM0Nat.ofNat tid) (ofSemExprList args) (ofSemProofWList kids)

def ofSemProofWList : List SemProofW → M0ProofWList
  | [] => .nil
  | p :: rest => .cons (ofSemProofW p) (ofSemProofWList rest)
end

def ofSemArgInfo (a : SemArgInfo) : M0SemArgInfo :=
  .sai (ofSemExpr a.expr) (MM0Nat.ofNat a.sort) (.ofBool a.bound) (DepSet.ofNat a.vars)

def ofSemArgInfoList : List SemArgInfo → M0SemArgInfoList
  | [] => .nil
  | a :: rest => .cons (ofSemArgInfo a) (ofSemArgInfoList rest)

def ofSemEntry (e : SemEntry) : M0SemEntry :=
  .sae (ofSemBinder e.1.1) (ofSemArgInfo e.1.2) (MM0Nat.ofNat e.2)

def ofSemEntryList : List SemEntry → M0SemEntryList
  | [] => .nil
  | e :: rest => .cons (ofSemEntry e) (ofSemEntryList rest)

def ofSemBImg (p : Nat × Nat) : M0SemBImg :=
  .sbi (MM0Nat.ofNat p.1) (MM0Nat.ofNat p.2)

def ofSemBImgList : List (Nat × Nat) → M0SemBImgList
  | [] => .nil
  | p :: rest => .cons (ofSemBImg p) (ofSemBImgList rest)

/-! ## Section 3: List & Expression Encoder Laws -/

mutual
theorem exprEqFn_ofSemExpr : ∀ a b : SemExpr,
    exprEqFn (ofSemExpr a) (ofSemExpr b) = MBool.ofBool (semExprEq a b)
  | .var i, .var j => by
    simp only [ofSemExpr, exprEqFn, semExprEq, natEqFn_ofNat]
  | .var _, .app _ _ => rfl
  | .app _ _, .var _ => rfl
  | .app t1 a1, .app t2 a2 => by
    simp only [ofSemExpr, exprEqFn, semExprEq, natEqFn_ofNat, exprsEqFn_ofSemExprList a1 a2,
      boolAndFn_eq_ofBool, MBool.toBool_ofBool]

theorem exprsEqFn_ofSemExprList : ∀ xs ys : List SemExpr,
    exprsEqFn (ofSemExprList xs) (ofSemExprList ys) = MBool.ofBool (semExprsEq xs ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [ofSemExprList, exprsEqFn, semExprsEq, exprEqFn_ofSemExpr x y,
      exprsEqFn_ofSemExprList xs ys, boolAndFn_eq_ofBool, MBool.toBool_ofBool]
end

theorem esNth?_ofSemExprList (es : List SemExpr) (i : Nat) :
    esNth? (ofSemExprList es) (MM0Nat.ofNat i) =
      some (match es[i]? with | some e => .some (ofSemExpr e) | none => .none) := by
  induction es generalizing i with
  | nil => simp [ofSemExprList, esNth?]
  | cons h rest ih =>
    cases i with
    | zero => simp [ofSemExprList, MM0Nat.ofNat_zero, esNth?]
    | succ k =>
      have hp : natPred? (MM0Nat.ofNat (k + 1)) = some (MM0Nat.ofNat k) := by
        simpa using natPred?_ofNat_pos (a := k + 1) (by omega)
      by_cases he : (k + 1) % 2 = 0
      · have hof := MM0Nat.ofNat_even (n := k + 1) (by omega) he
        rw [hof] at hp ⊢
        simp only [ofSemExprList, esNth?, hp, Option.bind_some]
        simpa using ih k
      · have hof := MM0Nat.ofNat_odd (n := k + 1) (by omega)
        rw [hof] at hp ⊢
        simp only [ofSemExprList, esNth?, hp, Option.bind_some]
        simpa using ih k

theorem sbsNth?_ofSemCtx (ctx : SemCtx) (i : Nat) :
    sbsNth? (ofSemCtx ctx) (MM0Nat.ofNat i) =
      some (match ctx[i]? with | some b => .some (ofSemBinder b) | none => .none) := by
  induction ctx generalizing i with
  | nil => simp [ofSemCtx, sbsNth?]
  | cons h rest ih =>
    cases i with
    | zero => simp [ofSemCtx, MM0Nat.ofNat_zero, sbsNth?]
    | succ k =>
      have hp : natPred? (MM0Nat.ofNat (k + 1)) = some (MM0Nat.ofNat k) := by
        simpa using natPred?_ofNat_pos (a := k + 1) (by omega)
      by_cases he : (k + 1) % 2 = 0
      · have hof := MM0Nat.ofNat_even (n := k + 1) (by omega) he
        rw [hof] at hp ⊢
        simp only [ofSemCtx, sbsNth?, hp, Option.bind_some]
        simpa using ih k
      · have hof := MM0Nat.ofNat_odd (n := k + 1) (by omega)
        rw [hof] at hp ⊢
        simp only [ofSemCtx, sbsNth?, hp, Option.bind_some]
        simpa using ih k

theorem esAppendFn_ofSemExprList (a b : List SemExpr) :
    esAppendFn (ofSemExprList a) (ofSemExprList b) = ofSemExprList (a ++ b) := by
  induction a with
  | nil => rfl
  | cons h t ih => simp [ofSemExprList, esAppendFn, ih]

theorem sbsAppendFn_ofSemCtx (a b : SemCtx) :
    sbsAppendFn (ofSemCtx a) (ofSemCtx b) = ofSemCtx (a ++ b) := by
  induction a with
  | nil => rfl
  | cons h t ih => simp [ofSemCtx, sbsAppendFn, ih]

theorem sbsOfDummiesFn_ofNatList (ds : List Nat) :
    sbsOfDummiesFn (ofNatList ds) = ofSemCtx (semOfDummies ds) := by
  induction ds with
  | nil => rfl
  | cons s rest ih => simp [ofNatList, sbsOfDummiesFn, semOfDummies, ofSemCtx, ofSemBinder, ih]

theorem nlMapVarFn_ofNatList (ds : List Nat) :
    nlMapVarFn (ofNatList ds) = ofSemExprList (ds.map SemExpr.var) := by
  induction ds with
  | nil => rfl
  | cons s rest ih => simp [ofNatList, nlMapVarFn, ofSemExprList, ofSemExpr, ih]

theorem sbsBoundMask?_ofSemCtx (ctx : SemCtx) (pos : Nat) :
    sbsBoundMask? (ofSemCtx ctx) (MM0Nat.ofNat pos) = some (DepSet.ofNat (semBoundMask ctx pos)) := by
  induction ctx generalizing pos with
  | nil => simp [ofSemCtx, sbsBoundMask?, semBoundMask, DepSet.ofNat_zero]
  | cons b rest ih =>
    cases b with
    | bound s =>
      simp only [ofSemCtx, ofSemBinder, sbsBoundMask?, semBoundMask, dsSingle?_ofNat,
        natIncFn_ofNat, ih (pos + 1), dsOrFn_ofNat, bind, Option.bind]
    | reg s d =>
      simp only [ofSemCtx, ofSemBinder, sbsBoundMask?, semBoundMask, natIncFn_ofNat, ih (pos + 1)]

theorem esLenEqSbsFn_of (ctx : SemCtx) (es : List SemExpr) :
    esLenEqSbsFn (ofSemCtx ctx) (ofSemExprList es) = MBool.ofBool (ctx.length == es.length) := by
  induction ctx generalizing es with
  | nil => cases es <;> rfl
  | cons _ bt ih =>
    cases es with
    | nil => rfl
    | cons _ et => simpa [ofSemCtx, ofSemExprList, esLenEqSbsFn] using ih et

theorem saisLenEqSbsFn_of (ctx : SemCtx) (infos : List SemArgInfo) :
    saisLenEqSbsFn (ofSemCtx ctx) (ofSemArgInfoList infos) =
      MBool.ofBool (ctx.length == infos.length) := by
  induction ctx generalizing infos with
  | nil => cases infos <;> rfl
  | cons _ bt ih =>
    cases infos with
    | nil => rfl
    | cons _ it => simpa [ofSemCtx, ofSemArgInfoList, saisLenEqSbsFn] using ih it

theorem esLenEqFn_of (a b : List SemExpr) :
    esLenEqFn (ofSemExprList a) (ofSemExprList b) = MBool.ofBool (a.length == b.length) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons _ ta ih =>
    cases b with
    | nil => rfl
    | cons _ tb => simpa [ofSemExprList, esLenEqFn] using ih tb

theorem nlLenEqFn_of (a b : List Nat) :
    nlLenEqFn (ofNatList a) (ofNatList b) = MBool.ofBool (a.length == b.length) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons _ ta ih =>
    cases b with
    | nil => rfl
    | cons _ tb => simpa [ofNatList, nlLenEqFn] using ih tb

/-! ## Section 4: Table & Trie Invariants (`ThySemRel`) and Snapshot (`sem.tt-snap`) -/

def SortTableRel (st : M0Table) (sorts : List SortInfo) : Prop :=
  tblNextFn st = MM0Nat.ofNat sorts.length ∧
  ∀ i : Nat, tblGetFn st (MM0Nat.ofNat i) =
    match sorts[i]? with
    | some info => .sortK (ofSortInfo info)
    | none => .none

def TermTableRel (tt : M0Table) (terms : List SemTermEntry) : Prop :=
  tblNextFn tt = MM0Nat.ofNat terms.length ∧
  ∀ i : Nat, match terms[i]? with
    | some te => ∃ loc, tblGetFn tt (MM0Nat.ofNat i) = .term (ofSemTermEntry te loc)
    | none => tblGetFn tt (MM0Nat.ofNat i) = .none

def SttRel (stt : M0SemTermTrie) (terms : List SemTermEntry) : Prop :=
  ∀ i : Nat, match terms[i]? with
    | some te => ∃ loc, sttGetFn stt (MM0Nat.ofNat i) = ofSemTermEntry te loc
    | none => sttGetFn stt (MM0Nat.ofNat i) = .absent

def ThmTableRel (kt : M0Table) (thms : List SemThmEntry) : Prop :=
  tblNextFn kt = MM0Nat.ofNat thms.length ∧
  ∀ i : Nat, match thms[i]? with
    | some ke => ∃ auth d loc, tblGetFn kt (MM0Nat.ofNat i) = .thmK (ofSemThmEntry ke auth d loc)
    | none => tblGetFn kt (MM0Nat.ofNat i) = .none

def ThySemRel (t : M0Thy) (th : SemThy) : Prop :=
  ∃ st tt kt ht, t = .thy st tt kt ht ∧
    SortTableRel st th.sorts ∧ TermTableRel tt th.terms ∧ ThmTableRel kt th.thms

theorem thyEmptyFn_semRel : ThySemRel thyEmptyFn SemThy.empty := by
  refine ⟨tblEmptyFn, tblEmptyFn, tblEmptyFn, .nil, rfl, ?_, ?_, ?_⟩
  · refine ⟨by simp [SemThy.empty, tblEmptyFn, tblNextFn, MM0Nat.ofNat_zero],
      fun i => by simp [SemThy.empty, tblEmptyFn, tblGetFn, trieGetFn]⟩
  · refine ⟨by simp [SemThy.empty, tblEmptyFn, tblNextFn, MM0Nat.ofNat_zero],
      fun i => by simp [SemThy.empty, tblEmptyFn, tblGetFn, trieGetFn]⟩
  · refine ⟨by simp [SemThy.empty, tblEmptyFn, tblNextFn, MM0Nat.ofNat_zero],
      fun i => by simp [SemThy.empty, tblEmptyFn, tblGetFn, trieGetFn]⟩

theorem sortTableRel_put {st : M0Table} {sorts : List SortInfo}
    (h : SortTableRel st sorts) (info : SortInfo) :
    SortTableRel (tblPutFn st (.sortK (ofSortInfo info))) (sorts ++ [info]) := by
  rcases st with ⟨next, tr⟩
  rcases h with ⟨hnext, hget⟩
  simp only [tblNextFn] at hnext
  subst hnext
  refine ⟨by simp [tblPutFn, tblNextFn, natIncFn_ofNat], ?_⟩
  intro i
  simp only [tblPutFn, tblGetFn]
  by_cases hi : i = sorts.length
  · subst hi
    rw [trieGet_trieSet_eq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · have hne : MM0Nat.ofNat i ≠ MM0Nat.ofNat sorts.length := fun hc => hi (MM0Nat.ofNat_injective hc)
    rw [trieGet_trieSet_ne tr hne]
    have hprev := hget i
    simp only [tblGetFn] at hprev
    rw [hprev]
    by_cases hlt : i < sorts.length
    · rw [List.getElem?_append_left hlt]
    · have hgt : sorts.length < i := by omega
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem termTableRel_put {tt : M0Table} {terms : List SemTermEntry}
    (h : TermTableRel tt terms) (te : SemTermEntry) (loc : MBool) :
    TermTableRel (tblPutFn tt (.term (ofSemTermEntry te loc))) (terms ++ [te]) := by
  rcases tt with ⟨next, tr⟩
  rcases h with ⟨hnext, hget⟩
  simp only [tblNextFn] at hnext
  subst hnext
  refine ⟨by simp [tblPutFn, tblNextFn, natIncFn_ofNat], ?_⟩
  intro i
  simp only [tblPutFn, tblGetFn]
  by_cases hi : i = terms.length
  · subst hi
    rw [trieGet_trieSet_eq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · have hne : MM0Nat.ofNat i ≠ MM0Nat.ofNat terms.length := fun hc => hi (MM0Nat.ofNat_injective hc)
    rw [trieGet_trieSet_ne tr hne]
    have hprev := hget i
    simp only [tblGetFn] at hprev
    by_cases hlt : i < terms.length
    · rw [List.getElem?_append_left hlt]; exact hprev
    · have hgt : terms.length < i := by omega
      rw [List.getElem?_eq_none (by omega)] at hprev
      rw [List.getElem?_eq_none (by simp; omega)]
      exact hprev

theorem thmTableRel_put {kt : M0Table} {thms : List SemThmEntry}
    (h : ThmTableRel kt thms) (ke : SemThmEntry) (auth : M0KnownAuth) (d : Deps) (loc : MBool) :
    ThmTableRel (tblPutFn kt (.thmK (ofSemThmEntry ke auth d loc))) (thms ++ [ke]) := by
  rcases kt with ⟨next, tr⟩
  rcases h with ⟨hnext, hget⟩
  simp only [tblNextFn] at hnext
  subst hnext
  refine ⟨by simp [tblPutFn, tblNextFn, natIncFn_ofNat], ?_⟩
  intro i
  simp only [tblPutFn, tblGetFn]
  by_cases hi : i = thms.length
  · subst hi
    rw [trieGet_trieSet_eq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · have hne : MM0Nat.ofNat i ≠ MM0Nat.ofNat thms.length := fun hc => hi (MM0Nat.ofNat_injective hc)
    rw [trieGet_trieSet_ne tr hne]
    have hprev := hget i
    simp only [tblGetFn] at hprev
    by_cases hlt : i < thms.length
    · rw [List.getElem?_append_left hlt]; exact hprev
    · have hgt : thms.length < i := by omega
      rw [List.getElem?_eq_none (by omega)] at hprev
      rw [List.getElem?_eq_none (by simp; omega)]
      exact hprev

private theorem semTtSnapGoFn_rel (tt : M0Table) (terms : List SemTermEntry)
    (htt : TermTableRel tt terms) (rem : Nat) :
    ∀ (k : Nat) (acc : M0SemTermTrie),
      k + rem = terms.length →
      (∀ i : Nat, i < k → match terms[i]? with
        | some te => ∃ loc, sttGetFn acc (MM0Nat.ofNat i) = ofSemTermEntry te loc
        | none => sttGetFn acc (MM0Nat.ofNat i) = .absent) →
      (∀ i : Nat, k ≤ i → sttGetFn acc (MM0Nat.ofNat i) = .absent) →
      SttRel (semTtSnapGoFn tt (MM0Nat.ofNat k) (MM0Nat.ofNat terms.length) acc) terms := by
  induction rem with
  | zero =>
    intro k acc hlen hlo hhi
    have hk : k = terms.length := by omega
    subst hk
    rw [semTtSnapGoFn_eq, natLtFn_ofNat]
    simp only [Nat.lt_irrefl, decide_false, MBool.ofBool, semTtSnapGFn]
    intro i
    by_cases hi : i < terms.length
    · exact hlo i hi
    · rw [List.getElem?_eq_none (by omega)]
      exact hhi i (by omega)
  | succ rem ih =>
    intro k acc hlen hlo hhi
    have hlt : k < terms.length := by omega
    rw [semTtSnapGoFn_eq, natLtFn_ofNat]
    simp only [hlt, decide_true, MBool.ofBool, semTtSnapGFn]
    have hgetk := htt.2 k
    cases htk : terms[k]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp htk) (by omega)
    | some te =>
      rw [htk] at hgetk
      rcases hgetk with ⟨loc, hcell⟩
      rw [hcell]
      simp only [semTtSnapCFn, natIncFn_ofNat]
      apply ih (k + 1) (sttPutFn acc (MM0Nat.ofNat k) (ofSemTermEntry te loc)) (by omega)
      · intro i hi
        by_cases hik : i = k
        · subst hik
          rw [htk, sttGet_sttPut_eq]
          exact ⟨loc, rfl⟩
        · have hne : MM0Nat.ofNat i ≠ MM0Nat.ofNat k := fun hc => hik (MM0Nat.ofNat_injective hc)
          rw [sttGet_sttPut_ne acc hne]
          exact hlo i (by omega)
      · intro i hi
        have hne : MM0Nat.ofNat i ≠ MM0Nat.ofNat k := fun hc => by
          have := MM0Nat.ofNat_injective hc; omega
        rw [sttGet_sttPut_ne acc hne]
        exact hhi i (by omega)

theorem semTtSnapFn_rel {tt : M0Table} {terms : List SemTermEntry} (htt : TermTableRel tt terms) :
    SttRel (semTtSnapFn tt) terms := by
  unfold semTtSnapFn
  dsimp only
  rw [htt.1, ← MM0Nat.ofNat_zero]
  exact semTtSnapGoFn_rel tt terms htt terms.length 0 .nil (by omega)
    (fun i hi => by omega) (fun i _ => rfl)

/-! ## Section 5: Context, Dummies, Typing, Free Variables, and Substitution Refinements -/

theorem semCheckBinderFn_refine {st : M0Table} {sorts : List SortInfo} (hst : SortTableRel st sorts)
    (bm : Nat) (b : SemBinder) :
    (semCheckBinderFn st (DepSet.ofNat bm) (ofSemBinder b) = .ok) →
      semCheckBinder sorts bm b = true := by
  cases b with
  | bound s =>
    simp only [ofSemBinder, semCheckBinderFn, hst.2 s, semCheckBinder]
    cases hs : sorts[s]? with
    | none => simp [semChkBndCFn]
    | some info =>
      simp only [ofSortInfo, semChkBndCFn]
      cases info.strict <;> simp [MBool.ofBool]
  | reg s d =>
    simp only [ofSemBinder, semCheckBinderFn, hst.2 s, semCheckBinder, dsSubsetFn_ofNat]
    cases hs : sorts[s]? with
    | none => simp [mmbSortExistsFn, semChkRegGFn]
    | some info =>
      simp only [mmbSortExistsFn, semChkRegGFn]
      cases hsub : dsSubsetMask d bm <;> simp [MBool.ofBool]

theorem semCheckCtxGo?_refine {st : M0Table} {sorts : List SortInfo} (hst : SortTableRel st sorts) :
    ∀ (ctx : SemCtx) (bm pos : Nat),
      semCheckCtxGo? st (DepSet.ofNat bm) (MM0Nat.ofNat pos) (ofSemCtx ctx) = some .ok →
      semCheckCtxGo sorts bm pos ctx = true
  | [], _, _, _ => rfl
  | .bound s :: rest, bm, pos, h => by
    simp only [ofSemCtx, ofSemBinder, semCheckCtxGo?] at h
    cases hb : semCheckBinderFn st (DepSet.ofNat bm) (.bound (MM0Nat.ofNat s)) with
    | err e => rw [hb] at h; simp [semCheckCtxBStep] at h
    | ok =>
      rw [hb] at h
      simp only [semCheckCtxBStep, dsSingle?_ofNat, bind, Option.bind, dsOrFn_ofNat,
        natIncFn_ofNat] at h
      simp only [semCheckCtxGo, Bool.and_eq_true]
      exact ⟨semCheckBinderFn_refine hst bm (.bound s) hb,
        semCheckCtxGo?_refine hst rest (bm ||| 2 ^ pos) (pos + 1) h⟩
  | .reg s d :: rest, bm, pos, h => by
    simp only [ofSemCtx, ofSemBinder, semCheckCtxGo?] at h
    cases hb : semCheckBinderFn st (DepSet.ofNat bm) (.reg (MM0Nat.ofNat s) (DepSet.ofNat d)) with
    | err e => rw [hb] at h; simp [semCheckCtxRStep] at h
    | ok =>
      rw [hb] at h
      simp only [semCheckCtxRStep, natIncFn_ofNat] at h
      simp only [semCheckCtxGo, Bool.and_eq_true]
      exact ⟨semCheckBinderFn_refine hst bm (.reg s d) hb,
        semCheckCtxGo?_refine hst rest bm (pos + 1) h⟩

theorem semCheckCtx?_refine {st : M0Table} {sorts : List SortInfo} (hst : SortTableRel st sorts)
    (ctx : SemCtx) (h : semCheckCtx? st (ofSemCtx ctx) = some .ok) :
    semCheckCtx sorts ctx = true := by
  unfold semCheckCtx? at h
  rw [← DepSet.ofNat_zero, ← MM0Nat.ofNat_zero] at h
  exact semCheckCtxGo?_refine hst ctx 0 0 h

theorem semCheckDummyFn_refine {st : M0Table} {sorts : List SortInfo} (hst : SortTableRel st sorts)
    (s : Nat) (h : semCheckDummyFn st (MM0Nat.ofNat s) = .ok) :
    semCheckDummy sorts s = true := by
  simp only [semCheckDummyFn, hst.2 s, semCheckDummy] at h ⊢
  cases hs : sorts[s]? with
  | none => simp [hs, semChkDumCFn] at h
  | some info =>
    rw [hs] at h
    cases hst' : info.strict <;> cases hfr : info.free <;>
      simp [ofSortInfo, hst', hfr, MBool.ofBool, semChkDumCFn] at h ⊢

theorem semCheckDummiesFn_refine {st : M0Table} {sorts : List SortInfo} (hst : SortTableRel st sorts) :
    ∀ (ds : List Nat), semCheckDummiesFn st (ofNatList ds) = .ok → semCheckDummies sorts ds = true
  | [], _ => rfl
  | s :: rest, h => by
    simp only [ofNatList, semCheckDummiesFn] at h
    cases hd : semCheckDummyFn st (MM0Nat.ofNat s) with
    | err e => simp [hd, semCheckDummiesGStep] at h
    | ok =>
      rw [hd] at h
      simp only [semCheckDummiesGStep] at h
      simp only [semCheckDummies, Bool.and_eq_true]
      exact ⟨semCheckDummyFn_refine hst s hd, semCheckDummiesFn_refine hst rest h⟩

theorem semCheckTermHdr?_refine {st : M0Table} {sorts : List SortInfo} (hst : SortTableRel st sorts)
    (args : SemCtx) (retSort retDeps : Nat)
    (h : semCheckTermHdr? st (ofSemCtx args) (MM0Nat.ofNat retSort) (DepSet.ofNat retDeps) = some .ok) :
    semCheckTermHdr sorts args retSort retDeps = true := by
  simp only [semCheckTermHdr?, bind, Option.bind] at h
  cases hc : semCheckCtx? st (ofSemCtx args) with
  | none => simp [hc] at h
  | some br =>
    rw [hc] at h
    cases br with
    | err e => simp [semCheckTermHdr1?] at h
    | ok =>
      simp only [semCheckTermHdr1?, hst.2 retSort, ← MM0Nat.ofNat_zero, sbsBoundMask?_ofSemCtx,
        bind, Option.bind, dsSubsetFn_ofNat] at h
      cases hs : sorts[retSort]? with
      | none => simp [hs, mmbTermPrecheckSortFn, semCheckTermHdr2Fn] at h
      | some info =>
        rw [hs] at h
        cases hp : info.pure with
        | true => simp [ofSortInfo, hp, MBool.ofBool, mmbTermPrecheckSortFn, semCheckTermHdr2Fn] at h
        | false =>
          simp only [ofSortInfo, hp, MBool.ofBool, mmbTermPrecheckSortFn] at h
          cases hsub : dsSubsetMask retDeps (semBoundMask args 0) with
          | false => simp [hsub, semCheckTermHdr2Fn] at h
          | true =>
            simp only [semCheckTermHdr, Bool.and_eq_true, hs, hp, hsub, Bool.not_false, and_true]
            exact semCheckCtx?_refine hst args hc

theorem semCheckVar?_ofSemCtx (ctx : SemCtx) (idx : Nat) :
    semCheckVar? (ofSemCtx ctx) (MM0Nat.ofNat idx) =
      some (match semCheckVar ctx idx with
        | some (s, bnd, vars) => .ok (MM0Nat.ofNat s) (.ofBool bnd) (DepSet.ofNat vars)
        | none => .err .semUnknownVar) := by
  simp only [semCheckVar?, sbsNth?_ofSemCtx, semCheckVar, bind, Option.bind]
  cases hlook : ctx[idx]? with
  | none => rfl
  | some b =>
    cases b with
    | bound s => simp [ofSemBinder, semCheckVarOb?, dsSingle?_ofNat, MBool.ofBool]
    | reg s d => simp [ofSemBinder, semCheckVarOb?, MBool.ofBool]

theorem semFitsBinderFn_of (b : SemBinder) (e : SemExpr) (s : Nat) (bnd : Bool) (vars : DepSet) :
    semFitsBinderFn (ofSemBinder b) (.sai (ofSemExpr e) (MM0Nat.ofNat s) (.ofBool bnd) vars) =
      MBool.ofBool (semFitsBinder b e s bnd) := by
  cases b with
  | bound ts =>
    cases e with
    | var i =>
      cases bnd with
      | true => simp [ofSemBinder, ofSemExpr, MBool.ofBool, semFitsBinderFn, semFitsBinder, natEqFn_ofNat]
      | false => rfl
    | app _ _ => cases bnd <;> rfl
  | reg ts td =>
    simp [ofSemBinder, semFitsBinderFn, semFitsBinder, natEqFn_ofNat]

mutual
theorem semInferM?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (e : SemExpr) (s : MM0Nat) (bnd : MBool) (vars : DepSet),
      semInferM? stt (ofSemCtx ctx) (ofSemExpr e) = some (.ok s bnd vars) →
      ∃ sn vn, s = MM0Nat.ofNat sn ∧ vars = DepSet.ofNat vn ∧
        semInfer terms ctx e = some (sn, bnd.toBool, vn)
  | .var idx, s, bnd, vars, h => by
    simp only [ofSemExpr, semInferM?, semCheckVar?_ofSemCtx, Option.some.injEq] at h
    simp only [semInfer]
    cases hv : semCheckVar ctx idx with
    | none => simp [hv] at h
    | some r =>
      rcases r with ⟨sn, bn, vn⟩
      simp only [hv, M0SemTyped.ok.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨sn, vn, rfl, rfl, by simp⟩
  | .app tid args, s, bnd, vars, h => by
    simp only [ofSemExpr, semInferM?] at h
    have hte := hstt tid
    cases ht : terms[tid]? with
    | none =>
      rw [ht] at hte
      simp [hte, semInferTeStep] at h
    | some te =>
      rw [ht] at hte
      rcases hte with ⟨loc, hget⟩
      simp only [hget, ofSemTermEntry, semInferTeStep, esLenEqSbsFn_of] at h
      cases hlen : (te.args.length == args.length) with
      | false => simp [hlen, MBool.ofBool, semInferArgsStep] at h
      | true =>
        simp only [hlen, MBool.ofBool, semInferArgsStep, ← DepSet.ofNat_zero, bind, Option.bind] at h
        cases ha : semInferArgsGo? (ofSemCtx te.args) (ofSemExprList args) stt (ofSemCtx ctx) (DepSet.ofNat 0) with
        | none => simp [ha] at h
        | some dr =>
          rw [ha] at h
          cases dr with
          | err _ => simp [semInferRetFn] at h
          | ok dv =>
            simp only [semInferRetFn, Option.some.injEq, M0SemTyped.ok.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨vn, rfl, hargs⟩ := semInferArgsGo?_refine hstt ctx args te.args 0 dv ha
            exact ⟨te.retSort, vn, rfl, rfl, by simp [semInfer, ht, hlen, hargs, MBool.toBool]⟩
termination_by structural e => e

theorem semInferArgsGo?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (args : List SemExpr) (formals : SemCtx) (acc : Nat) (res : DepSet),
      semInferArgsGo? (ofSemCtx formals) (ofSemExprList args) stt (ofSemCtx ctx) (DepSet.ofNat acc) =
        some (.ok res) →
      ∃ vn, res = DepSet.ofNat vn ∧ semInferArgs terms ctx args formals acc = some vn
  | [], [], acc, res, h => by
    simp only [ofSemCtx, ofSemExprList, semInferArgsGo?, Option.some.injEq, M0SemDepRes.ok.injEq] at h
    exact ⟨acc, h.symm, rfl⟩
  | [], _ :: _, _, _, h => by simp [ofSemCtx, ofSemExprList, semInferArgsGo?] at h
  | _ :: _, [], _, _, h => by simp [ofSemCtx, ofSemExprList, semInferArgsGo?] at h
  | a :: aRest, b :: fRest, acc, res, h => by
    simp only [ofSemCtx, ofSemExprList, semInferArgsGo?, bind, Option.bind] at h
    cases hi : semInferM? stt (ofSemCtx ctx) (ofSemExpr a) with
    | none => simp [hi] at h
    | some tr =>
      rw [hi] at h
      cases tr with
      | err _ => simp [semInferArgsOneStep] at h
      | ok s bnd vars =>
        obtain ⟨sn, vn, rfl, rfl, ha⟩ := semInferM?_refine hstt ctx a s bnd vars hi
        have hbf : bnd = MBool.ofBool bnd.toBool := (MBool.ofBool_toBool bnd).symm
        simp only [semInferArgsOneStep] at h
        rw [hbf, semFitsBinderFn_of] at h
        cases hfit : semFitsBinder b a sn bnd.toBool with
        | false => simp [hfit, MBool.ofBool, semInferArgsFitStep] at h
        | true =>
          simp only [hfit, MBool.ofBool, semInferArgsFitStep, dsOrFn_ofNat] at h
          obtain ⟨vout, rfl, htail⟩ := semInferArgsGo?_refine hstt ctx aRest fRest (acc ||| vn) res h
          exact ⟨vout, rfl, by simp [semInferArgs, ha, hfit, htail]⟩
termination_by structural args => args
end

theorem semCheckStmtM?_refine {st : M0Table} {sorts : List SortInfo} (hst : SortTableRel st sorts)
    {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) (e : SemExpr)
    (h : semCheckStmtM? st stt (ofSemCtx ctx) (ofSemExpr e) = some .ok) :
    semCheckStmt sorts terms ctx e = true := by
  simp only [semCheckStmtM?, bind, Option.bind] at h
  cases hi : semInferM? stt (ofSemCtx ctx) (ofSemExpr e) with
  | none => simp [hi] at h
  | some tr =>
    rw [hi] at h
    cases tr with
    | err _ => simp [semCheckStmtM1Fn] at h
    | ok s bnd vars =>
      obtain ⟨sn, vn, rfl, rfl, ha⟩ := semInferM?_refine hstt ctx e s bnd vars hi
      simp only [semCheckStmtM1Fn, hst.2 sn, semCheckStmt, ha] at h ⊢
      cases hs : sorts[sn]? with
      | none => simp [hs, mmbSortProvableFn, semCheckStmtM2Fn] at h
      | some info =>
        rw [hs] at h
        cases hp : info.provable <;>
          simp [ofSortInfo, hp, MBool.ofBool, mmbSortProvableFn, semCheckStmtM2Fn] at h ⊢

theorem semCheckStmtsM?_refine {st : M0Table} {sorts : List SortInfo} (hst : SortTableRel st sorts)
    {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (es : List SemExpr),
      semCheckStmtsM? st stt (ofSemCtx ctx) (ofSemExprList es) = some .ok →
      semCheckStmts sorts terms ctx es = true
  | [], _ => rfl
  | e :: rest, h => by
    simp only [ofSemExprList, semCheckStmtsM?, bind, Option.bind] at h
    cases hc : semCheckStmtM? st stt (ofSemCtx ctx) (ofSemExpr e) with
    | none => simp [hc] at h
    | some br =>
      rw [hc] at h
      cases br with
      | err _ => simp [semCheckStmtsM1Step] at h
      | ok =>
        simp only [semCheckStmtsM1Step] at h
        simp only [semCheckStmts, Bool.and_eq_true]
        exact ⟨semCheckStmtM?_refine hst hstt ctx e hc, semCheckStmtsM?_refine hst hstt ctx rest h⟩

theorem semFvSelImgs?_of (deps : Nat) (bimgs : List (Nat × Nat)) :
    semFvSelImgs? (DepSet.ofNat deps) (ofSemBImgList bimgs) =
      some (DepSet.ofNat (semFvSelImgs deps bimgs)) := by
  induction bimgs with
  | nil => simp [ofSemBImgList, semFvSelImgs?, semFvSelImgs, DepSet.ofNat_zero]
  | cons p rest ih =>
    rcases p with ⟨pos, img⟩
    simp only [ofSemBImgList, ofSemBImg, semFvSelImgs?, dsSingle?_ofNat,
      dsDisjointFn_ofNat, semFvSelImgs, bind, Option.bind]
    cases hd : dsDisjointMask deps (2 ^ pos) with
    | true =>
      simp only [MBool.ofBool, semFvSelImgsGStep, ↓reduceIte]
      exact ih
    | false =>
      simp only [MBool.ofBool, semFvSelImgsGStep, Bool.false_eq_true, ↓reduceIte,
        dsSingle?_ofNat, ih, dsOrFn_ofNat, bind, Option.bind]

theorem semFvBimgs?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (formals : SemCtx) (args : List SemExpr) (pos bmask : Nat)
      (bimgs : M0SemBImgList) (bmOut : DepSet),
      semFvBimgs? (ofSemCtx formals) (ofSemExprList args) stt (ofSemCtx ctx)
        (MM0Nat.ofNat pos) (DepSet.ofNat bmask) = some (.ok bimgs bmOut) →
      ∃ bimgs' bm', bimgs = ofSemBImgList bimgs' ∧ bmOut = DepSet.ofNat bm' ∧
        semFvBimgs terms ctx formals args pos bmask = some (bimgs', bm')
  | [], [], _, bmask, bimgs, bmOut, h => by
    simp only [ofSemCtx, ofSemExprList, semFvBimgs?, Option.some.injEq, M0SemBImgsRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], bmask, rfl, rfl, rfl⟩
  | .bound ts :: fRest, .var img :: aRest, pos, bmask, bimgs, bmOut, h => by
    simp only [ofSemCtx, ofSemBinder, ofSemExprList, ofSemExpr, semFvBimgs?,
      sbsNth?_ofSemCtx, bind, Option.bind] at h
    cases hc : ctx[img]? with
    | none => simp [hc, semFvBimgsBndStep] at h
    | some cb =>
      rw [hc] at h
      cases cb with
      | reg _ _ => simp [semFvBimgsBndStep] at h
      | bound s =>
        simp only [semFvBimgsBndStep, natEqFn_ofNat] at h
        cases hseq : decide (s = ts) with
        | false => simp [hseq, MBool.ofBool, semFvBimgsBnd2Step] at h
        | true =>
          have hsEq : (s == ts) = true := by simpa [beq_iff_eq] using of_decide_eq_true hseq
          simp only [hseq, MBool.ofBool, semFvBimgsBnd2Step, dsSingle?_ofNat, bind, Option.bind,
            dsOrFn_ofNat, natIncFn_ofNat] at h
          cases hrec : semFvBimgs? (ofSemCtx fRest) (ofSemExprList aRest) stt (ofSemCtx ctx)
              (MM0Nat.ofNat (pos + 1)) (DepSet.ofNat (bmask ||| 2 ^ pos)) with
          | none => simp [hrec] at h
          | some r1 =>
            rw [hrec] at h
            cases r1 with
            | err _ => simp [semFvBimgsConsFn] at h
            | ok bi1 bm1 =>
              simp only [semFvBimgsConsFn, Option.some.injEq, M0SemBImgsRes.ok.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨bi', bm', rfl, rfl, htail⟩ :=
                semFvBimgs?_refine hstt ctx fRest aRest (pos + 1) (bmask ||| 2 ^ pos) bi1 bm1 hrec
              exact ⟨(pos, img) :: bi', bm', rfl, rfl, by simp [semFvBimgs, hc, hsEq, htail]⟩
  | .bound _ :: _, .app _ _ :: _, _, _, _, _, h => by
    simp [ofSemCtx, ofSemBinder, ofSemExprList, ofSemExpr, semFvBimgs?] at h
  | .reg ts td :: fRest, a :: aRest, pos, bmask, bimgs, bmOut, h => by
    simp only [ofSemCtx, ofSemBinder, ofSemExprList, semFvBimgs?, bind, Option.bind] at h
    cases hi : semInferM? stt (ofSemCtx ctx) (ofSemExpr a) with
    | none => simp [hi] at h
    | some tr =>
      rw [hi] at h
      cases tr with
      | err _ => simp [semFvBimgsRegStep] at h
      | ok s bnd vars =>
        obtain ⟨sn, vn, rfl, rfl, ha⟩ := semInferM?_refine hstt ctx a s bnd vars hi
        simp only [semFvBimgsRegStep, natEqFn_ofNat] at h
        cases hseq : decide (sn = ts) with
        | false => simp [hseq, MBool.ofBool, semFvBimgsReg2Step] at h
        | true =>
          have hsEq : (sn == ts) = true := by simpa [beq_iff_eq] using of_decide_eq_true hseq
          simp only [hseq, MBool.ofBool, semFvBimgsReg2Step, natIncFn_ofNat] at h
          obtain ⟨bi', bm', rfl, rfl, htail⟩ :=
            semFvBimgs?_refine hstt ctx fRest aRest (pos + 1) bmask bimgs bmOut h
          exact ⟨bi', bm', rfl, rfl, by simp [semFvBimgs, ha, hsEq, htail]⟩
  | [], _ :: _, _, _, _, _, h => by simp [ofSemCtx, ofSemExprList, semFvBimgs?] at h
  | _ :: _, [], _, _, _, _, h => by simp [ofSemCtx, ofSemExprList, semFvBimgs?] at h

mutual
theorem semFvM?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (e : SemExpr) (fv : DepSet),
      semFvM? stt (ofSemCtx ctx) (ofSemExpr e) = some (.ok fv) →
      ∃ fvn, fv = DepSet.ofNat fvn ∧ semFv terms ctx e = some fvn
  | .var idx, fv, h => by
    simp only [ofSemExpr, semFvM?, sbsNth?_ofSemCtx, bind, Option.bind] at h
    simp only [semFv]
    cases hc : ctx[idx]? with
    | none => simp [hc, semFvVar?] at h
    | some b =>
      rw [hc] at h
      cases b with
      | bound s =>
        simp only [ofSemBinder, semFvVar?, dsSingle?_ofNat, bind, Option.bind,
          Option.some.injEq, M0SemDepRes.ok.injEq] at h
        exact ⟨2 ^ idx, h.symm, rfl⟩
      | reg s d =>
        simp only [ofSemBinder, semFvVar?, Option.some.injEq, M0SemDepRes.ok.injEq] at h
        exact ⟨d, h.symm, rfl⟩
  | .app tid args, fv, h => by
    simp only [ofSemExpr, semFvM?] at h
    have hte := hstt tid
    cases ht : terms[tid]? with
    | none => rw [ht] at hte; simp [hte, semFvTeStep] at h
    | some te =>
      rw [ht] at hte
      rcases hte with ⟨loc, hget⟩
      simp only [hget, ofSemTermEntry, semFvTeStep, esLenEqSbsFn_of] at h
      cases hlen : (te.args.length == args.length) with
      | false => simp [hlen, MBool.ofBool, semFvAppStep] at h
      | true =>
        simp only [hlen, MBool.ofBool, semFvAppStep, ← MM0Nat.ofNat_zero, ← DepSet.ofNat_zero,
          bind, Option.bind] at h
        cases hbi : semFvBimgs? (ofSemCtx te.args) (ofSemExprList args) stt (ofSemCtx ctx)
            (MM0Nat.ofNat 0) (DepSet.ofNat 0) with
        | none => simp [hbi] at h
        | some bir =>
          rw [hbi] at h
          cases bir with
          | err _ => simp [semFvAfterBimgsStep] at h
          | ok bimgs bmask =>
            obtain ⟨bimgs', bm', rfl, rfl, hbi'⟩ :=
              semFvBimgs?_refine hstt ctx te.args args 0 0 bimgs bmask hbi
            simp only [semFvAfterBimgsStep, dsSubsetFn_ofNat] at h
            cases hsub : dsSubsetMask te.retDeps bm' with
            | false => simp [hsub, MBool.ofBool, semFvAfterRetStep] at h
            | true =>
              simp only [hsub, MBool.ofBool, semFvAfterRetStep, ← DepSet.ofNat_zero, bind, Option.bind] at h
              cases hc : semFvContribs? (ofSemCtx te.args) (ofSemExprList args) (ofSemBImgList bimgs')
                  (DepSet.ofNat bm') stt (ofSemCtx ctx) (DepSet.ofNat 0) with
              | none => simp [hc] at h
              | some dr =>
                rw [hc] at h
                simp only [semFvSelImgs?_of] at h
                cases dr with
                | err _ => simp [semFvFinishFn] at h
                | ok contrib =>
                  simp only [semFvFinishFn, Option.some.injEq, M0SemDepRes.ok.injEq] at h
                  obtain ⟨cn, rfl, hc'⟩ :=
                    semFvContribs?_refine hstt ctx args te.args bimgs' bm' 0 contrib hc
                  rw [dsOrFn_ofNat] at h
                  exact ⟨cn ||| semFvSelImgs te.retDeps bimgs', h.symm,
                    by simp [semFv, ht, hlen, hbi', hsub, hc']⟩
termination_by structural e => e

theorem semFvContribs?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (args : List SemExpr) (formals : SemCtx) (bimgs : List (Nat × Nat)) (bmask acc : Nat)
      (res : DepSet),
      semFvContribs? (ofSemCtx formals) (ofSemExprList args) (ofSemBImgList bimgs)
        (DepSet.ofNat bmask) stt (ofSemCtx ctx) (DepSet.ofNat acc) = some (.ok res) →
      ∃ cn, res = DepSet.ofNat cn ∧ semFvContribs terms ctx args formals bimgs bmask acc = some cn
  | [], [], _, _, acc, res, h => by
    simp only [ofSemCtx, ofSemExprList, semFvContribs?, Option.some.injEq, M0SemDepRes.ok.injEq] at h
    exact ⟨acc, h.symm, rfl⟩
  | _ :: aRest, .bound _ :: fRest, bimgs, bmask, acc, res, h => by
    simp only [ofSemCtx, ofSemBinder, ofSemExprList, semFvContribs?] at h
    exact semFvContribs?_refine hstt ctx aRest fRest bimgs bmask acc res h
  | a :: aRest, .reg _ td :: fRest, bimgs, bmask, acc, res, h => by
    simp only [ofSemCtx, ofSemBinder, ofSemExprList, semFvContribs?, dsSubsetFn_ofNat] at h
    cases hsub : dsSubsetMask td bmask with
    | false => simp [hsub, MBool.ofBool, semFvContribsRegStep] at h
    | true =>
      simp only [hsub, MBool.ofBool, semFvContribsRegStep, bind, Option.bind] at h
      cases hfa : semFvM? stt (ofSemCtx ctx) (ofSemExpr a) with
      | none => simp [hfa] at h
      | some dr =>
        rw [hfa] at h
        cases dr with
        | err _ => simp [semFvContribsFvStep] at h
        | ok fv =>
          obtain ⟨fvn, rfl, hfa'⟩ := semFvM?_refine hstt ctx a fv hfa
          simp only [semFvContribsFvStep, semFvSelImgs?_of, bind, Option.bind,
            dsAndnotFn_ofNat, dsOrFn_ofNat] at h
          obtain ⟨cn, rfl, htail⟩ :=
            semFvContribs?_refine hstt ctx aRest fRest bimgs bmask
              (acc ||| bitAndnot fvn (semFvSelImgs td bimgs)) res h
          exact ⟨cn, rfl, by simp [semFvContribs, hsub, hfa', htail]⟩
  | [], _ :: _, _, _, _, _, h => by simp [ofSemCtx, ofSemExprList, semFvContribs?] at h
  | _ :: _, [], _, _, _, _, h => by simp [ofSemCtx, ofSemExprList, semFvContribs?] at h
termination_by structural args => args
end

mutual
theorem semSubst?_refine (vals : List SemExpr) :
    ∀ (e : SemExpr) (r : M0Expr),
      semSubst? (ofSemExprList vals) (ofSemExpr e) = some (.ok r) →
      ∃ r', r = ofSemExpr r' ∧ semSubst vals e = some r'
  | .var idx, r, h => by
    simp only [ofSemExpr, semSubst?, esNth?_ofSemExprList, bind, Option.bind] at h
    simp only [semSubst]
    cases hv : vals[idx]? with
    | none => simp [hv, semSubstVarFn] at h
    | some v =>
      simp only [hv, semSubstVarFn, Option.some.injEq, M0SemExprRes.ok.injEq] at h
      exact ⟨v, h.symm, rfl⟩
  | .app tid args, r, h => by
    simp only [ofSemExpr, semSubst?, bind, Option.bind] at h
    cases ha : semSubstList? (ofSemExprList vals) (ofSemExprList args) with
    | none => simp [ha] at h
    | some sr =>
      rw [ha] at h
      cases sr with
      | err _ => simp [semSubstAppFn] at h
      | ok args' =>
        simp only [semSubstAppFn, Option.some.injEq, M0SemExprRes.ok.injEq] at h
        obtain ⟨as', rfl, ha'⟩ := semSubstList?_refine vals args args' ha
        exact ⟨.app tid as', h.symm, by simp [semSubst, ha']⟩
termination_by structural e => e

theorem semSubstList?_refine (vals : List SemExpr) :
    ∀ (es : List SemExpr) (r : M0ExprList),
      semSubstList? (ofSemExprList vals) (ofSemExprList es) = some (.ok r) →
      ∃ r', r = ofSemExprList r' ∧ semSubstList vals es = some r'
  | [], r, h => by
    simp only [ofSemExprList, semSubstList?, Option.some.injEq, M0SemExprsRes.ok.injEq] at h
    exact ⟨[], h.symm, rfl⟩
  | a :: rest, r, h => by
    simp only [ofSemExprList, semSubstList?, bind, Option.bind] at h
    cases ha : semSubst? (ofSemExprList vals) (ofSemExpr a) with
    | none => simp [ha] at h
    | some sr =>
      rw [ha] at h
      cases sr with
      | err _ => simp [semSubstList1Step] at h
      | ok a' =>
        obtain ⟨a'', rfl, ha'⟩ := semSubst?_refine vals a a' ha
        simp only [semSubstList1Step, bind, Option.bind] at h
        cases hr : semSubstList? (ofSemExprList vals) (ofSemExprList rest) with
        | none => simp [hr] at h
        | some srs =>
          rw [hr] at h
          cases srs with
          | err _ => simp [semSubstList2Fn] at h
          | ok rs' =>
            simp only [semSubstList2Fn, Option.some.injEq, M0SemExprsRes.ok.injEq] at h
            obtain ⟨rs'', rfl, hr'⟩ := semSubstList?_refine vals rest rs' hr
            exact ⟨a'' :: rs'', h.symm, by simp [semSubstList, ha', hr']⟩
termination_by structural es => es
end

/-! ## Section 6: Admissibility, Fresh Dummies, Conversions, and Proof Witnesses -/

theorem semInferListM?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (es : List SemExpr) (infos : M0SemArgInfoList),
      semInferListM? stt (ofSemCtx ctx) (ofSemExprList es) = some (.ok infos) →
      ∃ infos', infos = ofSemArgInfoList infos' ∧ semInferList terms ctx es = some infos'
  | [], infos, h => by
    simp only [ofSemExprList, semInferListM?, Option.some.injEq, M0SemInfosRes.ok.injEq] at h
    exact ⟨[], h.symm, rfl⟩
  | e :: rest, infos, h => by
    simp only [ofSemExprList, semInferListM?, bind, Option.bind] at h
    cases hi : semInferM? stt (ofSemCtx ctx) (ofSemExpr e) with
    | none => simp [hi] at h
    | some tr =>
      rw [hi] at h
      cases tr with
      | err _ => simp [semInferList1Step] at h
      | ok s bnd vars =>
        obtain ⟨sn, vn, rfl, rfl, ha⟩ := semInferM?_refine hstt ctx e s bnd vars hi
        simp only [semInferList1Step, bind, Option.bind] at h
        cases hr : semInferListM? stt (ofSemCtx ctx) (ofSemExprList rest) with
        | none => simp [hr] at h
        | some ir =>
          rw [hr] at h
          cases ir with
          | err _ => simp [semInferList2Fn] at h
          | ok tail =>
            simp only [semInferList2Fn, Option.some.injEq, M0SemInfosRes.ok.injEq] at h
            obtain ⟨tail', rfl, hr'⟩ := semInferListM?_refine hstt ctx rest tail hr
            refine ⟨⟨e, sn, bnd.toBool, vn⟩ :: tail', ?_, by simp [semInferList, ha, hr']⟩
            rw [← h]; simp [ofSemArgInfoList, ofSemArgInfo]

theorem semCheckArgsInfoGo?_refine :
    ∀ (formals : SemCtx) (infos : List SemArgInfo) (acc : Nat) (vars : DepSet) (es : M0ExprList),
      semCheckArgsInfoGo? (ofSemCtx formals) (ofSemArgInfoList infos) (DepSet.ofNat acc) =
        some (.ok vars es) →
      ∃ vn es', vars = DepSet.ofNat vn ∧ es = ofSemExprList es' ∧
        semCheckArgsInfoGo formals infos acc = some (vn, es')
  | [], [], acc, vars, es, h => by
    simp only [ofSemCtx, ofSemArgInfoList, semCheckArgsInfoGo?, Option.some.injEq,
      M0SemArgsDepRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨acc, [], rfl, rfl, rfl⟩
  | [], _ :: _, _, _, _, h => by simp [ofSemCtx, ofSemArgInfoList, semCheckArgsInfoGo?] at h
  | _ :: _, [], _, _, _, h => by simp [ofSemCtx, ofSemArgInfoList, semCheckArgsInfoGo?] at h
  | b :: fRest, info :: iRest, acc, vars, es, h => by
    simp only [ofSemCtx, ofSemArgInfoList, ofSemArgInfo, semCheckArgsInfoGo?,
      semFitsBinderFn_of] at h
    cases hfit : semFitsBinder b info.expr info.sort info.bound with
    | false => simp [hfit, MBool.ofBool, semCheckArgsInfoStepStep] at h
    | true =>
      simp only [hfit, MBool.ofBool, semCheckArgsInfoStepStep, dsOrFn_ofNat, bind, Option.bind] at h
      cases hr : semCheckArgsInfoGo? (ofSemCtx fRest) (ofSemArgInfoList iRest)
          (DepSet.ofNat (acc ||| info.vars)) with
      | none => simp [hr] at h
      | some r1 =>
        rw [hr] at h
        cases r1 with
        | err _ => simp [semCheckArgsInfoConsFn] at h
        | ok v1 es1 =>
          simp only [semCheckArgsInfoConsFn, Option.some.injEq, M0SemArgsDepRes.ok.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨vn, es', rfl, rfl, htail⟩ :=
            semCheckArgsInfoGo?_refine fRest iRest (acc ||| info.vars) v1 es1 hr
          exact ⟨vn, info.expr :: es', rfl, rfl, by simp [semCheckArgsInfoGo, hfit, htail]⟩

theorem semCheckArgsInfo?_refine (formals : SemCtx) (infos : List SemArgInfo)
    (vars : DepSet) (es : M0ExprList)
    (h : semCheckArgsInfo? (ofSemCtx formals) (ofSemArgInfoList infos) = some (.ok vars es)) :
    ∃ vn es', vars = DepSet.ofNat vn ∧ es = ofSemExprList es' ∧
      semCheckArgsInfo formals infos = some (vn, es') := by
  simp only [semCheckArgsInfo?, saisLenEqSbsFn_of] at h
  cases hlen : (formals.length == infos.length) with
  | false => simp [hlen, MBool.ofBool, semCheckArgsInfoG?] at h
  | true =>
    simp only [hlen, MBool.ofBool, semCheckArgsInfoG?, ← DepSet.ofNat_zero] at h
    obtain ⟨vn, es', rfl, rfl, hgo⟩ := semCheckArgsInfoGo?_refine formals infos 0 vars es h
    exact ⟨vn, es', rfl, rfl, by simp [semCheckArgsInfo, hlen, hgo]⟩

private theorem semZipEntries?_of (formals : SemCtx) (infos : List SemArgInfo) (pos : Nat)
    (hlen : formals.length = infos.length) :
    semZipEntries? (ofSemCtx formals) (ofSemArgInfoList infos) (MM0Nat.ofNat pos) =
      some (ofSemEntryList ((formals.zip infos).zipIdx pos)) := by
  induction formals generalizing infos pos with
  | nil =>
    cases infos with
    | nil => simp [ofSemCtx, ofSemArgInfoList, semZipEntries?, ofSemEntryList]
    | cons _ _ => simp at hlen
  | cons b fRest ih =>
    cases infos with
    | nil => simp at hlen
    | cons info iRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ofSemCtx, ofSemArgInfoList, semZipEntries?, natIncFn_ofNat, ih iRest (pos + 1) hlen,
        List.zip_cons_cons, List.zipIdx_cons, ofSemEntryList, ofSemEntry,
        bind, Option.bind]

private theorem semDvPair?_of (fbPos tbBit : Nat) (entry : SemEntry) :
    semDvPair? (MM0Nat.ofNat fbPos) (DepSet.ofNat tbBit) (ofSemEntry entry) =
      some (MBool.ofBool (semDvPair fbPos tbBit entry)) := by
  rcases entry with ⟨⟨b, info⟩, pos⟩
  cases b with
  | bound s =>
    simp only [ofSemEntry, ofSemBinder, ofSemArgInfo, semDvPair?, natEqFn_ofNat, semDvPair]
    cases heq : decide (pos = fbPos) with
    | true =>
      have hbeq : (pos == fbPos) = true := by simpa [beq_iff_eq] using of_decide_eq_true heq
      simp [hbeq, MBool.ofBool, semDvPairBndFn]
    | false =>
      have hbeq : (pos == fbPos) = false := by
        cases h : (pos == fbPos) with
        | false => rfl
        | true => exact absurd (decide_eq_true (beq_iff_eq.mp h)) (by rw [heq]; decide)
      simp [hbeq, MBool.ofBool, semDvPairBndFn, dsDisjointFn_ofNat]
  | reg s deps =>
    simp only [ofSemEntry, ofSemBinder, ofSemArgInfo, semDvPair?, dsSingle?_ofNat,
      dsDisjointFn_ofNat, semDvPair, bind, Option.bind]
    cases hd : dsDisjointMask deps (2 ^ fbPos) with
    | true => simp [MBool.ofBool, semDvPairRegFn, dsDisjointFn_ofNat]
    | false => simp [MBool.ofBool, semDvPairRegFn]

private theorem semDvRow?_of (fbPos tbBit : Nat) (all : List SemEntry) :
    semDvRow? (MM0Nat.ofNat fbPos) (DepSet.ofNat tbBit) (ofSemEntryList all) =
      some (MBool.ofBool (semDvRow fbPos tbBit all)) := by
  induction all with
  | nil => rfl
  | cons e rest ih =>
    simp only [ofSemEntryList, semDvRow?, semDvPair?_of, ih, semDvRow,
      boolAndFn_eq_ofBool, MBool.toBool_ofBool, bind, Option.bind]

private theorem semDvAll?_of (all cur : List SemEntry) :
    semDvAll? (ofSemEntryList cur) (ofSemEntryList all) =
      some (MBool.ofBool (semDvAll all cur)) := by
  induction cur with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨⟨b, info⟩, pos⟩
    cases b with
    | reg s d =>
      simpa [ofSemEntryList, ofSemEntry, ofSemBinder, semDvAll?, semDvAll] using ih
    | bound s =>
      cases he : info.expr with
      | app _ _ =>
        simp [ofSemEntryList, ofSemEntry, ofSemBinder, ofSemArgInfo, he, ofSemExpr,
          semDvAll?, semDvAll, MBool.ofBool]
      | var x =>
        simp only [ofSemEntryList, ofSemEntry, ofSemBinder, ofSemArgInfo, he, ofSemExpr,
          semDvAll?, dsSingle?_ofNat, semDvRow?_of, ih, semDvAll,
          boolAndFn_eq_ofBool, MBool.toBool_ofBool, bind, Option.bind]

theorem semCheckAdmissibleInfos?_refine (formals : SemCtx) (infos : List SemArgInfo)
    (vars : DepSet) (es : M0ExprList)
    (h : semCheckAdmissibleInfos? (ofSemCtx formals) (ofSemArgInfoList infos) = some (.ok vars es)) :
    ∃ vn es', vars = DepSet.ofNat vn ∧ es = ofSemExprList es' ∧
      semCheckAdmissibleInfos formals infos = some (vn, es') := by
  simp only [semCheckAdmissibleInfos?, bind, Option.bind] at h
  cases ha : semCheckArgsInfo? (ofSemCtx formals) (ofSemArgInfoList infos) with
  | none => simp [ha] at h
  | some sadr =>
    rw [ha] at h
    cases sadr with
    | err _ => simp [semCheckAdmissibleInfosDv?] at h
    | ok v1 es1 =>
      obtain ⟨vn, es', rfl, rfl, ha'⟩ := semCheckArgsInfo?_refine formals infos v1 es1 ha
      have hlen : formals.length = infos.length := by
        unfold semCheckArgsInfo at ha'
        cases hl : (formals.length == infos.length) with
        | false => simp [hl] at ha'
        | true => exact beq_iff_eq.mp hl
      simp only [semCheckAdmissibleInfosDv?, ← MM0Nat.ofNat_zero, semZipEntries?_of _ _ _ hlen,
        bind, Option.bind, semDvAll?_of] at h
      cases hdv : semDvAll (semZipEntries formals infos) (semZipEntries formals infos) with
      | false =>
        unfold semZipEntries at hdv
        simp [hdv, MBool.ofBool, semCheckAdmissibleInfosGFn] at h
      | true =>
        unfold semZipEntries at hdv
        simp only [hdv, MBool.ofBool, semCheckAdmissibleInfosGFn, Option.some.injEq,
          M0SemArgsDepRes.ok.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨vn, es', rfl, rfl, by simp [semCheckAdmissibleInfos, ha', semZipEntries, hdv]⟩

theorem semCfdGo?_refine (ctx : SemCtx) :
    ∀ (dummies imgs : List Nat) (usedVars : Nat),
      semCfdGo? (ofSemCtx ctx) (ofNatList dummies) (ofNatList imgs) (DepSet.ofNat usedVars) = some .ok →
      semCfdGo ctx dummies imgs usedVars = true
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [ofNatList, semCfdGo?] at h
  | _ :: _, [], _, h => by simp [ofNatList, semCfdGo?] at h
  | dsort :: dRest, p :: iRest, usedVars, h => by
    simp only [ofNatList, semCfdGo?, sbsNth?_ofSemCtx, bind, Option.bind] at h
    cases hc : ctx[p]? with
    | none => simp [hc, semCfdObStep] at h
    | some b =>
      rw [hc] at h
      cases b with
      | reg _ _ => simp [ofSemBinder, semCfdObStep] at h
      | bound s =>
        simp only [ofSemBinder, semCfdObStep, natEqFn_ofNat, dsSingle?_ofNat, bind, Option.bind,
          dsDisjointFn_ofNat] at h
        cases hseq : decide (s = dsort) with
        | false => simp [hseq, MBool.ofBool, semCfdChkStep] at h
        | true =>
          have hsEq : (s == dsort) = true := by simpa [beq_iff_eq] using of_decide_eq_true hseq
          cases hfr : dsDisjointMask usedVars (2 ^ p) with
          | false => simp [hseq, hfr, MBool.ofBool, semCfdChkStep] at h
          | true =>
            simp only [hseq, hfr, MBool.ofBool, semCfdChkStep, dsOrFn_ofNat] at h
            have htail := semCfdGo?_refine ctx dRest iRest (usedVars ||| 2 ^ p) h
            simp [semCfdGo, hc, hsEq, hfr, htail]

theorem semCheckFreshDummies?_refine (ctx : SemCtx) (dummies imgs : List Nat) (usedVars : Nat)
    (h : semCheckFreshDummies? (ofSemCtx ctx) (ofNatList dummies) (ofNatList imgs)
          (DepSet.ofNat usedVars) = some .ok) :
    semCheckFreshDummies ctx dummies imgs usedVars = true := by
  simp only [semCheckFreshDummies?, nlLenEqFn_of] at h
  cases hlen : (dummies.length == imgs.length) with
  | false => simp [hlen, MBool.ofBool, semCfdLen?] at h
  | true =>
    simp only [hlen, MBool.ofBool, semCfdLen?] at h
    simp [semCheckFreshDummies, hlen, semCfdGo?_refine ctx dummies imgs usedVars h]

mutual
theorem semConvCheckM?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (c : SemConv) (l r : M0Expr) (s : MM0Nat),
      semConvCheckM? stt (ofSemCtx ctx) (ofSemConv c) = some (.ok l r s) →
      ∃ l' r' sn, l = ofSemExpr l' ∧ r = ofSemExpr r' ∧ s = MM0Nat.ofNat sn ∧
        semConvCheck terms ctx c = some (l', r', sn)
  | .refl e, l, r, s, h => by
    simp only [ofSemConv, semConvCheckM?, bind, Option.bind] at h
    cases hi : semInferM? stt (ofSemCtx ctx) (ofSemExpr e) with
    | none => simp [hi] at h
    | some tr =>
      rw [hi] at h
      cases tr with
      | err _ => simp [semConvCheckReflFn] at h
      | ok se be ve =>
        obtain ⟨sn, vn, rfl, rfl, ha⟩ := semInferM?_refine hstt ctx e se be ve hi
        simp only [semConvCheckReflFn, Option.some.injEq, M0SemConvRes.ok.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨e, e, sn, rfl, rfl, rfl, by simp [semConvCheck, ha]⟩
  | .symm c, l, r, s, h => by
    simp only [ofSemConv, semConvCheckM?, bind, Option.bind] at h
    cases hc : semConvCheckM? stt (ofSemCtx ctx) (ofSemConv c) with
    | none => simp [hc] at h
    | some cr =>
      rw [hc] at h
      cases cr with
      | err _ => simp [semConvCheckSymmFn] at h
      | ok l1 r1 s1 =>
        obtain ⟨l', r', sn, rfl, rfl, rfl, hc'⟩ := semConvCheckM?_refine hstt ctx c l1 r1 s1 hc
        simp only [semConvCheckSymmFn, Option.some.injEq, M0SemConvRes.ok.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨r', l', sn, rfl, rfl, rfl, by simp [semConvCheck, hc']⟩
  | .trans c1 c2, l, r, s, h => by
    simp only [ofSemConv, semConvCheckM?, bind, Option.bind] at h
    cases h1 : semConvCheckM? stt (ofSemCtx ctx) (ofSemConv c1) with
    | none => simp [h1] at h
    | some cr1 =>
      rw [h1] at h
      cases cr1 with
      | err _ => simp [semConvCheckT1Step] at h
      | ok l1 r1 s1 =>
        obtain ⟨l1', r1', sn1, rfl, rfl, rfl, hc1⟩ := semConvCheckM?_refine hstt ctx c1 l1 r1 s1 h1
        simp only [semConvCheckT1Step] at h
        cases h2 : semConvCheckM? stt (ofSemCtx ctx) (ofSemConv c2) with
        | none => simp [h2] at h
        | some cr2 =>
          rw [h2] at h
          cases cr2 with
          | err _ => simp [semConvCheckT2Fn] at h
          | ok l2 r2 s2 =>
            obtain ⟨l2', r2', sn2, rfl, rfl, rfl, hc2⟩ := semConvCheckM?_refine hstt ctx c2 l2 r2 s2 h2
            simp only [semConvCheckT2Fn, semConvTransStepFn, exprEqFn_ofSemExpr, natEqFn_ofNat,
              boolAndFn_eq_ofBool, MBool.toBool_ofBool, bind, Option.bind] at h
            cases hok : (semExprEq r1' l2' && decide (sn1 = sn2)) with
            | false => rw [hok] at h; simp [MBool.ofBool, semConvTransGFn] at h
            | true =>
              rw [hok] at h
              simp only [MBool.ofBool, semConvTransGFn, Option.some.injEq,
                M0SemConvRes.ok.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have hok' : (semExprEq r1' l2' && (sn1 == sn2)) = true := by
                simpa [Bool.and_eq_true, beq_iff_eq] using hok
              exact ⟨l1', r2', sn1, rfl, rfl, rfl, by simp [semConvCheck, hc1, hc2, hok']⟩
  | .cong tid cs, l, r, s, h => by
    simp only [ofSemConv, semConvCheckM?] at h
    have hte := hstt tid
    cases ht : terms[tid]? with
    | none => rw [ht] at hte; simp [hte, semConvCheckCongStep] at h
    | some te =>
      rw [ht] at hte
      rcases hte with ⟨loc, hget⟩
      simp only [hget, ofSemTermEntry, semConvCheckCongStep, bind, Option.bind] at h
      cases ha : semConvCheckArgsM? stt (ofSemCtx ctx) (ofSemConvList cs) (ofSemCtx te.args) with
      | none => simp [ha] at h
      | some cgr =>
        rw [ha] at h
        cases cgr with
        | err _ => simp [semConvCheckCong2Fn] at h
        | ok ls rs =>
          simp only [semConvCheckCong2Fn, Option.some.injEq, M0SemConvRes.ok.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨ls', rs', rfl, rfl, ha'⟩ := semConvCheckArgsM?_refine hstt ctx cs te.args ls rs ha
          exact ⟨.app tid ls', .app tid rs', te.retSort, rfl, rfl, rfl,
            by simp [semConvCheck, ht, ha']⟩
  | .unfold tid args imgs, l, r, s, h => by
    simp only [ofSemConv, semConvCheckM?, bind, Option.bind] at h
    cases hi : semInferListM? stt (ofSemCtx ctx) (ofSemExprList args) with
    | none => simp [hi] at h
    | some ir =>
      rw [hi] at h
      have hte := hstt tid
      cases ht : terms[tid]? with
      | none =>
        rw [ht] at hte
        cases ir with
        | err _ => simp [semConvCheckUnf1?] at h
        | ok infos => simp [hte, semConvCheckUnf1?, semConvUnfoldTe?, semConvCheckUnf2?, bind, Option.bind] at h
      | some te =>
        rw [ht] at hte
        rcases hte with ⟨loc, hget⟩
        cases ir with
        | err _ => simp [semConvCheckUnf1?] at h
        | ok infos =>
          obtain ⟨infos', rfl, hi'⟩ := semInferListM?_refine hstt ctx args infos hi
          simp only [semConvCheckUnf1?, hget, ofSemTermEntry, bind, Option.bind] at h
          cases hbd : te.body with
          | none => simp [hbd, ofSemDefBody?, semConvUnfoldTe?, semConvCheckUnf2?] at h
          | some defb =>
            simp only [hbd, ofSemDefBody?, semConvUnfoldTe?, bind, Option.bind] at h
            cases ha : semCheckArgsInfo? (ofSemCtx te.args) (ofSemArgInfoList infos') with
            | none => simp [ha] at h
            | some sadr =>
              rw [ha] at h
              cases sadr with
              | err _ => simp [semConvUnfold1?, semConvCheckUnf2?] at h
              | ok vars argEs =>
                obtain ⟨vn, argEs', rfl, rfl, ha'⟩ :=
                  semCheckArgsInfo?_refine te.args infos' vars argEs ha
                simp only [semConvUnfold1?, bind, Option.bind] at h
                cases hfr : semCheckFreshDummies? (ofSemCtx ctx) (ofNatList defb.dummies)
                    (ofNatList imgs) (DepSet.ofNat vn) with
                | none => simp [hfr] at h
                | some br =>
                  rw [hfr] at h
                  cases br with
                  | err _ => simp [semConvUnfold2?, semConvCheckUnf2?] at h
                  | ok =>
                    have hfr' := semCheckFreshDummies?_refine ctx defb.dummies imgs vn hfr
                    simp only [semConvUnfold2?, nlMapVarFn_ofNatList, esAppendFn_ofSemExprList,
                      bind, Option.bind] at h
                    cases hsub : semSubst? (ofSemExprList (argEs' ++ imgs.map SemExpr.var))
                        (ofSemExpr defb.body) with
                    | none => simp [hsub] at h
                    | some ser =>
                      rw [hsub] at h
                      cases ser with
                      | err _ => simp [semConvUnfold3Fn, semConvCheckUnf2?] at h
                      | ok rhs =>
                        obtain ⟨rhs', rfl, hsub'⟩ :=
                          semSubst?_refine (argEs' ++ imgs.map SemExpr.var) defb.body rhs hsub
                        simp only [semConvUnfold3Fn, semConvCheckUnf2?, bind, Option.bind] at h
                        cases hinf : semInferM? stt (ofSemCtx ctx) (ofSemExpr rhs') with
                        | none => simp [hinf] at h
                        | some tr =>
                          rw [hinf] at h
                          cases tr with
                          | err _ => simp [semConvCheckUnf3Fn] at h
                          | ok rs rb rv =>
                            obtain ⟨rsn, rvn, rfl, rfl, hinf'⟩ :=
                              semInferM?_refine hstt ctx rhs' rs rb rv hinf
                            simp only [semConvCheckUnf3Fn, natEqFn_ofNat] at h
                            cases heq : decide (rsn = te.retSort) with
                            | false => simp [heq, MBool.ofBool, semConvCheckUnf4Fn] at h
                            | true =>
                              have heq' : (rsn == te.retSort) = true := by
                                simpa [beq_iff_eq] using of_decide_eq_true heq
                              simp only [heq, MBool.ofBool, semConvCheckUnf4Fn,
                                Option.some.injEq, M0SemConvRes.ok.injEq] at h
                              rcases h with ⟨rfl, rfl, rfl⟩
                              exact ⟨.app tid argEs', rhs', te.retSort, rfl, rfl, rfl,
                                by simp [semConvCheck, ht, hbd, hi', ha', hfr', hsub', hinf', heq']⟩
termination_by structural c => c

theorem semConvCheckArgsM?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    (ctx : SemCtx) :
    ∀ (cs : List SemConv) (formals : SemCtx) (ls rs : M0ExprList),
      semConvCheckArgsM? stt (ofSemCtx ctx) (ofSemConvList cs) (ofSemCtx formals) = some (.ok ls rs) →
      ∃ ls' rs', ls = ofSemExprList ls' ∧ rs = ofSemExprList rs' ∧
        semConvCheckArgs terms ctx cs formals = some (ls', rs')
  | [], [], ls, rs, h => by
    simp only [ofSemConvList, ofSemCtx, semConvCheckArgsM?, Option.some.injEq,
      M0SemCongRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], [], rfl, rfl, rfl⟩
  | [], _ :: _, _, _, h => by simp [ofSemConvList, ofSemCtx, semConvCheckArgsM?] at h
  | _ :: _, [], _, _, h => by simp [ofSemConvList, ofSemCtx, semConvCheckArgsM?] at h
  | c :: cRest, b :: fRest, ls, rs, h => by
    simp only [ofSemConvList, ofSemCtx, semConvCheckArgsM?, bind, Option.bind] at h
    cases hc : semConvCheckM? stt (ofSemCtx ctx) (ofSemConv c) with
    | none => simp [hc] at h
    | some cr =>
      rw [hc] at h
      cases cr with
      | err _ => simp [semConvCheckArgs1Step] at h
      | ok l0 r0 s0 =>
        obtain ⟨l0', r0', sn0, rfl, rfl, rfl, hc'⟩ := semConvCheckM?_refine hstt ctx c l0 r0 s0 hc
        simp only [semConvCheckArgs1Step, bind, Option.bind] at h
        cases hl : semInferM? stt (ofSemCtx ctx) (ofSemExpr l0') with
        | none => simp [hl] at h
        | some tl =>
          rw [hl] at h
          cases hr : semInferM? stt (ofSemCtx ctx) (ofSemExpr r0') with
          | none => simp [hr] at h
          | some tr =>
            rw [hr] at h
            cases tl with
            | err _ => simp [semConvCheckArgs2Step] at h
            | ok sl bl vl =>
              cases tr with
              | err _ => simp [semConvCheckArgs2Step] at h
              | ok sr br vr =>
                obtain ⟨sln, vln, rfl, rfl, hl'⟩ := semInferM?_refine hstt ctx l0' sl bl vl hl
                obtain ⟨srn, vrn, rfl, rfl, hr'⟩ := semInferM?_refine hstt ctx r0' sr br vr hr
                have hbl : bl = MBool.ofBool bl.toBool := (MBool.ofBool_toBool bl).symm
                have hbr : br = MBool.ofBool br.toBool := (MBool.ofBool_toBool br).symm
                simp only [semConvCheckArgs2Step, natEqFn_ofNat] at h
                rw [hbl, semFitsBinderFn_of, hbr, semFitsBinderFn_of] at h
                simp only [boolAndFn_eq_ofBool, MBool.toBool_ofBool] at h
                cases hok : ((decide (sn0 = sln) && semFitsBinder b l0' sln bl.toBool) &&
                    semFitsBinder b r0' srn br.toBool) with
                | false => simp [hok, MBool.ofBool, semConvCheckArgs3Step] at h
                | true =>
                  simp only [hok, MBool.ofBool, semConvCheckArgs3Step] at h
                  cases htail : semConvCheckArgsM? stt (ofSemCtx ctx) (ofSemConvList cRest)
                      (ofSemCtx fRest) with
                  | none => simp [htail] at h
                  | some cgr =>
                    rw [htail] at h
                    cases cgr with
                    | err _ => simp [semConvCheckArgs4Fn] at h
                    | ok ls1 rs1 =>
                      simp only [semConvCheckArgs4Fn, Option.some.injEq, M0SemCongRes.ok.injEq, bind, Option.bind] at h
                      rcases h with ⟨rfl, rfl⟩
                      obtain ⟨ls', rs', rfl, rfl, htail'⟩ :=
                        semConvCheckArgsM?_refine hstt ctx cRest fRest ls1 rs1 htail
                      have hok' : ((sn0 == sln) && semFitsBinder b l0' sln bl.toBool &&
                          semFitsBinder b r0' srn br.toBool) = true := by
                        simpa [Bool.and_eq_true, beq_iff_eq] using hok
                      exact ⟨l0' :: ls', r0' :: rs', rfl, rfl,
                        by simp [semConvCheckArgs, hc', hl', hr', hok', htail']⟩
termination_by structural cs => cs
end

theorem semMatchHyps?_refine (argEs : List SemExpr) :
    ∀ (thmHyps parentConcls : List SemExpr),
      semMatchHyps? (ofSemExprList argEs) (ofSemExprList thmHyps) (ofSemExprList parentConcls) =
        some .ok →
      semMatchHyps argEs thmHyps parentConcls = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ofSemExprList, semMatchHyps?] at h
  | _ :: _, [], h => by simp [ofSemExprList, semMatchHyps?] at h
  | th :: tRest, p :: pRest, h => by
    simp only [ofSemExprList, semMatchHyps?, bind, Option.bind] at h
    cases hs : semSubst? (ofSemExprList argEs) (ofSemExpr th) with
    | none => simp [hs] at h
    | some ser =>
      rw [hs] at h
      cases ser with
      | err _ => simp [semMatchHyps1Step] at h
      | ok want =>
        obtain ⟨want', rfl, hs'⟩ := semSubst?_refine argEs th want hs
        simp only [semMatchHyps1Step, exprEqFn_ofSemExpr] at h
        cases heq : semExprEq p want' with
        | false => rw [heq] at h; simp [MBool.ofBool, semMatchHyps2Step] at h
        | true =>
          rw [heq] at h
          simp only [MBool.ofBool, semMatchHyps2Step] at h
          have htail := semMatchHyps?_refine argEs tRest pRest h
          simp [semMatchHyps, hs', heq, htail]

mutual
theorem semProofCheckM?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    {kt : M0Table} {thms : List SemThmEntry} (hkt : ThmTableRel kt thms)
    (ctx : SemCtx) (hyps : List SemExpr) :
    ∀ (pw : SemProofW) (concl : M0Expr) (d : Deps),
      semProofCheckM? stt kt (ofSemCtx ctx) (ofSemExprList hyps) (ofSemProofW pw) =
        some (.ok concl d) →
      ∃ c', concl = ofSemExpr c' ∧ semProofCheck terms thms ctx hyps pw = some c'
  | .hyp idx, concl, d, h => by
    simp only [ofSemProofW, semProofCheckM?, semRowHyp?, esNth?_ofSemExprList,
      bind, Option.bind] at h
    simp only [semProofCheck]
    cases hh : hyps[idx]? with
    | none => simp [hh, semRowHypOeFn] at h
    | some e =>
      simp only [hh, semRowHypOeFn, semCheckClaimFn, Option.some.injEq, M0SemRowRes.ok.injEq] at h
      exact ⟨e, h.1.symm, rfl⟩
  | .conv c kid, concl, d, h => by
    simp only [ofSemProofW, semProofCheckM?, bind, Option.bind] at h
    cases hc : semConvCheckM? stt (ofSemCtx ctx) (ofSemConv c) with
    | none => simp [hc] at h
    | some cr =>
      rw [hc] at h
      cases cr with
      | err _ => simp [semProofCheckConv1Step] at h
      | ok l r s =>
        obtain ⟨l', r', sn, rfl, rfl, rfl, hc'⟩ := semConvCheckM?_refine hstt ctx c l r s hc
        simp only [semProofCheckConv1Step, bind, Option.bind] at h
        cases hk : semProofCheckM? stt kt (ofSemCtx ctx) (ofSemExprList hyps) (ofSemProofW kid) with
        | none => simp [hk] at h
        | some kr =>
          rw [hk] at h
          cases kr with
          | err _ => simp [semProofCheckConv2Fn] at h
          | ok pc pd =>
            obtain ⟨pc', rfl, hk'⟩ := semProofCheckM?_refine hstt hkt ctx hyps kid pc pd hk
            simp only [semProofCheckConv2Fn, semRowConvStepFn, exprEqFn_ofSemExpr] at h
            cases heq : semExprEq pc' l' with
            | false => rw [heq] at h; simp [MBool.ofBool, semRowConvStepGFn] at h
            | true =>
              rw [heq] at h
              simp only [MBool.ofBool, semRowConvStepGFn, semCheckClaimFn,
                Option.some.injEq, M0SemRowRes.ok.injEq] at h
              exact ⟨r', h.1.symm, by simp [semProofCheck, hc', hk', heq]⟩
  | .thm tid args kids, concl, d, h => by
    simp only [ofSemProofW, semProofCheckM?, bind, Option.bind] at h
    cases hi : semInferListM? stt (ofSemCtx ctx) (ofSemExprList args) with
    | none => simp [hi] at h
    | some ir =>
      rw [hi] at h
      cases ir with
      | err _ => simp [semProofCheckThm1Step] at h
      | ok infos =>
        obtain ⟨infos', rfl, hi'⟩ := semInferListM?_refine hstt ctx args infos hi
        simp only [semProofCheckThm1Step, bind, Option.bind] at h
        cases hks : semProofCheckListM? stt kt (ofSemCtx ctx) (ofSemExprList hyps)
            (ofSemProofWList kids) with
        | none => simp [hks] at h
        | some pr =>
          rw [hks] at h
          cases pr with
          | err _ => simp [semProofCheckThm2?] at h
          | ok pcs pdeps =>
            obtain ⟨pcs', rfl, hks'⟩ :=
              semProofCheckListM?_refine hstt hkt ctx hyps kids pcs pdeps hks
            simp only [semProofCheckThm2?, semRowThmStep?] at h
            have htk := hkt.2 tid
            cases hth : thms[tid]? with
            | none => rw [hth] at htk; simp [htk, semRowThmStepC?] at h
            | some ke =>
              rw [hth] at htk
              rcases htk with ⟨auth, kd, kloc, hcell⟩
              simp only [hcell, ofSemThmEntry, semRowThmStepC?, bind, Option.bind] at h
              cases hadm : semCheckAdmissibleInfos? (ofSemCtx ke.args) (ofSemArgInfoList infos') with
              | none => simp [hadm] at h
              | some sadr =>
                rw [hadm] at h
                cases sadr with
                | err _ => simp [semRowThmStep1?] at h
                | ok vars argEs =>
                  obtain ⟨vn, argEs', rfl, rfl, hadm'⟩ :=
                    semCheckAdmissibleInfos?_refine ke.args infos' vars argEs hadm
                  simp only [semRowThmStep1?, esLenEqFn_of] at h
                  cases hlen : (ke.hyps.length == pcs'.length) with
                  | false => rw [hlen] at h; simp [MBool.ofBool, semRowThmStep2?] at h
                  | true =>
                    rw [hlen] at h
                    simp only [MBool.ofBool, semRowThmStep2?, bind, Option.bind] at h
                    cases hm : semMatchHyps? (ofSemExprList argEs') (ofSemExprList ke.hyps)
                        (ofSemExprList pcs') with
                    | none => simp [hm] at h
                    | some br =>
                      rw [hm] at h
                      cases br with
                      | err _ => simp [semRowThmStep3?] at h
                      | ok =>
                        have hm' := semMatchHyps?_refine argEs' ke.hyps pcs' hm
                        simp only [semRowThmStep3?, bind, Option.bind] at h
                        cases hsub : semSubst? (ofSemExprList argEs') (ofSemExpr ke.concl) with
                        | none => simp [hsub] at h
                        | some ser =>
                          rw [hsub] at h
                          cases ser with
                          | err _ => simp [semRowThmStep4Fn] at h
                          | ok c0 =>
                            obtain ⟨c', rfl, hsub'⟩ := semSubst?_refine argEs' ke.concl c0 hsub
                            simp only [semRowThmStep4Fn, semCheckClaimFn,
                              Option.some.injEq, M0SemRowRes.ok.injEq] at h
                            exact ⟨c', h.1.symm,
                              by simp [semProofCheck, hi', hks', semRowThmStep, hth, hadm', hlen, hm', hsub']⟩
termination_by structural pw => pw

theorem semProofCheckListM?_refine {stt : M0SemTermTrie} {terms : List SemTermEntry} (hstt : SttRel stt terms)
    {kt : M0Table} {thms : List SemThmEntry} (hkt : ThmTableRel kt thms)
    (ctx : SemCtx) (hyps : List SemExpr) :
    ∀ (kids : List SemProofW) (pcs : M0ExprList) (d : Deps),
      semProofCheckListM? stt kt (ofSemCtx ctx) (ofSemExprList hyps) (ofSemProofWList kids) =
        some (.ok pcs d) →
      ∃ pcs', pcs = ofSemExprList pcs' ∧ semProofCheckList terms thms ctx hyps kids = some pcs'
  | [], pcs, d, h => by
    simp only [ofSemProofWList, semProofCheckListM?, Option.some.injEq, M0SemPwsRes.ok.injEq] at h
    exact ⟨[], h.1.symm, rfl⟩
  | k :: rest, pcs, d, h => by
    simp only [ofSemProofWList, semProofCheckListM?, bind, Option.bind] at h
    cases hk : semProofCheckM? stt kt (ofSemCtx ctx) (ofSemExprList hyps) (ofSemProofW k) with
    | none => simp [hk] at h
    | some rr =>
      rw [hk] at h
      cases rr with
      | err _ => simp [semProofCheckList1Step] at h
      | ok c0 d0 =>
        obtain ⟨c', rfl, hk'⟩ := semProofCheckM?_refine hstt hkt ctx hyps k c0 d0 hk
        simp only [semProofCheckList1Step, bind, Option.bind] at h
        cases hr : semProofCheckListM? stt kt (ofSemCtx ctx) (ofSemExprList hyps)
            (ofSemProofWList rest) with
        | none => simp [hr] at h
        | some pr =>
          rw [hr] at h
          cases pr with
          | err _ => simp [semProofCheckList2Fn] at h
          | ok cs0 ds0 =>
            obtain ⟨cs', rfl, hr'⟩ := semProofCheckListM?_refine hstt hkt ctx hyps rest cs0 ds0 hr
            simp only [semProofCheckList2Fn, Option.some.injEq, M0SemPwsRes.ok.injEq] at h
            exact ⟨c' :: cs', h.1.symm, by simp [semProofCheckList, hk', hr']⟩
termination_by structural kids => kids
end

/-! ## Section 7: End-to-End Refinement of All 5 Semantic Admissions onto `semAdmit` -/

theorem semAdmitSortFn_refines {t t' : M0Thy} {th : SemThy} (hrel : ThySemRel t th)
    (info : SortInfo) (h : semAdmitSortFn t (ofSortInfo info) = .ok t') :
    ∃ th', semAdmit th (.sort info) = some th' ∧ ThySemRel t' th' := by
  rcases hrel with ⟨st, tt, kt, ht, rfl, hst, htt, hkt⟩
  simp only [semAdmitSortFn, M0ThyRes.ok.injEq] at h
  subst h
  exact ⟨{ th with sorts := th.sorts ++ [info] }, rfl,
    _, tt, kt, ht, rfl, sortTableRel_put hst info, htt, hkt⟩

theorem semAdmitTerm?_refines {t t' : M0Thy} {th : SemThy} (hrel : ThySemRel t th)
    (args : SemCtx) (retSort retDeps : Nat) (isLocal : MBool)
    (h : semAdmitTerm? t (ofSemCtx args) (MM0Nat.ofNat retSort) (DepSet.ofNat retDeps) isLocal =
      some (.ok t')) :
    ∃ th', semAdmit th (.term args retSort retDeps) = some th' ∧ ThySemRel t' th' := by
  rcases hrel with ⟨st, tt, kt, ht, rfl, hst, htt, hkt⟩
  simp only [semAdmitTerm?, bind, Option.bind] at h
  cases hh : semCheckTermHdr? st (ofSemCtx args) (MM0Nat.ofNat retSort) (DepSet.ofNat retDeps) with
  | none => simp [hh] at h
  | some br =>
    rw [hh] at h
    cases br with
    | err _ => simp [semAdmitTermGFn] at h
    | ok =>
      have hhdr := semCheckTermHdr?_refine hst args retSort retDeps hh
      simp only [semAdmitTermGFn, Option.some.injEq, M0ThyRes.ok.injEq] at h
      subst h
      refine ⟨{ th with terms := th.terms ++ [⟨args, retSort, retDeps, none⟩] },
        by simp [semAdmit, hhdr], st, _, kt, ht, rfl, hst, ?_, hkt⟩
      simpa [ofSemTermEntry, ofSemDefBody?] using
        termTableRel_put htt ⟨args, retSort, retDeps, none⟩ isLocal

theorem semAdmitDef?_refines {t t' : M0Thy} {th : SemThy} (hrel : ThySemRel t th)
    (args : SemCtx) (retSort retDeps : Nat) (dummies : List Nat) (body : SemExpr) (isLocal : MBool)
    (h : semAdmitDef? t (ofSemCtx args) (MM0Nat.ofNat retSort) (DepSet.ofNat retDeps)
          (ofNatList dummies) (ofSemExpr body) isLocal = some (.ok t')) :
    ∃ th', semAdmit th (.defDecl args retSort retDeps dummies body) = some th' ∧ ThySemRel t' th' := by
  rcases hrel with ⟨st, tt, kt, ht, rfl, hst, htt, hkt⟩
  simp only [semAdmitDef?, bind, Option.bind] at h
  cases hh : semCheckTermHdr? st (ofSemCtx args) (MM0Nat.ofNat retSort) (DepSet.ofNat retDeps) with
  | none => simp [hh] at h
  | some br =>
    rw [hh] at h
    cases br with
    | err _ => simp [semAdmitDef1?] at h
    | ok =>
      have hhdr := semCheckTermHdr?_refine hst args retSort retDeps hh
      simp only [semAdmitDef1?] at h
      cases hd : semCheckDummiesFn st (ofNatList dummies) with
      | err _ => simp [hd, semAdmitDef2?] at h
      | ok =>
        have hdum := semCheckDummiesFn_refine hst dummies hd
        rw [hd] at h
        have hstt := semTtSnapFn_rel htt
        simp only [semAdmitDef2?, sbsOfDummiesFn_ofNatList, sbsAppendFn_ofSemCtx,
          bind, Option.bind] at h
        cases hi : semInferM? (semTtSnapFn tt) (ofSemCtx (args ++ semOfDummies dummies))
            (ofSemExpr body) with
        | none => simp [hi] at h
        | some tr =>
          rw [hi] at h
          cases tr with
          | err _ => simp [semAdmitDef3?] at h
          | ok bs bb bv =>
            obtain ⟨bsn, bvn, rfl, rfl, hi'⟩ :=
              semInferM?_refine hstt (args ++ semOfDummies dummies) body bs bb bv hi
            simp only [semAdmitDef3?, natEqFn_ofNat] at h
            cases hseq : decide (bsn = retSort) with
            | false => rw [hseq] at h; simp [MBool.ofBool, semAdmitDef4?] at h
            | true =>
              have hseq' : (bsn == retSort) = true := by
                simpa [beq_iff_eq] using of_decide_eq_true hseq
              rw [hseq] at h
              simp only [MBool.ofBool, semAdmitDef4?, bind, Option.bind] at h
              cases hfv : semFvM? (semTtSnapFn tt) (ofSemCtx (args ++ semOfDummies dummies))
                  (ofSemExpr body) with
              | none => simp [hfv] at h
              | some dr =>
                rw [hfv] at h
                cases dr with
                | err _ => simp [semAdmitDef5Fn] at h
                | ok fv =>
                  obtain ⟨fvn, rfl, hfv'⟩ :=
                    semFvM?_refine hstt (args ++ semOfDummies dummies) body fv hfv
                  simp only [semAdmitDef5Fn, dsSubsetFn_ofNat] at h
                  cases hsub : dsSubsetMask fvn retDeps with
                  | false => rw [hsub] at h; simp [MBool.ofBool, semAdmitDef6Fn] at h
                  | true =>
                    rw [hsub] at h
                    simp only [MBool.ofBool, semAdmitDef6Fn, Option.some.injEq,
                      M0ThyRes.ok.injEq] at h
                    subst h
                    refine ⟨{ th with terms := th.terms ++
                        [⟨args, retSort, retDeps, some ⟨dummies, body⟩⟩] },
                      by simp [semAdmit, hhdr, hdum, hi', hseq', hfv', hsub],
                      st, _, kt, ht, rfl, hst, ?_, hkt⟩
                    simpa [ofSemTermEntry, ofSemDefBody?] using
                      termTableRel_put htt ⟨args, retSort, retDeps, some ⟨dummies, body⟩⟩ isLocal

theorem semAdmitAxiom?_refines {t t' : M0Thy} {th : SemThy} (hrel : ThySemRel t th)
    (args : SemCtx) (hyps : List SemExpr) (concl : SemExpr) (isLocal : MBool)
    (h : semAdmitAxiom? t (ofSemCtx args) (ofSemExprList hyps) (ofSemExpr concl) isLocal =
      some (.ok t')) :
    ∃ th', semAdmit th (.axiomDecl args hyps concl) = some th' ∧ ThySemRel t' th' := by
  rcases hrel with ⟨st, tt, kt, ht, rfl, hst, htt, hkt⟩
  simp only [semAdmitAxiom?, bind, Option.bind] at h
  cases hc : semCheckCtx? st (ofSemCtx args) with
  | none => simp [hc] at h
  | some br1 =>
    rw [hc] at h
    cases br1 with
    | err _ => simp [semAdmitAxiom1?] at h
    | ok =>
      have hctx := semCheckCtx?_refine hst args hc
      have hstt := semTtSnapFn_rel htt
      simp only [semAdmitAxiom1?, bind, Option.bind] at h
      cases hhs : semCheckStmtsM? st (semTtSnapFn tt) (ofSemCtx args) (ofSemExprList hyps) with
      | none => simp [hhs] at h
      | some br2 =>
        rw [hhs] at h
        cases br2 with
        | err _ => simp [semAdmitAxiom2?] at h
        | ok =>
          have hhyps := semCheckStmtsM?_refine hst hstt args hyps hhs
          simp only [semAdmitAxiom2?, bind, Option.bind] at h
          cases hcl : semCheckStmtM? st (semTtSnapFn tt) (ofSemCtx args) (ofSemExpr concl) with
          | none => simp [hcl] at h
          | some br3 =>
            rw [hcl] at h
            cases br3 with
            | err _ => simp [semAdmitAxiom3Fn] at h
            | ok =>
              have hconcl := semCheckStmtM?_refine hst hstt args concl hcl
              simp only [semAdmitAxiom3Fn, Option.some.injEq, M0ThyRes.ok.injEq] at h
              subst h
              refine ⟨{ th with thms := th.thms ++ [⟨args, hyps, concl⟩] },
                by simp [semAdmit, hctx, hhyps, hconcl],
                st, tt, _, ht, rfl, hst, htt, ?_⟩
              simpa [ofSemThmEntry] using
                thmTableRel_put hkt ⟨args, hyps, concl⟩ .axiomK
                  ⟨RuleModuleHoleSoundness.nsSingle (tblNextFn kt), .nil⟩ isLocal

theorem semAdmitThm_refines {t t' : M0Thy} {th : SemThy} (hrel : ThySemRel t th)
    (args : SemCtx) (hyps : List SemExpr) (concl : SemExpr)
    (dummies : List Nat) (proof : SemProofW) (isLocal : MBool)
    (h : SemAdmitThm t (ofSemCtx args) (ofSemExprList hyps) (ofSemExpr concl)
          (ofNatList dummies) (ofSemProofW proof) isLocal (.ok t')) :
    ∃ th', semAdmit th (.theoremDecl args hyps concl dummies proof) = some th' ∧ ThySemRel t' th' := by
  rcases hrel with ⟨st, tt, kt, ht, rfl, hst, htt, hkt⟩
  rcases h with ⟨br1, hc, h1⟩
  cases br1 with
  | err _ => simp [SemAdmitThm1] at h1
  | ok =>
    have hctx := semCheckCtx?_refine hst args hc
    have hstt := semTtSnapFn_rel htt
    rcases h1 with ⟨br2, hhs, h2⟩
    cases br2 with
    | err _ => simp [SemAdmitThm2] at h2
    | ok =>
      have hhyps := semCheckStmtsM?_refine hst hstt args hyps hhs
      rcases h2 with ⟨br3, hcl, h3⟩
      cases br3 with
      | err _ => simp [SemAdmitThm3] at h3
      | ok =>
        have hconcl := semCheckStmtM?_refine hst hstt args concl hcl
        dsimp only [SemAdmitThm3] at h3
        cases hd : semCheckDummiesFn st (ofNatList dummies) with
        | err _ => rw [hd] at h3; simp [SemAdmitThm4] at h3
        | ok =>
          have hdum := semCheckDummiesFn_refine hst dummies hd
          rw [hd] at h3
          rcases h3 with ⟨rr, hp, h5⟩
          rw [sbsOfDummiesFn_ofNatList, sbsAppendFn_ofSemCtx] at hp
          cases rr with
          | err _ => simp [SemAdmitThm5] at h5
          | ok pConcl pDeps =>
            obtain ⟨pc', rfl, hp'⟩ :=
              semProofCheckM?_refine hstt hkt (args ++ semOfDummies dummies) hyps proof pConcl pDeps hp
            simp only [SemAdmitThm5, exprEqFn_ofSemExpr] at h5
            cases hroot : semExprEq pc' concl with
            | false =>
              rw [hroot] at h5
              cases h5
            | true =>
              rw [hroot] at h5
              cases h5 with
              | t hres =>
                refine ⟨{ th with thms := th.thms ++ [⟨args, hyps, concl⟩] },
                  by simp [semAdmit, hctx, hhyps, hconcl, hdum, hp', hroot],
                  st, tt, _, ht, rfl, hst, htt, ?_⟩
                simpa [ofSemThmEntry] using
                  thmTableRel_put hkt ⟨args, hyps, concl⟩ .thmK _ isLocal

end Mettapedia.Languages.MM0.RuleModuleSourceSemRefine
