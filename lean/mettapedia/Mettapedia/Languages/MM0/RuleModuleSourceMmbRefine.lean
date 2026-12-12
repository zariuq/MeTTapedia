module

public import Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
public import Mettapedia.Languages.MM0.RuleModuleSourceSemRefine
public import Mettapedia.Languages.MM0.RuleModuleSoundness

@[expose] public section

/-!
# Phase A MMB Strict-Mode Refinement (`MM0Kernel.module` → `RuleModuleSoundness`)

Refines the source-bound Phase A MMB proof-machine functions of `MM0Kernel.module`
(`RuleModuleSourceMmbDefs`) onto the accepted strict-mode verifier in `RuleModuleSoundness`
and the reference machine `Formats.MMB`:

1. **Bitmask-to-`Finset` & Canonical Encoders**: exact correspondence between `M0MbTy`,
   `M0UCmd`, `M0PCmd`, and `Formats.MMB.{ExprType, UnifyCmd, ProofCmd}` / `RuleModuleSoundness.{KUCmd, KPCmd}`.
2. **Store-Indexed Expression, Slot, Table & Unifier Invariants**: `MbExprRel`, `SlotRel`,
   `MmbTermTableRel`, `MmbThmTableRel`, `ThyMmbRel`, `HeapTableRel`, `UHeapTableRel`,
   `MbStateRel`, `UnifierRel`.
3. **Popping, Dependency Calculation, Term Fast-Paths & Disjointness**:
   refines `mmbPopExprs?`, `mmbDefDeps?`, `mmbThmTermDeps?`, `mmbTermBuild?` (including the
   0/1/2-arg assertion fast paths), `mmbUheapDisjFn`, and `mmbCheckThmArgs?` onto
   `State.popExprs`, `kmAppDeps`, and `kmThmArgsDisjoint`.
4. **Unification & Strict Proof-Machine Execution**:
   refines `mmbRunUnifyFn` onto `kmUnifyRun`, proves unconditional strict-mode refusal of
   `pc.sorry` (`mmbDoSorryFn_strict_err`), and refines `mmbStepProofsGo?` onto `kmRun ... .strict`.
5. **Statements & Closed Whole-File Strict Soundness**:
   refines `mmbLoadArgs?`, `mmbStmtSortFn`, `mmbStmtTermPrim?`, `mmbDefBegin?`/`mmbDefFinishFn`,
   `mmbThmBegin?`/`mmbThmFinishFn`, and `mmbFinishFileFn` onto `kmCheckTermDecl`,
   `kmCheckAssertion`, and `kmVerify`, composing directly with `kmVerify_strict_theorem_derives`
   to yield `KernelDeclarations`, `Statements.theoremDecl`, and `Kernel.Derives`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceMmbRefine

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.MeTTa.MMBStateScopeSoundness (dummySorts)
open Mettapedia.Languages.MM0.MeTTa.ExecutedSoundness (KernelDeclarations precedingTables)
open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleSemanticSoundness
  (bitFinset mem_bitFinset bitFinset_zero bitFinset_two_pow bitFinset_or bitFinset_and
   bitAndnot bitFinset_bitAndnot dsSubsetMask dsSubsetMask_iff dsDisjointMask dsDisjointMask_iff
   dsDisjointMask_single_iff dsDisjointMask_single_false_iff)
open Mettapedia.Languages.MM0.RuleModuleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
open Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
open Mettapedia.Languages.MM0.RuleModuleSourceSemRefine
  (natIncFn_ofNat natPred?_ofNat_pos natEqFn_ofNat natLtFn_ofNat
   dsOrFn_ofNat dsAndFn_ofNat dsAndnotFn_ofNat dsDisjointFn_ofNat dsSubsetFn_ofNat
   dsSingle?_ofNat dsMask?_ofNat dsBelow?_ofNat
   ofSortInfo SortTableRel sortTableRel_put)

/-! ## Section 1: Bitmask ↔ `Finset Nat` Bridge & Canonical Encoders -/

theorem bitFinset_injective {a b : Nat} (h : bitFinset a = bitFinset b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hm : i ∈ bitFinset a ↔ i ∈ bitFinset b := by rw [h]
  rw [mem_bitFinset, mem_bitFinset] at hm
  cases ha : a.testBit i <;> cases hb : b.testBit i
  · rfl
  · exfalso; exact Bool.false_ne_true (ha ▸ hm.mpr hb)
  · exfalso; exact Bool.false_ne_true (hb ▸ hm.mp ha)
  · rfl

theorem bitFinset_subset_range_iff (d k : Nat) :
    bitFinset d ⊆ Finset.range k ↔ d < 2 ^ k := by
  constructor
  · intro hsub
    have hdiv : d / 2 ^ k = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      cases hbit : d.testBit (k + j) with
      | false => rfl
      | true =>
        have hmem : k + j ∈ Finset.range k := hsub ((mem_bitFinset d (k + j)).mpr hbit)
        rw [Finset.mem_range] at hmem
        omega
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp hdiv
  · intro hlt i hi
    rw [Finset.mem_range]
    have hbit := (mem_bitFinset d i).mp hi
    by_contra hge
    have hle : k ≤ i := Nat.le_of_not_lt hge
    have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hle
    have hdlt : d < 2 ^ i := Nat.lt_of_lt_of_le hlt hpow
    have h0 : d.testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hdlt]; rfl
    rw [h0] at hbit
    cases hbit

theorem dsEqFn_ofNat (a b : Nat) :
    dsEqFn (DepSet.ofNat a) (DepSet.ofNat b) = MBool.ofBool (decide (a = b)) :=
  (dsEqFn_eq_iff _ _ _).mpr ((dsEq_binding a b _).mpr rfl)

private theorem two_pow_add_eq_or : ∀ (a m : Nat), m.testBit a = false → 2 ^ a + m = 2 ^ a ||| m
  | 0, m, hm => by
    have hev : m % 2 = 0 := by
      simpa [Nat.testBit, Nat.shiftRight_zero] using hm
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero]
      simp; omega
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (1 + m) / 2 = m / 2 := by omega
      simp [hdiv]
  | a + 1, m, hm => by
    have hm' : (m / 2).testBit a = false := by
      simpa [Nat.testBit_succ] using hm
    have ih := two_pow_add_eq_or a (m / 2) hm'
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have h2 : 2 ^ (a + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      have hadd : (2 ^ (a + 1) + m) % 2 = m % 2 := by rw [Nat.pow_succ]; omega
      simp [h2, hadd]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hpow : 2 ^ (a + 1) / 2 = 2 ^ a := by rw [Nat.pow_succ]; omega
      have hadd : (2 ^ (a + 1) + m) / 2 = 2 ^ a + m / 2 := by rw [Nat.pow_succ]; omega
      rw [hpow, hadd, ih, Nat.testBit_or]

/-- Canonical bitmask encoding a `Finset Nat`. -/
def finsetMask (s : Finset Nat) : Nat :=
  s.sum (fun i => 2 ^ i)

@[simp] theorem bitFinset_finsetMask (s : Finset Nat) : bitFinset (finsetMask s) = s := by
  induction s using Finset.induction_on with
  | empty => simp [finsetMask]
  | @insert a s ha ih =>
    unfold finsetMask
    rw [Finset.sum_insert ha]
    have hbit : (finsetMask s).testBit a = false := by
      cases h : (finsetMask s).testBit a with
      | false => rfl
      | true =>
        exfalso
        have hmem : a ∈ bitFinset (finsetMask s) := (mem_bitFinset _ a).mpr h
        rw [ih] at hmem
        exact ha hmem
    change bitFinset (2 ^ a + finsetMask s) = insert a s
    rw [two_pow_add_eq_or a (finsetMask s) hbit, bitFinset_or, bitFinset_two_pow, ih]
    ext x; simp

def ofExprType (ty : ExprType) : M0MbTy :=
  .mt (.ofBool ty.bound) (.ofNat ty.sort) (DepSet.ofNat (finsetMask ty.deps))

def ofExprTypeList : List ExprType → M0MbTyList
  | [] => .nil
  | t :: ts => .cons (ofExprType t) (ofExprTypeList ts)

def ofKUCmd : KUCmd → M0UCmd
  | .term t => .term (.ofNat t)
  | .termSave t => .termSave (.ofNat t)
  | .ref i => .ref (.ofNat i)
  | .dummy s => .dummy (.ofNat s)
  | .hyp => .hyp
  | .bad => .bad
  | .err => .err

def ofKUCmdList : List KUCmd → M0UCmdList
  | [] => .nil
  | c :: cs => .cons (ofKUCmd c) (ofKUCmdList cs)

def ofUnifyCmd (c : UnifyCmd) : M0UCmd := ofKUCmd (KUCmd.ofUnifyCmd c)

def ofUnifyCmdList (cs : List UnifyCmd) : M0UCmdList :=
  ofKUCmdList (cs.map KUCmd.ofUnifyCmd)

def ofKPCmd : KPCmd → M0PCmd
  | .term t => .term (.ofNat t)
  | .termSave t => .termSave (.ofNat t)
  | .ref i => .ref (.ofNat i)
  | .dummy s => .dummy (.ofNat s)
  | .thm t => .thmK (.ofNat t)
  | .thmSave t => .thmSave (.ofNat t)
  | .hyp => .hyp
  | .conv => .conv
  | .refl => .refl
  | .symm => .symm
  | .cong => .cong
  | .unfold => .unfold
  | .convCut => .convCut
  | .convSave => .convSave
  | .save => .save
  | .sorryCmd => .sorryK
  | .bad => .bad
  | .err => .err

def ofKPCmdList : List KPCmd → M0PCmdList
  | [] => .nil
  | c :: cs => .cons (ofKPCmd c) (ofKPCmdList cs)

def ofMode : Mode → M0Mode
  | .definition => .defK
  | .assertion => .thmK

def ofUMode : UMode → M0UMode
  | .definition => .defK
  | .apply => .thmK
  | .statement => .thmEnd

def MbTyRel (mt : M0MbTy) (ty : ExprType) : Prop :=
  ∃ dm, mt = .mt (.ofBool ty.bound) (.ofNat ty.sort) (DepSet.ofNat dm) ∧ bitFinset dm = ty.deps

inductive MbTyListRel : M0MbTyList → List ExprType → Prop where
  | nil : MbTyListRel .nil []
  | cons {mt : M0MbTy} {ty : ExprType} {mts : M0MbTyList} {tys : List ExprType} :
      MbTyRel mt ty → MbTyListRel mts tys → MbTyListRel (.cons mt mts) (ty :: tys)

theorem mbTyRel_ofExprType (ty : ExprType) : MbTyRel (ofExprType ty) ty :=
  ⟨finsetMask ty.deps, rfl, bitFinset_finsetMask ty.deps⟩

theorem mbTyListRel_ofExprTypeList (tys : List ExprType) :
    MbTyListRel (ofExprTypeList tys) tys := by
  induction tys with
  | nil => exact .nil
  | cons t ts ih => exact .cons (mbTyRel_ofExprType t) ih

private theorem mtsLenGoFn_rel {mts : M0MbTyList} {tys : List ExprType}
    (h : MbTyListRel mts tys) (k : Nat) :
    mtsLenGoFn mts (.ofNat k) = .ofNat (k + tys.length) := by
  induction h generalizing k with
  | nil => simp [mtsLenGoFn]
  | cons _ _ ih =>
    simp only [mtsLenGoFn, natIncFn_ofNat, List.length_cons]
    rw [ih (k + 1)]
    congr 1; omega

theorem mtsLenFn_rel {mts : M0MbTyList} {tys : List ExprType} (h : MbTyListRel mts tys) :
    mtsLenFn mts = .ofNat tys.length := by
  simpa [mtsLenFn, MM0Nat.ofNat_zero] using mtsLenGoFn_rel h 0

/-! ## Section 2: Store-Indexed Expressions, Slots, Tables & Machine State Relations -/

mutual
inductive MbExprRel (store : List Alloc) : M0MbExpr → Nat → Prop where
  | var {e pos pos' sort dm : Nat} {bnd : Bool} {deps : Finset Nat} :
      store[e]? = some ⟨.var pos, ⟨sort, bnd, deps⟩⟩ →
      bitFinset dm = deps →
      MbExprRel store (.var (.ofNat e) (.ofNat pos') (.ofBool bnd) (.ofNat sort) (DepSet.ofNat dm)) e
  | app {e tid sort dm : Nat} {deps : Finset Nat} {margs : M0MbExprList} {args : List Nat} :
      store[e]? = some ⟨.app tid args, ⟨sort, false, deps⟩⟩ →
      bitFinset dm = deps →
      MbExprListRel store margs args →
      MbExprRel store (.app (.ofNat e) (.ofNat tid) (.ofNat sort) (DepSet.ofNat dm) margs) e

inductive MbExprListRel (store : List Alloc) : M0MbExprList → List Nat → Prop where
  | nil : MbExprListRel store .nil []
  | cons {me : M0MbExpr} {e : Nat} {mes : M0MbExprList} {es : List Nat} :
      MbExprRel store me e → MbExprListRel store mes es →
      MbExprListRel store (.cons me mes) (e :: es)
end

private theorem getElem?_append_of_some {α : Type*} {xs ys : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : (xs ++ ys)[i]? = some a := by
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hlt]; exact h

mutual
theorem mbExprRel_mono {store extra : List Alloc} {me : M0MbExpr} {e : Nat}
    (h : MbExprRel store me e) : MbExprRel (store ++ extra) me e := by
  cases h with
  | var hs hd => exact .var (getElem?_append_of_some hs) hd
  | app hs hd hargs => exact .app (getElem?_append_of_some hs) hd (mbExprListRel_mono hargs)

theorem mbExprListRel_mono {store extra : List Alloc} {mes : M0MbExprList} {es : List Nat}
    (h : MbExprListRel store mes es) : MbExprListRel (store ++ extra) mes es := by
  cases h with
  | nil => exact .nil
  | cons he hrest => exact .cons (mbExprRel_mono he) (mbExprListRel_mono hrest)
end

theorem mbExprRel_alloc {store : List Alloc} {me : M0MbExpr} {e : Nat}
    (h : MbExprRel store me e) : mbAllocFn me = .ofNat e := by
  cases h <;> rfl

theorem mbExprRel_same {store : List Alloc} {me1 me2 : M0MbExpr} {e1 e2 : Nat}
    (h1 : MbExprRel store me1 e1) (h2 : MbExprRel store me2 e2) :
    mbSameFn me1 me2 = .ofBool (decide (e1 = e2)) := by
  simp only [mbSameFn, mbExprRel_alloc h1, mbExprRel_alloc h2, natEqFn_ofNat]

theorem mbExprRel_fields {store : List Alloc} {me : M0MbExpr} {e : Nat}
    (h : MbExprRel store me e) :
    ∃ node ty dm, store[e]? = some ⟨node, ty⟩ ∧
      mbBoundFn me = .ofBool ty.bound ∧
      mbSortFn me = .ofNat ty.sort ∧
      mbDepsFn me = DepSet.ofNat dm ∧
      bitFinset dm = ty.deps := by
  cases h with
  | var hs hd => exact ⟨_, _, _, hs, rfl, rfl, rfl, hd⟩
  | app hs hd _ => exact ⟨_, _, _, hs, rfl, rfl, rfl, hd⟩

theorem mbExprRel_typeOf {store : List Alloc} {me : M0MbExpr} {e : Nat}
    (h : MbExprRel store me e) :
    ∃ ty dm, (store[e]?).map (·.type) = some ty ∧
      mbBoundFn me = .ofBool ty.bound ∧
      mbSortFn me = .ofNat ty.sort ∧
      mbDepsFn me = DepSet.ofNat dm ∧
      bitFinset dm = ty.deps := by
  obtain ⟨_, ty, dm, hs, hb, hso, hdp, hbf⟩ := mbExprRel_fields h
  exact ⟨ty, dm, by simp [hs], hb, hso, hdp, hbf⟩

theorem mbExprListRel_typesOf {store : List Alloc} {mes : M0MbExprList} {es : List Nat}
    (h : MbExprListRel store mes es) :
    ∃ types, es.mapM (fun e => (store[e]?).map (·.type)) = some types ∧
      types.length = es.length := by
  induction es generalizing mes with
  | nil => cases h; exact ⟨[], rfl, rfl⟩
  | cons e rest ih =>
    cases h with
    | cons he hrest =>
      obtain ⟨ty, _, hty, _, _, _, _⟩ := mbExprRel_typeOf he
      obtain ⟨tys, htys, hlen⟩ := ih hrest
      exact ⟨ty :: tys, by simp [hty, htys], by simp [hlen]⟩

theorem mbExprListRel_mbePushArgsFn {store : List Alloc}
    {margs mustk : M0MbExprList} {args ustk : List Nat}
    (ha : MbExprListRel store margs args) (hu : MbExprListRel store mustk ustk) :
    MbExprListRel store (mbePushArgsFn margs mustk) (args ++ ustk) := by
  match ha with
  | .nil => exact hu
  | .cons h0 .nil => exact .cons h0 hu
  | .cons h0 (.cons h1 .nil) => exact .cons h0 (.cons h1 hu)
  | .cons h0 (.cons h1 (.cons h2 hrest)) =>
    exact .cons h0 (.cons h1 (.cons h2 (mbExprListRel_mbePushArgsFn hrest hu)))

inductive SlotRel (store : List Alloc) : M0MbSlot → Elem → Prop where
  | expr {me : M0MbExpr} {e : Nat} : MbExprRel store me e → SlotRel store (.expr me) (.expr e)
  | proof {me : M0MbExpr} {e : Nat} (d : Deps) :
      MbExprRel store me e → SlotRel store (.proof me d) (.proof e)
  | conv {l r : M0MbExpr} {e1 e2 : Nat} :
      MbExprRel store l e1 → MbExprRel store r e2 → SlotRel store (.conv l r) (.conv e1 e2)
  | coconv {l r : M0MbExpr} {e1 e2 : Nat} :
      MbExprRel store l e1 → MbExprRel store r e2 → SlotRel store (.coconv l r) (.goal e1 e2)

theorem slotRel_mono {store extra : List Alloc} {sl : M0MbSlot} {el : Elem}
    (h : SlotRel store sl el) : SlotRel (store ++ extra) sl el := by
  cases h with
  | expr he => exact .expr (mbExprRel_mono he)
  | proof d he => exact .proof d (mbExprRel_mono he)
  | conv h1 h2 => exact .conv (mbExprRel_mono h1) (mbExprRel_mono h2)
  | coconv h1 h2 => exact .coconv (mbExprRel_mono h1) (mbExprRel_mono h2)

inductive SlotListRel (store : List Alloc) : M0SlotList → List Elem → Prop where
  | nil : SlotListRel store .nil []
  | cons {sl : M0MbSlot} {el : Elem} {sls : M0SlotList} {els : List Elem} :
      SlotRel store sl el → SlotListRel store sls els →
      SlotListRel store (.cons sl sls) (el :: els)

theorem slotListRel_mono {store extra : List Alloc} {sls : M0SlotList} {els : List Elem}
    (h : SlotListRel store sls els) : SlotListRel (store ++ extra) sls els := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih => exact .cons (slotRel_mono hs) ih

theorem slotListRel_slsRevOntoFn {store : List Alloc}
    {mxs mys : M0SlotList} {xs ys : List Elem}
    (hx : SlotListRel store mxs xs) (hy : SlotListRel store mys ys) :
    SlotListRel store (slsRevOntoFn mxs mys) (xs.reverse ++ ys) := by
  induction hx generalizing mys ys with
  | nil => simpa [slsRevOntoFn] using hy
  | cons hs _ ih =>
    simpa [slsRevOntoFn, List.reverse_cons, List.append_assoc] using ih (.cons hs hy)

def MmbTermTableRel (tt : M0Table) (terms : List TermEntry) : Prop :=
  tblNextFn tt = .ofNat terms.length ∧
  (∀ i, (h : i < terms.length) →
    let te := terms[i]
    te.ret.sort = te.sort ∧
    ∃ argTys retTy isLocal,
      MbTyListRel argTys te.args ∧
      MbTyRel retTy te.ret ∧
      tblGetFn tt (.ofNat i) =
        match te.value with
        | none => .term (.entry (.ofNat te.args.length) .f retTy argTys .nil isLocal)
        | some ucs => .term (.entry (.ofNat te.args.length) .t retTy argTys (ofUnifyCmdList ucs) isLocal)) ∧
  (∀ i, terms.length ≤ i → tblGetFn tt (.ofNat i) = .none)

def MmbThmTableRel (kt : M0Table) (thms : List ThmEntry) : Prop :=
  tblNextFn kt = .ofNat thms.length ∧
  (∀ i, (h : i < thms.length) →
    let ke := thms[i]
    ∃ argTys auth d isLocal,
      MbTyListRel argTys ke.args ∧
      tblGetFn kt (.ofNat i) =
        .thmK (.entry (.ofNat ke.args.length) argTys (ofUnifyCmdList ke.unify) auth d isLocal)) ∧
  (∀ i, thms.length ≤ i → tblGetFn kt (.ofNat i) = .none)

def ThyMmbRel (t : M0Thy) (tables : Tables) : Prop :=
  ∃ st tt kt ht,
    t = .thy st tt kt ht ∧
    SortTableRel st tables.sorts ∧
    MmbTermTableRel tt tables.terms ∧
    MmbThmTableRel kt tables.thms

theorem thyEmptyFn_mmbRel : ThyMmbRel thyEmptyFn ⟨[], [], []⟩ := by
  refine ⟨tblEmptyFn, tblEmptyFn, tblEmptyFn, .nil, rfl, ?_, ?_, ?_⟩
  · refine ⟨by simp [tblEmptyFn, tblNextFn, MM0Nat.ofNat_zero],
      fun i => by simp [tblEmptyFn, tblGetFn, trieGetFn]⟩
  · refine ⟨by simp [tblEmptyFn, tblNextFn, MM0Nat.ofNat_zero],
      fun i h => by simp at h, fun i _ => by simp [tblEmptyFn, tblGetFn, trieGetFn]⟩
  · refine ⟨by simp [tblEmptyFn, tblNextFn, MM0Nat.ofNat_zero],
      fun i h => by simp at h, fun i _ => by simp [tblEmptyFn, tblGetFn, trieGetFn]⟩

private theorem tblGetFn_tblPutFn_eq (t : M0Table) (c : M0Cell) (n : Nat)
    (hnext : tblNextFn t = .ofNat n) :
    tblGetFn (tblPutFn t c) (.ofNat n) = c := by
  rcases t with ⟨nxt, tr⟩
  simp only [tblNextFn] at hnext
  subst hnext
  simp only [tblPutFn, tblGetFn, trieGet_trieSet_eq]

private theorem tblGetFn_tblPutFn_ne (t : M0Table) (c : M0Cell) {n i : Nat}
    (hnext : tblNextFn t = .ofNat n) (hne : i ≠ n) :
    tblGetFn (tblPutFn t c) (.ofNat i) = tblGetFn t (.ofNat i) := by
  rcases t with ⟨nxt, tr⟩
  simp only [tblNextFn] at hnext
  subst hnext
  simp only [tblPutFn, tblGetFn]
  exact trieGet_trieSet_ne tr (fun h => hne (MM0Nat.ofNat_injective h)) c

private theorem tblNextFn_tblPutFn (t : M0Table) (c : M0Cell) (n : Nat)
    (hnext : tblNextFn t = .ofNat n) :
    tblNextFn (tblPutFn t c) = .ofNat (n + 1) := by
  rcases t with ⟨nxt, tr⟩
  simp only [tblNextFn] at hnext
  subst hnext
  simp only [tblPutFn, tblNextFn, natIncFn_ofNat]

theorem mmbTermTableRel_put {tt : M0Table} {terms : List TermEntry} {te : TermEntry}
    {argTys : M0MbTyList} {retTy : M0MbTy} {isLocal : MBool}
    (hRel : MmbTermTableRel tt terms)
    (hSort : te.ret.sort = te.sort)
    (hArgs : MbTyListRel argTys te.args) (hRet : MbTyRel retTy te.ret) :
    MmbTermTableRel
      (tblPutFn tt
        (match te.value with
         | none => .term (.entry (.ofNat te.args.length) .f retTy argTys .nil isLocal)
         | some ucs => .term (.entry (.ofNat te.args.length) .t retTy argTys (ofUnifyCmdList ucs) isLocal)))
      (terms ++ [te]) := by
  rcases hRel with ⟨hNext, hIn, hOut⟩
  refine ⟨by rw [tblNextFn_tblPutFn tt _ terms.length hNext, List.length_append]; rfl, ?_, ?_⟩
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < terms.length
    · have hne : i ≠ terms.length := by omega
      rw [tblGetFn_tblPutFn_ne tt _ hNext hne]
      simpa [List.getElem_append_left hlt] using hIn i hlt
    · have heq : i = terms.length := by omega
      subst heq
      rw [tblGetFn_tblPutFn_eq tt _ terms.length hNext]
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact ⟨hSort, argTys, retTy, isLocal, hArgs, hRet, rfl⟩
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [tblGetFn_tblPutFn_ne tt _ hNext (by omega)]
    exact hOut i (by omega)

theorem mmbThmTableRel_put {kt : M0Table} {thms : List ThmEntry} {ke : ThmEntry}
    {argTys : M0MbTyList} {auth : M0KnownAuth} {d : Deps} {isLocal : MBool}
    (hRel : MmbThmTableRel kt thms)
    (hArgs : MbTyListRel argTys ke.args) :
    MmbThmTableRel
      (tblPutFn kt (.thmK (.entry (.ofNat ke.args.length) argTys (ofUnifyCmdList ke.unify) auth d isLocal)))
      (thms ++ [ke]) := by
  rcases hRel with ⟨hNext, hIn, hOut⟩
  refine ⟨by rw [tblNextFn_tblPutFn kt _ thms.length hNext, List.length_append]; rfl, ?_, ?_⟩
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < thms.length
    · have hne : i ≠ thms.length := by omega
      rw [tblGetFn_tblPutFn_ne kt _ hNext hne]
      simpa [List.getElem_append_left hlt] using hIn i hlt
    · have heq : i = thms.length := by omega
      subst heq
      rw [tblGetFn_tblPutFn_eq kt _ thms.length hNext]
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact ⟨argTys, auth, d, isLocal, hArgs, rfl⟩
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [tblGetFn_tblPutFn_ne kt _ hNext (by omega)]
    exact hOut i (by omega)

def HeapTableRel (store : List Alloc) (hp : M0Table) (heap : List Elem) : Prop :=
  tblNextFn hp = .ofNat heap.length ∧
  (∀ i, (h : i < heap.length) →
    ∃ sl, tblGetFn hp (.ofNat i) = .slot sl ∧ SlotRel store sl heap[i]) ∧
  (∀ i, heap.length ≤ i → tblGetFn hp (.ofNat i) = .none)

theorem heapTableRel_empty (store : List Alloc) : HeapTableRel store tblEmptyFn [] :=
  ⟨by simp [tblEmptyFn, tblNextFn, MM0Nat.ofNat_zero],
   fun _ h => by simp at h,
   fun _ _ => by simp [tblEmptyFn, tblGetFn, trieGetFn]⟩

theorem heapTableRel_mono {store extra : List Alloc} {hp : M0Table} {heap : List Elem}
    (h : HeapTableRel store hp heap) : HeapTableRel (store ++ extra) hp heap := by
  rcases h with ⟨hN, hI, hO⟩
  refine ⟨hN, fun i hi => ?_, hO⟩
  obtain ⟨sl, hg, hsr⟩ := hI i hi
  exact ⟨sl, hg, slotRel_mono hsr⟩

theorem heapTableRel_put {store : List Alloc} {hp : M0Table} {heap : List Elem}
    {sl : M0MbSlot} {el : Elem}
    (hH : HeapTableRel store hp heap) (hS : SlotRel store sl el) :
    HeapTableRel store (tblPutFn hp (.slot sl)) (heap ++ [el]) := by
  rcases hH with ⟨hN, hI, hO⟩
  refine ⟨by rw [tblNextFn_tblPutFn hp _ heap.length hN, List.length_append]; rfl, ?_, ?_⟩
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < heap.length
    · rw [tblGetFn_tblPutFn_ne hp _ hN (by omega)]
      simpa [List.getElem_append_left hlt] using hI i hlt
    · have heq : i = heap.length := by omega
      subst heq
      rw [tblGetFn_tblPutFn_eq hp _ heap.length hN]
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact ⟨sl, rfl, hS⟩
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [tblGetFn_tblPutFn_ne hp _ hN (by omega)]
    exact hO i (by omega)

def UHeapTableRel (store : List Alloc) (uh : M0Table) (uhp : MM0Nat)
    (uheap : List (Nat × Bool)) : Prop :=
  uhp = .ofNat uheap.length ∧
  ∀ i, (h : i < uheap.length) →
    ∃ me, MbExprRel store me uheap[i].1 ∧
      tblGetFn uh (.ofNat i) =
        if uheap[i].2 then .uheap (.saved me) else .uheap (.arg me)

theorem uheapTableRel_empty (store : List Alloc) (uh : M0Table) :
    UHeapTableRel store uh .z [] :=
  ⟨MM0Nat.ofNat_zero.symm, fun _ h => by simp at h⟩

theorem uheapTableRel_set_next {store : List Alloc} {uh : M0Table} {uhp : MM0Nat}
    {uheap : List (Nat × Bool)} {me : M0MbExpr} {e : Nat} {saved : Bool}
    (hU : UHeapTableRel store uh uhp uheap) (hE : MbExprRel store me e) :
    UHeapTableRel store
      (tblSetFn uh uhp (if saved then .uheap (.saved me) else .uheap (.arg me)))
      (natIncFn uhp)
      (uheap ++ [(e, saved)]) := by
  rcases hU with ⟨rfl, hIn⟩
  refine ⟨by rw [natIncFn_ofNat, List.length_append]; rfl, ?_⟩
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases uh with ⟨nxt, tr⟩
  by_cases hlt : i < uheap.length
  · have hne : MM0Nat.ofNat i ≠ MM0Nat.ofNat uheap.length :=
      fun h => (by omega : i ≠ uheap.length) (MM0Nat.ofNat_injective h)
    obtain ⟨me', hm', hg'⟩ := hIn i hlt
    refine ⟨me', by simpa [List.getElem_append_left hlt] using hm', ?_⟩
    simp only [tblSetFn, tblGetFn]
    rw [trieGet_trieSet_ne tr hne]
    simpa [List.getElem_append_left hlt, tblGetFn] using hg'
  · have heq : i = uheap.length := by omega
    subst heq
    refine ⟨me, ?_, ?_⟩
    · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact hE
    · simp only [tblSetFn, tblGetFn, trieGet_trieSet_eq,
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]

private theorem mmbCopyArgsUheapFn_rel_go {store : List Alloc}
    {margs : M0MbExprList} {args : List Nat}
    {uh : M0Table} {pref : List (Nat × Bool)}
    (hU : UHeapTableRel store uh (.ofNat pref.length) pref)
    (hA : MbExprListRel store margs args) :
    UHeapTableRel store
      (mmbCopyArgsUheapFn margs uh (.ofNat pref.length))
      (.ofNat (pref.length + args.length))
      (pref ++ args.map (·, false)) := by
  induction args generalizing margs uh pref with
  | nil => cases hA; simpa [mmbCopyArgsUheapFn] using hU
  | cons e rest ih =>
    cases hA with
    | @cons me _ mrest _ hE hRest =>
      simp only [mmbCopyArgsUheapFn, natIncFn_ofNat, List.map_cons, List.length_cons]
      have hU' := uheapTableRel_set_next (saved := false) hU hE
      rw [natIncFn_ofNat] at hU'
      have hlen : (pref ++ [(e, false)]).length = pref.length + 1 := by simp
      rw [← hlen] at hU'
      have hres := ih hU' hRest
      rw [hlen] at hres
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

theorem mmbCopyArgsUheapFn_rel {store : List Alloc}
    {margs : M0MbExprList} {args : List Nat} (uh : M0Table)
    (hA : MbExprListRel store margs args) :
    UHeapTableRel store (mmbCopyArgsUheapFn margs uh .z) (.ofNat args.length)
      (args.map (·, false)) := by
  simpa [MM0Nat.ofNat_zero] using
    mmbCopyArgsUheapFn_rel_go (pref := [])
      (by simpa [MM0Nat.ofNat_zero] using uheapTableRel_empty store uh) hA

/-- Copies `hp[0..nargs)` into `uh[0..nargs)` when `heap[i] = .expr i` for all `i < nargs`. -/
private theorem mmbCopyHeapUheapFn_rel_go {store : List Alloc} {hp : M0Table} {heap : List Elem}
    (hH : HeapTableRel store hp heap)
    (n : Nat) (hn : n ≤ heap.length)
    (hArgs : ∀ j, (hj : j < n) → heap[j]'(Nat.lt_of_lt_of_le hj hn) = .expr j) :
    ∀ (k : Nat), k ≤ n →
    ∀ (uh : M0Table),
      UHeapTableRel store uh (.ofNat k) ((List.range k).map (·, false)) →
      UHeapTableRel store (mmbCopyHeapUheapFn hp uh (.ofNat k) (.ofNat n)) (.ofNat n)
        ((List.range n).map (·, false)) := by
  intro k hk
  induction d : n - k generalizing k with
  | zero =>
    have heq : k = n := by omega
    subst heq
    intro uh hU
    rw [mmbCopyHeapUheapFn_eq, natLtFn_ofNat]
    have hlt : decide (k < k) = false := by simp
    rw [hlt]; exact hU
  | succ d' ih =>
    intro uh hU
    have hlt : k < n := by omega
    rw [mmbCopyHeapUheapFn_eq, natLtFn_ofNat]
    have hdec : decide (k < n) = true := decide_eq_true hlt
    rw [hdec]
    simp only [MBool.ofBool, mmbCopyHeapUheapGFn]
    have hklt : k < heap.length := Nat.lt_of_lt_of_le hlt hn
    obtain ⟨sl, hg, hsr⟩ := hH.2.1 k hklt
    rw [hArgs k hlt] at hsr
    cases hsr with
    | expr hE =>
      rw [hg]
      simp only [mmbCopyHeapUheapCFn, natIncFn_ofNat]
      have hU1 := uheapTableRel_set_next (saved := false)
        (by simpa [List.length_map, List.length_range] using hU) hE
      rw [natIncFn_ofNat] at hU1
      have hRange : (List.range k).map (·, false) ++ [(k, false)] =
          (List.range (k + 1)).map (·, false) := by
        rw [List.range_succ, List.map_append]; rfl
      rw [hRange] at hU1
      exact ih (k + 1) (by omega) (by omega) _
        (by simpa [List.length_map, List.length_range] using hU1)

theorem mmbCopyHeapUheapFn_rel {store : List Alloc} {hp : M0Table} {heap : List Elem}
    (hH : HeapTableRel store hp heap)
    (n : Nat) (hn : n ≤ heap.length)
    (hArgs : ∀ j, (hj : j < n) → heap[j]'(Nat.lt_of_lt_of_le hj hn) = .expr j)
    (uh : M0Table) :
    UHeapTableRel store (mmbCopyHeapUheapFn hp uh .z (.ofNat n)) (.ofNat n)
      ((List.range n).map (·, false)) := by
  simpa [MM0Nat.ofNat_zero] using
    mmbCopyHeapUheapFn_rel_go hH n hn hArgs 0 (Nat.zero_le n) uh
      (by simpa [MM0Nat.ofNat_zero] using uheapTableRel_empty store uh)

inductive BdlRel : M0BoundDepList → List (Nat × Finset Nat) → Prop where
  | nil : BdlRel .nil []
  | cons {j dm : Nat} {bd : Finset Nat} {mbdl : M0BoundDepList} {bdl : List (Nat × Finset Nat)} :
      bitFinset dm = bd → BdlRel mbdl bdl →
      BdlRel (.cons (.bd (DepSet.ofNat (2 ^ j)) (DepSet.ofNat dm)) mbdl) ((j, bd) :: bdl)

/-- Every `.app tid args` cell in `store` matches the declared arity of `terms[tid]?`. -/
def StoreArityOk (terms : List TermEntry) (store : List Alloc) : Prop :=
  ∀ (e tid : Nat) (args : List Nat) (ty : ExprType) (te : TermEntry),
    store[e]? = some ({ node := .app tid args, type := ty } : Alloc) →
    terms[tid]? = some te → args.length = te.args.length

theorem storeArityOk_append_var {terms : List TermEntry} {store : List Alloc}
    {pos : Nat} {ty : ExprType} (h : StoreArityOk terms store) :
    StoreArityOk terms (store ++ [⟨.var pos, ty⟩]) := by
  intro e tid args ty' te hs ht
  by_cases hlt : e < store.length
  · rw [List.getElem?_append_left hlt] at hs
    exact h e tid args ty' te hs ht
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hs
    cases hsub : e - store.length with
    | zero => rw [hsub] at hs; simp at hs
    | succ k => rw [hsub] at hs; simp at hs

theorem storeArityOk_append_app {terms : List TermEntry} {store : List Alloc}
    {tid0 : Nat} {args0 : List Nat} {ty0 : ExprType} {te0 : TermEntry}
    (h : StoreArityOk terms store) (ht0 : terms[tid0]? = some te0)
    (hlen : args0.length = te0.args.length) :
    StoreArityOk terms (store ++ [⟨.app tid0 args0, ty0⟩]) := by
  intro e tid args ty' te hs ht
  by_cases hlt : e < store.length
  · rw [List.getElem?_append_left hlt] at hs
    exact h e tid args ty' te hs ht
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hs
    cases hsub : e - store.length with
    | zero =>
      rw [hsub] at hs
      simp only [List.getElem?_cons_zero, Option.some.injEq, Alloc.mk.injEq, Node.app.injEq] at hs
      rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩
      rw [ht0] at ht
      cases ht
      exact hlen
    | succ k => rw [hsub] at hs; simp at hs

/-- First `n` heap slots are `.expr 0`, ..., `.expr (n - 1)` (maintained across every step). -/
def HeapArgsPrefix (n : Nat) (heap : List Elem) : Prop :=
  ∃ h : n ≤ heap.length, ∀ j, (hj : j < n) → heap[j]'(Nat.lt_of_lt_of_le hj h) = .expr j

theorem heapArgsPrefix_append {n : Nat} {heap : List Elem} (el : Elem)
    (h : HeapArgsPrefix n heap) : HeapArgsPrefix n (heap ++ [el]) := by
  rcases h with ⟨hle, hget⟩
  refine ⟨by simp; omega, fun j hj => ?_⟩
  rw [List.getElem_append_left (Nat.lt_of_lt_of_le hj hle)]
  exact hget j hj

def MbStateRel (mode : Mode) (tables : Tables) (ms : M0MbState) (st : State) : Prop :=
  ∃ t mhyps hl mstk mhp muh,
    ms = .mbs (.mbctx (.mbenv t (ofMode mode) .strict) (.ofNat st.nextBound) mhyps hl)
              (.ofNat st.store.length) mstk mhp muh ∧
    ThyMmbRel t tables ∧
    SlotListRel st.store mstk st.stack ∧
    HeapTableRel st.store mhp st.heap ∧
    MbExprListRel st.store mhyps st.hyps ∧
    StoreArityOk tables.terms st.store

def UnifierRel (store : List Alloc) (umode : UMode)
    (mustk : M0MbExprList) (muh : M0Table) (muhp : MM0Nat) (mue : M0UEnv)
    (u : Unifier) : Prop :=
  ∃ mstk mhyps d,
    mue = .uenv (ofUMode umode) mstk mhyps d ∧
    MbExprListRel store mustk u.stack ∧
    UHeapTableRel store muh muhp u.heap ∧
    SlotListRel store mstk u.main ∧
    MbExprListRel store mhyps u.hyps

/-! ## Section 3: Popping, Dependency Calculation, Term Fast-Paths & Disjointness -/

private theorem mmbPopExprsGo?_refine {store : List Alloc} :
    ∀ (n : Nat) (mstk : M0SlotList) (stk : List Elem)
      (macc : M0MbExprList) (acc : List Nat) (margs : M0MbExprList) (mstk2 : M0SlotList),
      SlotListRel store mstk stk →
      MbExprListRel store macc acc →
      mmbPopExprsGo? (.ofNat n) mstk macc = some (.ok margs mstk2) →
      ∃ (es : List Nat) (stk2 : List Elem),
        MbExprListRel store margs (es ++ acc) ∧
        SlotListRel store mstk2 stk2 ∧
        ∀ (st : State), st.stack = stk →
          st.popExprs n = some (es, { st with stack := stk2 }) := by
  intro n
  induction n with
  | zero =>
    intro mstk stk macc acc margs mstk2 hStk hAcc hPop
    rw [MM0Nat.ofNat_zero] at hPop
    simp only [mmbPopExprsGo?, Option.some.injEq, M0PopRes.ok.injEq] at hPop
    rcases hPop with ⟨rfl, rfl⟩
    exact ⟨[], stk, hAcc, hStk, fun st hst => by rcases st with ⟨a, b, c, d, e, f⟩; simp only at hst; subst hst; rfl⟩
  | succ n ih =>
    intro mstk stk macc acc margs mstk2 hStk hAcc hPop
    have hpos : n + 1 > 0 := Nat.succ_pos n
    have hpred : natPred? (.ofNat (n + 1)) = some (.ofNat n) := by
      simpa using natPred?_ofNat_pos hpos
    cases hStk with
    | nil =>
      cases hN : MM0Nat.ofNat (n + 1) with
      | z => exact absurd hN (MM0Nat.ofNat_ne_z (by omega))
      | b0 _ => rw [hN] at hPop; simp [mmbPopExprsGo?] at hPop
      | b1 _ => rw [hN] at hPop; simp [mmbPopExprsGo?] at hPop
    | @cons sl el sRest eRest hSl hSRest =>
      cases hSl with
      | proof _ _ =>
        cases hN : MM0Nat.ofNat (n + 1) with
        | z => exact absurd hN (MM0Nat.ofNat_ne_z (by omega))
        | b0 _ => rw [hN] at hPop; simp [mmbPopExprsGo?] at hPop
        | b1 _ => rw [hN] at hPop; simp [mmbPopExprsGo?] at hPop
      | conv _ _ =>
        cases hN : MM0Nat.ofNat (n + 1) with
        | z => exact absurd hN (MM0Nat.ofNat_ne_z (by omega))
        | b0 _ => rw [hN] at hPop; simp [mmbPopExprsGo?] at hPop
        | b1 _ => rw [hN] at hPop; simp [mmbPopExprsGo?] at hPop
      | coconv _ _ =>
        cases hN : MM0Nat.ofNat (n + 1) with
        | z => exact absurd hN (MM0Nat.ofNat_ne_z (by omega))
        | b0 _ => rw [hN] at hPop; simp [mmbPopExprsGo?] at hPop
        | b1 _ => rw [hN] at hPop; simp [mmbPopExprsGo?] at hPop
      | @expr me e hE =>
        have hStep : mmbPopExprsGo? (.ofNat n) sRest (.cons me macc) = some (.ok margs mstk2) := by
          cases hN : MM0Nat.ofNat (n + 1) with
          | z => exact absurd hN (MM0Nat.ofNat_ne_z (by omega))
          | b0 k =>
            rw [hN] at hPop hpred
            simpa [mmbPopExprsGo?, hpred] using hPop
          | b1 k =>
            rw [hN] at hPop hpred
            simpa [mmbPopExprsGo?, hpred] using hPop
        obtain ⟨es, stk2, hMargs, hMstk2, hFn⟩ := ih sRest eRest (.cons me macc) (e :: acc) margs mstk2
          hSRest (.cons hE hAcc) hStep
        refine ⟨es ++ [e], stk2, by simpa [List.append_assoc] using hMargs, hMstk2, ?_⟩
        intro st hst
        simp only [State.popExprs, State.popExpr, State.pop, hst, bind, Option.bind]
        rw [hFn { st with stack := eRest } rfl]
        rfl

theorem mmbPopExprs?_refine {store : List Alloc} {n : Nat} {mstk : M0SlotList} {stk : List Elem}
    {margs : M0MbExprList} {mstk2 : M0SlotList}
    (hStk : SlotListRel store mstk stk)
    (hPop : mmbPopExprs? (.ofNat n) mstk = some (.ok margs mstk2)) :
    ∃ (es : List Nat) (stk2 : List Elem),
      MbExprListRel store margs es ∧
      SlotListRel store mstk2 stk2 ∧
      ∀ (st : State), st.stack = stk →
        st.popExprs n = some (es, { st with stack := stk2 }) := by
  have hGo : mmbPopExprsGo? (.ofNat n) mstk .nil = some (.ok margs mstk2) →
      ∃ (es : List Nat) (stk2 : List Elem),
        MbExprListRel store margs es ∧
        SlotListRel store mstk2 stk2 ∧
        ∀ (st : State), st.stack = stk →
          st.popExprs n = some (es, { st with stack := stk2 }) := by
    intro h
    obtain ⟨es, stk2, h1, h2, h3⟩ := mmbPopExprsGo?_refine n mstk stk .nil [] margs mstk2 hStk .nil h
    exact ⟨es, stk2, by simpa using h1, h2, h3⟩
  cases n with
  | zero =>
    rw [MM0Nat.ofNat_zero] at hPop
    simp only [mmbPopExprs?, Option.some.injEq, M0PopRes.ok.injEq] at hPop
    rcases hPop with ⟨rfl, rfl⟩
    exact ⟨[], stk, .nil, hStk, fun st hst => by rcases st with ⟨a, b, c, d, e, f⟩; simp only at hst; subst hst; rfl⟩
  | succ n1 =>
    cases n1 with
    | zero =>
      have h1 : MM0Nat.ofNat 1 = .b1 .z := by
        rw [MM0Nat.ofNat_odd (n := 1) (by omega), MM0Nat.ofNat_zero]
      rw [h1] at hPop
      cases hStk with
      | nil => simp [mmbPopExprs?] at hPop
      | cons hSl hSRest =>
        cases hSl with
        | expr hE =>
          simp only [mmbPopExprs?, Option.some.injEq, M0PopRes.ok.injEq] at hPop
          rcases hPop with ⟨rfl, rfl⟩
          exact ⟨[_], _, .cons hE .nil, hSRest, fun st hst => by
            simp [State.popExprs, State.popExpr, State.pop, hst]⟩
        | proof _ _ => simp [mmbPopExprs?] at hPop
        | conv _ _ => simp [mmbPopExprs?] at hPop
        | coconv _ _ => simp [mmbPopExprs?] at hPop
    | succ n2 =>
      cases n2 with
      | zero =>
        have h2 : MM0Nat.ofNat 2 = .b0 (.b1 .z) := by
          rw [MM0Nat.ofNat_even (n := 2) (by omega) (by omega),
            MM0Nat.ofNat_odd (n := 1) (by omega), MM0Nat.ofNat_zero]
        rw [h2] at hPop
        cases hStk with
        | nil => simp [mmbPopExprs?] at hPop
        | cons hSl1 hSRest1 =>
          cases hSl1 with
          | expr hE1 =>
            cases hSRest1 with
            | nil => simp [mmbPopExprs?] at hPop
            | cons hSl0 hSRest0 =>
              cases hSl0 with
              | expr hE0 =>
                simp only [mmbPopExprs?, Option.some.injEq, M0PopRes.ok.injEq] at hPop
                rcases hPop with ⟨rfl, rfl⟩
                exact ⟨[_, _], _, .cons hE0 (.cons hE1 .nil), hSRest0, fun st hst => by
                  simp [State.popExprs, State.popExpr, State.pop, hst]⟩
              | proof _ _ => simp [mmbPopExprs?] at hPop
              | conv _ _ => simp [mmbPopExprs?] at hPop
              | coconv _ _ => simp [mmbPopExprs?] at hPop
          | proof _ _ => simp [mmbPopExprs?] at hPop
          | conv _ _ => simp [mmbPopExprs?] at hPop
          | coconv _ _ => simp [mmbPopExprs?] at hPop
      | succ n3 =>
        apply hGo
        have hge3 : n3 + 3 ≥ 3 := by omega
        have hcanon := MM0Nat.canonical_ofNat (n3 + 3)
        generalize hN : MM0Nat.ofNat (n3 + 3) = mn at hPop hcanon
        have hval : mn.toNat = n3 + 3 := by rw [← hN, MM0Nat.toNat_ofNat]
        cases mn with
        | z => simp [MM0Nat.toNat] at hval
        | b0 k =>
          cases k with
          | z => simp [MM0Nat.toNat] at hval
          | b0 _ => simpa [mmbPopExprs?] using hPop
          | b1 k2 =>
            cases k2 with
            | z => simp [MM0Nat.toNat] at hval
            | b0 _ => simpa [mmbPopExprs?] using hPop
            | b1 _ => simpa [mmbPopExprs?] using hPop
        | b1 k =>
          cases k with
          | z => simp [MM0Nat.toNat] at hval
          | b0 _ => simpa [mmbPopExprs?] using hPop
          | b1 _ => simpa [mmbPopExprs?] using hPop

theorem mmbStripBdlFn_refine {d tDeps : Nat} {mbdl : M0BoundDepList} {bdl : List (Nat × Finset Nat)}
    (hB : BdlRel mbdl bdl) :
    ∃ r, mmbStripBdlFn (DepSet.ofNat d) (DepSet.ofNat tDeps) mbdl = DepSet.ofNat r ∧
      bitFinset r = stripBdl (bitFinset d) (bitFinset tDeps) bdl := by
  induction hB generalizing d with
  | nil => exact ⟨d, rfl, rfl⟩
  | @cons j dm bd _ _ hdm _ ih =>
    simp only [mmbStripBdlFn, dsDisjointFn_ofNat, stripBdl]
    cases hdj : dsDisjointMask tDeps (2 ^ j) with
    | true =>
      have hnot : j ∉ bitFinset tDeps := (dsDisjointMask_single_iff tDeps j).mp hdj
      simp only [MBool.ofBool, mmbStripBdlGStep, hnot, ↓reduceIte]
      exact ih
    | false =>
      have hmem : j ∈ bitFinset tDeps := (dsDisjointMask_single_false_iff tDeps j).mp hdj
      simp only [MBool.ofBool, mmbStripBdlGStep, dsAndnotFn_ofNat, hmem, ↓reduceIte]
      obtain ⟨r, hr, hbf⟩ := ih (d := bitAndnot d dm)
      exact ⟨r, hr, by rw [bitFinset_bitAndnot, hdm] at hbf; exact hbf⟩

theorem mmbAddRetBdlFn_refine {acc retDeps : Nat} {mbdl : M0BoundDepList}
    {bdl : List (Nat × Finset Nat)} (hB : BdlRel mbdl bdl) :
    ∃ r, mmbAddRetBdlFn (DepSet.ofNat acc) (DepSet.ofNat retDeps) mbdl = DepSet.ofNat r ∧
      bitFinset r = addRetBdl (bitFinset acc) (bitFinset retDeps) bdl := by
  induction hB generalizing acc with
  | nil => exact ⟨acc, rfl, rfl⟩
  | @cons j dm bd _ _ hdm _ ih =>
    simp only [mmbAddRetBdlFn, dsDisjointFn_ofNat, addRetBdl]
    cases hdj : dsDisjointMask retDeps (2 ^ j) with
    | true =>
      have hnot : j ∉ bitFinset retDeps := (dsDisjointMask_single_iff retDeps j).mp hdj
      simp only [MBool.ofBool, mmbAddRetBdlGStep, hnot, ↓reduceIte]
      exact ih
    | false =>
      have hmem : j ∈ bitFinset retDeps := (dsDisjointMask_single_false_iff retDeps j).mp hdj
      simp only [MBool.ofBool, mmbAddRetBdlGStep, dsOrFn_ofNat, hmem, ↓reduceIte]
      obtain ⟨r, hr, hbf⟩ := ih (acc := acc ||| dm)
      exact ⟨r, hr, by rw [bitFinset_or, hdm] at hbf; exact hbf⟩

theorem mmbChkArgDepFn_refine {store : List Alloc} {me : M0MbExpr} {e : Nat}
    {target : ExprType} {dOut : DepSet}
    (hE : MbExprRel store me e)
    (hOk : mmbChkArgDepFn me (.ofBool target.bound) (.ofNat target.sort) = .ok dOut) :
    ∃ ty dm, (store[e]?).map (·.type) = some ty ∧
      ty.fits target = true ∧ dOut = DepSet.ofNat dm ∧ bitFinset dm = ty.deps := by
  cases hE with
  | @var _ pos pos' sort dm bnd deps hs hbf =>
    cases tb : target.bound with
    | false =>
      simp only [tb, MBool.ofBool, mmbChkArgDepFn, natEqFn_ofNat] at hOk
      cases hEq : decide (sort = target.sort) with
      | false => rw [hEq] at hOk; simp [mmbChkArgDepGFn] at hOk
      | true =>
        rw [hEq] at hOk
        simp only [mmbChkArgDepGFn, M0DepRes.ok.injEq] at hOk
        subst hOk
        have hso : sort = target.sort := of_decide_eq_true hEq
        exact ⟨⟨sort, bnd, deps⟩, dm, by simp [hs], by simp [ExprType.fits, tb, hso], rfl, hbf⟩
    | true =>
      cases bnd with
      | false => simp [tb, MBool.ofBool, mmbChkArgDepFn] at hOk
      | true =>
        simp only [tb, MBool.ofBool, mmbChkArgDepFn, natEqFn_ofNat] at hOk
        cases hEq : decide (sort = target.sort) with
        | false => rw [hEq] at hOk; simp [mmbChkArgDepGFn] at hOk
        | true =>
          rw [hEq] at hOk
          simp only [mmbChkArgDepGFn, M0DepRes.ok.injEq] at hOk
          subst hOk
          have hso : sort = target.sort := of_decide_eq_true hEq
          exact ⟨⟨sort, true, deps⟩, dm, by simp [hs], by simp [ExprType.fits, tb, hso], rfl, hbf⟩
  | @app _ tid sort dm deps margs args hs hbf _ =>
    cases tb : target.bound with
    | true => simp [tb, MBool.ofBool, mmbChkArgDepFn] at hOk
    | false =>
      simp only [tb, MBool.ofBool, mmbChkArgDepFn, natEqFn_ofNat] at hOk
      cases hEq : decide (sort = target.sort) with
      | false => rw [hEq] at hOk; simp [mmbChkArgDepGFn] at hOk
      | true =>
        rw [hEq] at hOk
        simp only [mmbChkArgDepGFn, M0DepRes.ok.injEq] at hOk
        subst hOk
        have hso : sort = target.sort := of_decide_eq_true hEq
        exact ⟨⟨sort, false, deps⟩, dm, by simp [hs], by simp [ExprType.fits, tb, hso], rfl, hbf⟩

private theorem mmbDefDeps?_refine {store : List Alloc}
    {margs : M0MbExprList} {args : List Nat}
    {mtys : M0MbTyList} {tys : List ExprType}
    {mbdl : M0BoundDepList} {bdl : List (Nat × Finset Nat)}
    {nb acc retDeps : Nat} {dOut : DepSet}
    (hA : MbExprListRel store margs args)
    (hT : MbTyListRel mtys tys)
    (hB : BdlRel mbdl bdl)
    (hOk : mmbDefDeps? margs mtys mbdl (.ofNat nb) (DepSet.ofNat acc) (DepSet.ofNat retDeps) =
      some (.ok dOut)) :
    ∃ types dm,
      args.mapM (fun e => (store[e]?).map (·.type)) = some types ∧
      (types.zip tys).all (fun (s, tgt) => s.fits tgt) = true ∧
      dOut = DepSet.ofNat dm ∧
      bitFinset dm = kmDefDeps tys types bdl nb (bitFinset acc) (bitFinset retDeps) := by
  induction args generalizing margs mtys tys mbdl bdl nb acc with
  | nil =>
    cases hA
    cases hT with
    | nil =>
      simp only [mmbDefDeps?, Option.some.injEq, M0DepRes.ok.injEq] at hOk
      obtain ⟨r, hr, hbf⟩ := mmbAddRetBdlFn_refine (acc := acc) (retDeps := retDeps) hB
      rw [hr] at hOk; subst hOk
      exact ⟨[], r, rfl, rfl, rfl, hbf⟩
    | cons _ _ => simp [mmbDefDeps?] at hOk
  | cons e rest ih =>
    cases hA with
    | @cons me _ mrest _ hE hRest =>
      cases hT with
      | nil => simp [mmbDefDeps?] at hOk
      | @cons mt ty mtRest tRest hMt hTRest =>
        rcases hMt with ⟨tdm, rfl, htdm⟩
        cases htb : ty.bound with
        | true =>
          simp only [htb, MBool.ofBool, mmbDefDeps?] at hOk
          cases hdr : mmbChkArgDepFn me .t (.ofNat ty.sort) with
          | err _ => rw [hdr] at hOk; simp [mmbDefDepsBStep] at hOk
          | ok ad =>
            rw [hdr] at hOk
            simp only [mmbDefDepsBStep, dsSingle?_ofNat, natIncFn_ofNat, bind, Option.bind] at hOk
            obtain ⟨sty, adm, hsty, hfits, rfl, hadm⟩ :=
              mmbChkArgDepFn_refine (target := ty) hE (by simpa [htb, MBool.ofBool] using hdr)
            obtain ⟨types, dm, hmap, hall, hdm, hbf⟩ :=
              ih hRest hTRest (.cons hadm hB) hOk
            exact ⟨sty :: types, dm, by simp [hsty, hmap], by simp [hfits, hall], hdm,
              by simpa [kmDefDeps, htb] using hbf⟩
        | false =>
          simp only [htb, MBool.ofBool, mmbDefDeps?] at hOk
          cases hdr : mmbChkArgDepFn me .f (.ofNat ty.sort) with
          | err _ => rw [hdr] at hOk; simp [mmbDefDepsRStep] at hOk
          | ok ad =>
            rw [hdr] at hOk
            simp only [mmbDefDepsRStep] at hOk
            obtain ⟨sty, adm, hsty, hfits, rfl, hadm⟩ :=
              mmbChkArgDepFn_refine (target := ty) hE (by simpa [htb, MBool.ofBool] using hdr)
            obtain ⟨d2, hd2, hbf2⟩ := mmbStripBdlFn_refine (d := adm) (tDeps := tdm) hB
            rw [hd2, dsOrFn_ofNat] at hOk
            obtain ⟨types, dm, hmap, hall, hdm, hbf⟩ := ih hRest hTRest hB hOk
            refine ⟨sty :: types, dm, by simp [hsty, hmap], by simp [hfits, hall], hdm, ?_⟩
            rw [kmDefDeps, htb]
            simpa [bitFinset_or, hbf2, hadm, htdm] using hbf

private theorem mmbThmTermDepsGo?_refine {store : List Alloc}
    {margs : M0MbExprList} {args : List Nat}
    {mtys : M0MbTyList} {tys : List ExprType}
    {acc : Nat} {dOut : DepSet}
    (hA : MbExprListRel store margs args)
    (hT : MbTyListRel mtys tys)
    (hOk : mmbThmTermDepsGo? margs mtys (DepSet.ofNat acc) = some (.ok dOut)) :
    ∃ types dm,
      args.mapM (fun e => (store[e]?).map (·.type)) = some types ∧
      (types.zip tys).all (fun (s, tgt) => s.fits tgt) = true ∧
      dOut = DepSet.ofNat dm ∧
      bitFinset dm = bitFinset acc ∪ types.foldr (fun s u => s.deps ∪ u) ∅ := by
  induction args generalizing margs mtys tys acc with
  | nil =>
    cases hA
    cases hT with
    | nil =>
      simp only [mmbThmTermDepsGo?, Option.some.injEq, M0DepRes.ok.injEq] at hOk
      subst hOk
      exact ⟨[], acc, rfl, rfl, rfl, by simp⟩
    | cons _ _ => simp [mmbThmTermDepsGo?] at hOk
  | cons e rest ih =>
    cases hA with
    | @cons me _ mrest _ hE hRest =>
      cases hT with
      | nil => simp [mmbThmTermDepsGo?] at hOk
      | @cons mt ty mtRest tRest hMt hTRest =>
        rcases hMt with ⟨tdm, rfl, _⟩
        simp only [mmbThmTermDepsGo?] at hOk
        cases hdr : mmbChkArgDepFn me (.ofBool ty.bound) (.ofNat ty.sort) with
        | err _ => rw [hdr] at hOk; simp [mmbThmTermDepsGo2Step] at hOk
        | ok ad =>
          rw [hdr] at hOk
          obtain ⟨sty, adm, hsty, hfits, rfl, hadm⟩ := mmbChkArgDepFn_refine hE hdr
          simp only [mmbThmTermDepsGo2Step, dsOrFn_ofNat] at hOk
          obtain ⟨types, dm, hmap, hall, hdm, hbf⟩ := ih hRest hTRest hOk
          refine ⟨sty :: types, dm, by simp [hsty, hmap], by simp [hfits, hall], hdm, ?_⟩
          rw [hbf, bitFinset_or, hadm, List.foldr_cons, Finset.union_assoc]

theorem mmbThmTermDeps?_refine {store : List Alloc}
    {margs : M0MbExprList} {args : List Nat}
    {mtys : M0MbTyList} {tys : List ExprType} {dOut : DepSet}
    (hA : MbExprListRel store margs args) (hT : MbTyListRel mtys tys)
    (hOk : mmbThmTermDeps? margs mtys = some (.ok dOut)) :
    ∃ types dm,
      args.mapM (fun e => (store[e]?).map (·.type)) = some types ∧
      (types.zip tys).all (fun (s, tgt) => s.fits tgt) = true ∧
      dOut = DepSet.ofNat dm ∧
      bitFinset dm = types.foldr (fun s u => s.deps ∪ u) ∅ := by
  cases hA with
  | nil =>
    cases hT with
    | nil =>
      simp only [mmbThmTermDeps?, Option.some.injEq, M0DepRes.ok.injEq] at hOk
      subst hOk
      exact ⟨[], 0, rfl, rfl, DepSet.ofNat_zero.symm, by simp⟩
    | cons _ _ => simp [mmbThmTermDeps?] at hOk
  | @cons me e mrest rest hE hRest =>
    cases hT with
    | nil => simp [mmbThmTermDeps?] at hOk
    | @cons mt ty mtRest tRest hMt hTRest =>
      rcases hMt with ⟨tdm, rfl, _⟩
      simp only [mmbThmTermDeps?] at hOk
      cases hdr : mmbChkArgDepFn me (.ofBool ty.bound) (.ofNat ty.sort) with
      | err _ => rw [hdr] at hOk; simp [mmbThmTermDeps1?] at hOk
      | ok ad =>
        rw [hdr] at hOk
        obtain ⟨sty, adm, hsty, hfits, rfl, hadm⟩ := mmbChkArgDepFn_refine hE hdr
        cases hRest with
        | nil =>
          cases hTRest with
          | nil =>
            simp only [mmbThmTermDeps1?, Option.some.injEq, M0DepRes.ok.injEq] at hOk
            subst hOk
            exact ⟨[sty], adm, by simp [hsty], by simp [hfits], rfl, by simp [hadm]⟩
          | cons _ _ => simp [mmbThmTermDeps1?] at hOk
        | @cons me2 e2 mrest2 rest2 hE2 hRest2 =>
          cases hTRest with
          | nil => simp [mmbThmTermDeps1?] at hOk
          | @cons mt2 ty2 mtRest2 tRest2 hMt2 hTRest2 =>
            rcases hMt2 with ⟨tdm2, rfl, _⟩
            simp only [mmbThmTermDeps1?] at hOk
            cases hdr2 : mmbChkArgDepFn me2 (.ofBool ty2.bound) (.ofNat ty2.sort) with
            | err _ => rw [hdr2] at hOk; simp [mmbThmTermDepsGo2?, mmbThmTermDepsGo2Step] at hOk
            | ok ad2 =>
              rw [hdr2] at hOk
              obtain ⟨sty2, adm2, hsty2, hfits2, rfl, hadm2⟩ := mmbChkArgDepFn_refine hE2 hdr2
              simp only [mmbThmTermDepsGo2?, mmbThmTermDepsGo2Step, dsOrFn_ofNat] at hOk
              obtain ⟨types, dm, hmap, hall, hdm, hbf⟩ :=
                mmbThmTermDepsGo?_refine hRest2 hTRest2 hOk
              refine ⟨sty :: sty2 :: types, dm, by simp [hsty, hsty2, hmap],
                by simp [hfits, hfits2, hall], hdm, ?_⟩
              rw [hbf, bitFinset_or, hadm, hadm2, List.foldr_cons, List.foldr_cons,
                Finset.union_assoc]

theorem mmbTermDeps?_refine {store : List Alloc} {mode : Mode}
    {margs : M0MbExprList} {args : List Nat}
    {mtys : M0MbTyList} {tys : List ExprType}
    {mret : M0MbTy} {ret : ExprType} {dOut : DepSet}
    (hA : MbExprListRel store margs args) (hT : MbTyListRel mtys tys) (hR : MbTyRel mret ret)
    (hOk : mmbTermDeps? (ofMode mode) margs mtys mret = some (.ok dOut)) :
    ∃ types dm,
      args.mapM (fun e => (store[e]?).map (·.type)) = some types ∧
      (types.zip tys).all (fun (s, tgt) => s.fits tgt) = true ∧
      dOut = DepSet.ofNat dm ∧
      bitFinset dm = kmAppDeps mode tys ret types := by
  cases mode with
  | assertion =>
    simpa [ofMode, mmbTermDeps?, kmAppDeps] using mmbThmTermDeps?_refine hA hT hOk
  | definition =>
    rcases hR with ⟨rdm, rfl, hrdm⟩
    simp only [ofMode, mmbTermDeps?] at hOk
    obtain ⟨types, dm, hmap, hall, hdm, hbf⟩ :=
      mmbDefDeps?_refine (nb := 0) (acc := 0) (retDeps := rdm) hA hT .nil
        (by simpa [MM0Nat.ofNat_zero, DepSet.ofNat_zero] using hOk)
    exact ⟨types, dm, hmap, hall, hdm, by simpa [kmAppDeps, hrdm] using hbf⟩

theorem mmbTermBld2?_refine {tables : Tables} {mode : Mode} {st : State}
    {tid : Nat} {te : TermEntry}
    {margs : M0MbExprList} {args : List Nat}
    {mstk2 : M0SlotList} {stk2 : List Elem}
    {argTys : M0MbTyList} {retTy : M0MbTy} {isDef isLocal : MBool} {ucs : M0UCmdList}
    {me : M0MbExpr} {mstkOut : M0SlotList} {naOut : MM0Nat}
    (hTe : tables.terms[tid]? = some te)
    (hSort : te.ret.sort = te.sort)
    (hArgsT : MbTyListRel argTys te.args) (hRetT : MbTyRel retTy te.ret)
    (hPop : st.popExprs te.args.length = some (args, { st with stack := stk2 }))
    (hA : MbExprListRel st.store margs args) (hS2 : SlotListRel st.store mstk2 stk2)
    (hBld : mmbTermBld2? (.ok margs mstk2) (.ofNat tid) (.ofNat st.store.length) (ofMode mode)
      (.entry (.ofNat te.args.length) isDef retTy argTys ucs isLocal) =
      some (.ok me mstkOut naOut)) :
    ∃ (st' : State),
      kmStep tables mode .strict st (.term tid) = some st' ∧
      mstkOut = mstk2 ∧
      naOut = .ofNat st'.store.length ∧
      MbExprRel st'.store me st.store.length ∧
      SlotListRel st'.store (.cons (.expr me) mstkOut) st'.stack ∧
      st'.heap = st.heap ∧ st'.hyps = st.hyps ∧ st'.nextBound = st.nextBound ∧
      st'.store = st.store ++
        [⟨.app tid args, ⟨te.sort, false, kmAppDeps mode te.args te.ret
          ((args.mapM st.typeOf).getD [])⟩⟩] ∧
      (kmStep tables mode .strict st (.termSave tid) =
        some { st' with heap := st'.heap ++ [.expr st.store.length] }) := by
  simp only [mmbTermBld2?, bind, Option.bind] at hBld
  cases htd : mmbTermDeps? (ofMode mode) margs argTys retTy with
  | none => rw [htd] at hBld; simp at hBld
  | some dr =>
    rw [htd] at hBld
    cases dr with
    | err _ => simp [mmbTermBld3Fn] at hBld
    | ok dOut =>
      rcases hRetT with ⟨rdm, rfl, hrdm⟩
      simp only [mmbTermBld3Fn, natIncFn_ofNat, Option.some.injEq, M0BuildRes.ok.injEq] at hBld
      rcases hBld with ⟨rfl, rfl, rfl⟩
      obtain ⟨types, dm, hmap, hall, rfl, hbf⟩ :=
        mmbTermDeps?_refine hA hArgsT ⟨rdm, rfl, hrdm⟩ htd
      have hmap' : args.mapM ({ st with stack := stk2 } : State).typeOf = some types := hmap
      let ty : ExprType := ⟨te.sort, false, kmAppDeps mode te.args te.ret types⟩
      let st' : State := ({ st with stack := stk2 }.alloc ⟨.app tid args, ty⟩).1.push
        (.expr st.store.length)
      have hStepT : kmStep tables mode .strict st (.term tid) = some st' := by
        simp [kmStep, hTe, hPop, hmap', hall, st', ty, State.alloc, State.push]
      have hStepTS : kmStep tables mode .strict st (.termSave tid) =
          some { st' with heap := st'.heap ++ [.expr st.store.length] } := by
        simp [kmStep, hTe, hPop, hmap', hall, st', ty, State.alloc, State.push]
      have hStore : st'.store = st.store ++ [⟨.app tid args, ty⟩] := rfl
      have hMe : MbExprRel st'.store
          (.app (.ofNat st.store.length) (.ofNat tid) (.ofNat te.ret.sort) (DepSet.ofNat dm) margs)
          st.store.length := by
        rw [hSort]
        exact .app (store := st'.store) (args := args) (by rw [hStore]; simp [ty]) hbf
          (by rw [hStore]; exact mbExprListRel_mono hA)
      refine ⟨st', hStepT, rfl, by simp [hStore], hMe,
        .cons (.expr hMe) (by rw [hStore]; exact slotListRel_mono hS2), rfl, rfl, rfl,
        ?_, hStepTS⟩
      rw [hStore]
      have hmap0 : args.mapM st.typeOf = some types := hmap
      simp [ty, hmap0]

theorem mmbTermBuild?_refine {tables : Tables} {mode : Mode} {st : State}
    {tid : Nat} {me : M0MbExpr} {mstkOut : M0SlotList} {naOut : MM0Nat}
    {t : M0Thy} {mhyps : M0MbExprList} {hl : M0MbHoles} {mstk : M0SlotList}
    (hThy : ThyMmbRel t tables)
    (hStk : SlotListRel st.store mstk st.stack)
    (hArity : StoreArityOk tables.terms st.store)
    (hBld : mmbTermBuild?
      (tblGetFn (mmbCtxTtFn (.mbctx (.mbenv t (ofMode mode) .strict) (.ofNat st.nextBound) mhyps hl)) (.ofNat tid))
      (.ofNat tid) mstk (.ofNat st.store.length)
      (.mbctx (.mbenv t (ofMode mode) .strict) (.ofNat st.nextBound) mhyps hl) =
      some (.ok me mstkOut naOut)) :
    ∃ (st' : State),
      kmStep tables mode .strict st (.term tid) = some st' ∧
      kmStep tables mode .strict st (.termSave tid) =
        some { st' with heap := st'.heap ++ [.expr st.store.length] } ∧
      naOut = .ofNat st'.store.length ∧
      MbExprRel st'.store me st.store.length ∧
      SlotListRel st'.store (.cons (.expr me) mstkOut) st'.stack ∧
      st'.heap = st.heap ∧ st'.hyps = st.hyps ∧ st'.nextBound = st.nextBound ∧
      StoreArityOk tables.terms st'.store ∧
      (∃ extra, st'.store = st.store ++ extra) := by
  rcases hThy with ⟨stT, ttT, ktT, htT, rfl, _, hTT, _⟩
  simp only [mmbCtxTtFn] at hBld
  by_cases hlt : tid < tables.terms.length
  · have hTe : tables.terms[tid]? = some tables.terms[tid] := List.getElem?_eq_getElem hlt
    obtain ⟨hSort, argTys, retTy, isLocal, hArgsT, hRetT, hGet⟩ := hTT.2.1 tid hlt
    set te := tables.terms[tid]
    have hCell : ∃ isDef ucs,
        tblGetFn ttT (.ofNat tid) =
          .term (.entry (.ofNat te.args.length) isDef retTy argTys ucs isLocal) := by
      cases hval : te.value with
      | none => rw [hval] at hGet; exact ⟨.f, .nil, hGet⟩
      | some u => rw [hval] at hGet; exact ⟨.t, ofUnifyCmdList u, hGet⟩
    obtain ⟨isDef, ucs, hCell⟩ := hCell
    rw [hCell] at hBld
    simp only [mmbTermBuild?, mmbCtxModeFn] at hBld
    cases mode with
    | definition =>
      simp only [ofMode, mmbTermBuildM?, mmbTeNargsFn, bind, Option.bind] at hBld
      cases hP : mmbPopExprs? (.ofNat te.args.length) mstk with
      | none => rw [hP] at hBld; simp at hBld
      | some pr =>
        rw [hP] at hBld
        cases pr with
        | err _ => simp [mmbTermBld2?] at hBld
        | ok margs mstk2 =>
          obtain ⟨args, stk2, hA, hS2, hPopFn⟩ := mmbPopExprs?_refine hStk hP
          have hPop := hPopFn st rfl
          have hArgsLen : args.length = te.args.length := State.popExprs_count st _ _ args hPop
          obtain ⟨st', hT, _, hNa, hMe, hSOut, hHp, hHy, hNb, hSt, hTS⟩ :=
            mmbTermBld2?_refine (mode := .definition) hTe hSort hArgsT hRetT
              hPop hA hS2 hBld
          exact ⟨st', hT, hTS, hNa, hMe, hSOut, hHp, hHy, hNb,
            by rw [hSt]; exact storeArityOk_append_app hArity hTe hArgsLen, ⟨_, hSt⟩⟩
    | assertion =>
      simp only [ofMode, mmbTermBuildM?, mmbTeNargsFn] at hBld
      cases hLen : te.args with
      | nil =>
        rw [hLen] at hArgsT hBld
        cases hArgsT
        rcases hRetT with ⟨rdm, rfl, _⟩
        rw [List.length_nil, MM0Nat.ofNat_zero] at hBld
        simp only [mmbTermBuildThm?, natIncFn_ofNat, Option.some.injEq, M0BuildRes.ok.injEq] at hBld
        rcases hBld with ⟨rfl, rfl, rfl⟩
        let ty : ExprType := ⟨te.sort, false, ∅⟩
        let st' : State := (st.alloc ⟨.app tid [], ty⟩).1.push (.expr st.store.length)
        have hPop : st.popExprs 0 = some ([], st) := rfl
        have hT : kmStep tables .assertion .strict st (.term tid) = some st' := by
          simp [kmStep, hTe, hLen, hPop, kmAppDeps, st', ty, State.alloc, State.push]
        have hTS : kmStep tables .assertion .strict st (.termSave tid) =
            some { st' with heap := st'.heap ++ [.expr st.store.length] } := by
          simp [kmStep, hTe, hLen, hPop, kmAppDeps, st', ty, State.alloc, State.push]
        have hStore : st'.store = st.store ++ [⟨.app tid [], ty⟩] := rfl
        have hMe : MbExprRel st'.store
            (.app (.ofNat st.store.length) (.ofNat tid) (.ofNat te.ret.sort) .z .nil)
            st.store.length := by
          rw [hSort, ← DepSet.ofNat_zero]
          exact .app (store := st'.store) (args := []) (by rw [hStore]; simp [ty]) bitFinset_zero .nil
        exact ⟨st', hT, hTS, by simp [hStore], hMe,
          .cons (.expr hMe) (by rw [hStore]; exact slotListRel_mono hStk), rfl, rfl, rfl,
          by rw [hStore]; exact storeArityOk_append_app hArity hTe (by simp [hLen]), ⟨_, hStore⟩⟩
      | cons t0 rest1 =>
        cases rest1 with
        | nil =>
          rw [hLen] at hArgsT hBld
          cases hArgsT with
          | cons hMt0 hNil =>
            cases hNil
            rcases hMt0 with ⟨tdm0, rfl, _⟩
            rcases hRetT with ⟨rdm, rfl, _⟩
            have h1 : MM0Nat.ofNat 1 = .b1 .z := by
              rw [MM0Nat.ofNat_odd (n := 1) (by omega), MM0Nat.ofNat_zero]
            simp only [List.length_singleton, h1] at hBld
            rcases st with ⟨store, stack, heap, hyps, nextBound, varCount⟩
            cases hStk with
            | nil => simp [mmbTermBuildThm?] at hBld
            | @cons _ _ _ stkRest hSl0 hSRest0 =>
              cases hSl0 with
              | proof _ _ => simp [mmbTermBuildThm?] at hBld
              | conv _ _ => simp [mmbTermBuildThm?] at hBld
              | coconv _ _ => simp [mmbTermBuildThm?] at hBld
              | @expr me0 e0 hE0 =>
                simp only [mmbTermBuildThm?] at hBld
                cases hdr : mmbChkArgDepFn me0 (.ofBool t0.bound) (.ofNat t0.sort) with
                | err _ => rw [hdr] at hBld; simp [mmbTermThm1Fn] at hBld
                | ok d0 =>
                  rw [hdr] at hBld
                  simp only [mmbTermThm1Fn, natIncFn_ofNat, Option.some.injEq,
                    M0BuildRes.ok.injEq] at hBld
                  rcases hBld with ⟨rfl, rfl, rfl⟩
                  obtain ⟨sty0, dm0, hsty0, hfits0, rfl, hbf0⟩ := mmbChkArgDepFn_refine hE0 hdr
                  let ty : ExprType := ⟨te.sort, false, sty0.deps⟩
                  let st1 : State := ⟨store, stkRest, heap, hyps, nextBound, varCount⟩
                  let st' : State := (st1.alloc ⟨.app tid [e0], ty⟩).1.push (.expr store.length)
                  have hPop : (⟨store, .expr e0 :: stkRest, heap, hyps, nextBound, varCount⟩ : State).popExprs 1 =
                      some ([e0], st1) := by
                    simp [State.popExprs, State.popExpr, State.pop, st1]
                  have hT : kmStep tables .assertion .strict
                      ⟨store, .expr e0 :: stkRest, heap, hyps, nextBound, varCount⟩ (.term tid) = some st' := by
                    simp [kmStep, hTe, hLen, hPop, State.typeOf, st1, hsty0, hfits0,
                      kmAppDeps, st', ty, State.alloc, State.push]
                  have hTS : kmStep tables .assertion .strict
                      ⟨store, .expr e0 :: stkRest, heap, hyps, nextBound, varCount⟩ (.termSave tid) =
                      some { st' with heap := st'.heap ++ [.expr store.length] } := by
                    simp [kmStep, hTe, hLen, hPop, State.typeOf, st1, hsty0, hfits0,
                      kmAppDeps, st', ty, State.alloc, State.push]
                  have hStore : st'.store = store ++ [⟨.app tid [e0], ty⟩] := rfl
                  have hMe : MbExprRel st'.store
                      (.app (.ofNat store.length) (.ofNat tid) (.ofNat te.ret.sort)
                        (DepSet.ofNat dm0) (.cons me0 .nil))
                      store.length := by
                    rw [hSort]
                    exact .app (store := st'.store) (args := [e0]) (by rw [hStore]; simp [ty]) hbf0
                      (.cons (by rw [hStore]; exact mbExprRel_mono hE0) .nil)
                  exact ⟨st', hT, hTS, by simp [hStore], hMe,
                    .cons (.expr hMe) (by rw [hStore]; exact slotListRel_mono hSRest0), rfl, rfl, rfl,
                    by rw [hStore]; exact storeArityOk_append_app hArity hTe (by simp [hLen]),
                    ⟨_, hStore⟩⟩
        | cons t1 rest2 =>
          cases rest2 with
          | nil =>
            rw [hLen] at hArgsT hBld
            cases hArgsT with
            | cons hMt0 hTRest1 =>
              cases hTRest1 with
              | cons hMt1 hNil =>
                cases hNil
                rcases hMt0 with ⟨tdm0, rfl, _⟩
                rcases hMt1 with ⟨tdm1, rfl, _⟩
                rcases hRetT with ⟨rdm, rfl, _⟩
                have h2 : MM0Nat.ofNat 2 = .b0 (.b1 .z) := by
                  rw [MM0Nat.ofNat_even (n := 2) (by omega) (by omega),
                    MM0Nat.ofNat_odd (n := 1) (by omega), MM0Nat.ofNat_zero]
                simp only [List.length_cons, List.length_nil, h2] at hBld
                rcases st with ⟨store, stack, heap, hyps, nextBound, varCount⟩
                cases hStk with
                | nil => simp [mmbTermBuildThm?] at hBld
                | cons hSl1 hSRest1 =>
                  cases hSl1 with
                  | proof _ _ => simp [mmbTermBuildThm?] at hBld
                  | conv _ _ => simp [mmbTermBuildThm?] at hBld
                  | coconv _ _ => simp [mmbTermBuildThm?] at hBld
                  | @expr me1 e1 hE1 =>
                    cases hSRest1 with
                    | nil => simp [mmbTermBuildThm?] at hBld
                    | @cons _ _ _ stkRest hSl0 hSRest0 =>
                      cases hSl0 with
                      | proof _ _ => simp [mmbTermBuildThm?] at hBld
                      | conv _ _ => simp [mmbTermBuildThm?] at hBld
                      | coconv _ _ => simp [mmbTermBuildThm?] at hBld
                      | @expr me0 e0 hE0 =>
                        simp only [mmbTermBuildThm?, mmbChk2argDepsFn] at hBld
                        cases hdr0 : mmbChkArgDepFn me0 (.ofBool t0.bound) (.ofNat t0.sort) with
                        | err _ => rw [hdr0] at hBld; simp [mmbChk2argDeps2Fn, mmbTermThm2Fn] at hBld
                        | ok d0 =>
                          rw [hdr0] at hBld
                          simp only [mmbChk2argDeps2Fn] at hBld
                          cases hdr1 : mmbChkArgDepFn me1 (.ofBool t1.bound) (.ofNat t1.sort) with
                          | err _ => rw [hdr1] at hBld; simp [mmbChk2argDeps3Fn, mmbTermThm2Fn] at hBld
                          | ok d1 =>
                            rw [hdr1] at hBld
                            obtain ⟨sty0, dm0, hsty0, hfits0, rfl, hbf0⟩ := mmbChkArgDepFn_refine hE0 hdr0
                            obtain ⟨sty1, dm1, hsty1, hfits1, rfl, hbf1⟩ := mmbChkArgDepFn_refine hE1 hdr1
                            simp only [mmbChk2argDeps3Fn, dsOrFn_ofNat, mmbTermThm2Fn,
                              natIncFn_ofNat, Option.some.injEq, M0BuildRes.ok.injEq] at hBld
                            rcases hBld with ⟨rfl, rfl, rfl⟩
                            let ty : ExprType := ⟨te.sort, false, sty0.deps ∪ sty1.deps⟩
                            let st1 : State := ⟨store, stkRest, heap, hyps, nextBound, varCount⟩
                            let st' : State := (st1.alloc ⟨.app tid [e0, e1], ty⟩).1.push (.expr store.length)
                            have hPop : (⟨store, .expr e1 :: .expr e0 :: stkRest, heap, hyps, nextBound, varCount⟩ : State).popExprs 2 =
                                some ([e0, e1], st1) := by
                              simp [State.popExprs, State.popExpr, State.pop, st1]
                            have hT : kmStep tables .assertion .strict
                                ⟨store, .expr e1 :: .expr e0 :: stkRest, heap, hyps, nextBound, varCount⟩ (.term tid) = some st' := by
                              simp [kmStep, hTe, hLen, hPop, State.typeOf, st1, hsty0, hsty1,
                                hfits0, hfits1, kmAppDeps, st', ty, State.alloc, State.push]
                            have hTS : kmStep tables .assertion .strict
                                ⟨store, .expr e1 :: .expr e0 :: stkRest, heap, hyps, nextBound, varCount⟩ (.termSave tid) =
                                some { st' with heap := st'.heap ++ [.expr store.length] } := by
                              simp [kmStep, hTe, hLen, hPop, State.typeOf, st1, hsty0, hsty1,
                                hfits0, hfits1, kmAppDeps, st', ty, State.alloc, State.push]
                            have hStore : st'.store = store ++ [⟨.app tid [e0, e1], ty⟩] := rfl
                            have hMe : MbExprRel st'.store
                                (.app (.ofNat store.length) (.ofNat tid) (.ofNat te.ret.sort)
                                  (DepSet.ofNat (dm0 ||| dm1)) (.cons me0 (.cons me1 .nil)))
                                store.length := by
                              rw [hSort]
                              exact .app (store := st'.store) (args := [e0, e1])
                                (deps := sty0.deps ∪ sty1.deps)
                                (by rw [hStore]; simp [ty])
                                (by rw [bitFinset_or, hbf0, hbf1])
                                (.cons (by rw [hStore]; exact mbExprRel_mono hE0)
                                  (.cons (by rw [hStore]; exact mbExprRel_mono hE1) .nil))
                            exact ⟨st', hT, hTS, by simp [hStore], hMe,
                              .cons (.expr hMe) (by rw [hStore]; exact slotListRel_mono hSRest0), rfl, rfl, rfl,
                              by rw [hStore]; exact storeArityOk_append_app hArity hTe (by simp [hLen]),
                              ⟨_, hStore⟩⟩
          | cons t2 rest3 =>
            have hge3 : (t0 :: t1 :: t2 :: rest3).length ≥ 3 := by simp
            have hBldGo : ((mmbPopExprsGo? (.ofNat te.args.length) mstk .nil).bind
                (fun pr => mmbTermBld2? pr (.ofNat tid) (.ofNat st.store.length) .thmK
                  (.entry (.ofNat te.args.length) isDef retTy argTys ucs isLocal))) =
                some (.ok me mstkOut naOut) := by
              rw [hLen] at hBld ⊢
              generalize hN : MM0Nat.ofNat (t0 :: t1 :: t2 :: rest3).length = mn at hBld ⊢
              have hval : mn.toNat ≥ 3 := by rw [← hN, MM0Nat.toNat_ofNat]; exact hge3
              cases mn with
              | z => simp [MM0Nat.toNat] at hval
              | b0 k =>
                cases k with
                | z => simp [MM0Nat.toNat] at hval
                | b0 _ => simpa [mmbTermBuildThm?] using hBld
                | b1 k2 =>
                  cases k2 with
                  | z => simp [MM0Nat.toNat] at hval
                  | b0 _ => simpa [mmbTermBuildThm?] using hBld
                  | b1 _ => simpa [mmbTermBuildThm?] using hBld
              | b1 k =>
                cases k with
                | z => simp [MM0Nat.toNat] at hval
                | b0 _ => simpa [mmbTermBuildThm?] using hBld
                | b1 _ => simpa [mmbTermBuildThm?] using hBld
            cases hP : mmbPopExprsGo? (.ofNat te.args.length) mstk .nil with
            | none => rw [hP] at hBldGo; simp at hBldGo
            | some pr =>
              rw [hP, Option.bind_some] at hBldGo
              cases pr with
              | err _ => simp [mmbTermBld2?] at hBldGo
              | ok margs mstk2 =>
                obtain ⟨args, stk2, hA, hS2, hPopFn⟩ :=
                  mmbPopExprsGo?_refine te.args.length mstk st.stack .nil [] margs mstk2 hStk .nil hP
                have hPop := hPopFn st rfl
                have hArgsLen : args.length = te.args.length := State.popExprs_count st _ _ args hPop
                obtain ⟨st', hT, _, hNa, hMe, hSOut, hHp, hHy, hNb, hSt, hTS⟩ :=
                  mmbTermBld2?_refine (mode := .assertion) hTe hSort hArgsT hRetT
                    hPop (by simpa using hA) hS2 hBldGo
                exact ⟨st', hT, hTS, hNa, hMe, hSOut, hHp, hHy, hNb,
                  by rw [hSt]; exact storeArityOk_append_app hArity hTe hArgsLen, ⟨_, hSt⟩⟩
  · rw [hTT.2.2 tid (Nat.le_of_not_lt hlt)] at hBld
    simp [mmbTermBuild?] at hBld

/-- Exact refinement of `mmb.uheap-disj`: agrees with `uheap.all` disjointness predicate. -/
private theorem mmbUheapDisjFn_refine_go {store : List Alloc} {uh : M0Table}
    {uheap : List (Nat × Bool)} {dm : Nat}
    (hU : UHeapTableRel store uh (.ofNat uheap.length) uheap) :
    ∀ (i : Nat), i ≤ uheap.length →
      mmbUheapDisjFn uh (.ofNat i) (.ofNat uheap.length) (DepSet.ofNat dm) =
        .ofBool ((uheap.drop i).all (fun (entry, saved) => saved ||
          ((store[entry]?).map (fun a => decide (Disjoint a.type.deps (bitFinset dm)))).getD false)) := by
  intro i hi
  induction d : uheap.length - i generalizing i with
  | zero =>
    have heq : i = uheap.length := by omega
    subst heq
    rw [mmbUheapDisjFn_eq, natLtFn_ofNat]
    have hlt : decide (uheap.length < uheap.length) = false := by simp
    rw [hlt, List.drop_of_length_le (Nat.le_refl _)]
    rfl
  | succ d' ih =>
    have hlt : i < uheap.length := by omega
    rw [mmbUheapDisjFn_eq, natLtFn_ofNat]
    have hdec : decide (i < uheap.length) = true := decide_eq_true hlt
    rw [hdec]
    simp only [MBool.ofBool, mmbUheapDisjGFn]
    obtain ⟨me, hMe, hGet⟩ := hU.2 i hlt
    rw [List.drop_eq_getElem_cons hlt, List.all_cons]
    cases hs : uheap[i].2 with
    | true =>
      rw [hs] at hGet
      simp only [hGet, ↓reduceIte, mmbUheapDisjCFn, natIncFn_ofNat, Bool.true_or, Bool.true_and]
      exact ih (i + 1) (by omega) (by omega)
    | false =>
      rw [hs] at hGet
      simp only [hGet, Bool.false_eq_true, ↓reduceIte, mmbUheapDisjCFn, natIncFn_ofNat, Bool.false_or]
      obtain ⟨_, ty, adm, hst, _, _, hdp, hbf⟩ := mbExprRel_fields hMe
      rw [hdp, dsDisjointFn_ofNat, hst]
      rw [ih (i + 1) (by omega) (by omega)]
      have hdjEq : dsDisjointMask adm dm = decide (Disjoint ty.deps (bitFinset dm)) := by
        cases h1 : dsDisjointMask adm dm with
        | true =>
          have h2 : Disjoint (bitFinset adm) (bitFinset dm) := (dsDisjointMask_iff adm dm).mp h1
          rw [hbf] at h2
          simp [h2]
        | false =>
          have h2 : ¬ Disjoint (bitFinset adm) (bitFinset dm) := by
            intro hc
            have := (dsDisjointMask_iff adm dm).mpr hc
            rw [h1] at this; cases this
          rw [hbf] at h2
          simp [h2]
      rw [hdjEq]
      simp only [Option.map_some, Option.getD_some]
      cases decide (Disjoint ty.deps (bitFinset dm)) <;> cases (uheap.drop (i + 1)).all _ <;> rfl

theorem mmbUheapDisjFn_refine {store : List Alloc} {uh : M0Table} {uhp : MM0Nat}
    {uheap : List (Nat × Bool)} {dm : Nat}
    (hU : UHeapTableRel store uh uhp uheap) :
    mmbUheapDisjFn uh .z uhp (DepSet.ofNat dm) =
      .ofBool (uheap.all (fun (entry, saved) => saved ||
        ((store[entry]?).map (fun a => decide (Disjoint a.type.deps (bitFinset dm)))).getD false)) := by
  rcases hU with ⟨rfl, hIn⟩
  simpa [MM0Nat.ofNat_zero] using
    mmbUheapDisjFn_refine_go ⟨rfl, hIn⟩ 0 (Nat.zero_le _)

theorem mmbAllDisjBdlFn_refine {dm tdm : Nat} {mbdl : M0BoundDepList}
    {bdl : List (Nat × Finset Nat)} (hB : BdlRel mbdl bdl) :
    mmbAllDisjBdlFn (DepSet.ofNat dm) (DepSet.ofNat tdm) mbdl =
      .ofBool (checkRegDv (bitFinset dm) (bitFinset tdm) bdl) := by
  induction hB with
  | nil => rfl
  | @cons j bdm bd _ _ hbdm _ ih =>
    simp only [mmbAllDisjBdlFn, dsDisjointFn_ofNat, ih, checkRegDv]
    have hmem : (!dsDisjointMask tdm (2 ^ j)) = decide (j ∈ bitFinset tdm) := by
      cases h : dsDisjointMask tdm (2 ^ j) with
      | true =>
        have hnot := (dsDisjointMask_single_iff tdm j).mp h
        simp [hnot]
      | false =>
        have hyes := (dsDisjointMask_single_false_iff tdm j).mp h
        simp [hyes]
    have hdj : dsDisjointMask bdm dm = decide (Disjoint bd (bitFinset dm)) := by
      rw [← hbdm]
      cases h : dsDisjointMask bdm dm with
      | true => simp [(dsDisjointMask_iff bdm dm).mp h]
      | false =>
        have hn : ¬ Disjoint (bitFinset bdm) (bitFinset dm) := fun hc => by
          have := (dsDisjointMask_iff bdm dm).mpr hc; rw [h] at this; cases this
        simp [hn]
    have hNot : boolNotFn (.ofBool (dsDisjointMask tdm (2 ^ j))) = .ofBool (!dsDisjointMask tdm (2 ^ j)) := by
      cases dsDisjointMask tdm (2 ^ j) <;> rfl
    rw [hNot, hmem, hdj]
    cases decide (j ∈ bitFinset tdm) <;> cases decide (Disjoint bd (bitFinset dm)) <;>
      cases checkRegDv (bitFinset dm) (bitFinset tdm) _ <;> rfl

private theorem uheap_all_arg_disj_eq {store : List Alloc} {es : List Nat} {earlier : List ExprType}
    {deps : Finset Nat}
    (hMap : es.mapM (fun e => (store[e]?).map (·.type)) = some earlier) :
    (es.map (·, false)).all (fun (entry, saved) => saved ||
      ((store[entry]?).map (fun a => decide (Disjoint a.type.deps deps))).getD false) =
    earlier.all (fun prev => decide (Disjoint prev.deps deps)) := by
  induction es generalizing earlier with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hMap
    subst hMap; rfl
  | cons e rest ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hMap
    cases hst : (store[e]?).map (·.type) with
    | none => rw [hst] at hMap; simp at hMap
    | some ty =>
      rw [hst] at hMap
      cases hrest : rest.mapM (fun e => (store[e]?).map (·.type)) with
      | none => rw [hrest] at hMap; simp at hMap
      | some tys =>
        rw [hrest] at hMap
        simp only [Option.pure_def, Option.some.injEq] at hMap
        subst hMap
        obtain ⟨alloc, ha, rfl⟩ := Option.map_eq_some_iff.mp hst
        simp only [List.map_cons, List.all_cons, Bool.false_or, ha, Option.map_some, Option.getD_some]
        rw [ih hrest]

private theorem mmbCtaGo?_refine {store : List Alloc}
    {margs : M0MbExprList} {args : List Nat}
    {mtys : M0MbTyList} {tys : List ExprType}
    {mbdl : M0BoundDepList} {bdl : List (Nat × Finset Nat)}
    {nb : Nat} {uh : M0Table} {uhp : MM0Nat}
    {prevEs : List Nat} {earlier : List ExprType}
    {uhOut : M0Table} {uhpOut : MM0Nat}
    (hA : MbExprListRel store margs args)
    (hT : MbTyListRel mtys tys)
    (hB : BdlRel mbdl bdl)
    (hPrevMap : prevEs.mapM (fun e => (store[e]?).map (·.type)) = some earlier)
    (hU : UHeapTableRel store uh uhp (prevEs.map (·, false)))
    (hOk : mmbCtaGo? margs mtys mbdl (.ofNat nb) uh uhp = some (.ok uhOut uhpOut)) :
    ∃ types,
      args.mapM (fun e => (store[e]?).map (·.type)) = some types ∧
      (types.zip tys).all (fun (s, tgt) => s.fits tgt) = true ∧
      kmCheckThmArgsGo tys types earlier bdl nb = true ∧
      UHeapTableRel store uhOut uhpOut ((prevEs ++ args).map (·, false)) := by
  induction args generalizing margs mtys tys mbdl bdl nb uh uhp prevEs earlier with
  | nil =>
    cases hA
    cases hT with
    | nil =>
      simp only [mmbCtaGo?, Option.some.injEq, M0ThmArgsRes.ok.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl, rfl, by simpa using hU⟩
    | cons _ _ => simp [mmbCtaGo?] at hOk
  | cons e rest ih =>
    cases hA with
    | @cons me _ mrest _ hE hRest =>
      cases hT with
      | nil => simp [mmbCtaGo?] at hOk
      | @cons mt ty mtRest tRest hMt hTRest =>
        rcases hMt with ⟨tdm, rfl, htdm⟩
        cases htb : ty.bound with
        | true =>
          simp only [htb, MBool.ofBool, mmbCtaGo?, mmbCtaBndStepFn] at hOk
          cases hE with
          | app _ _ _ => simp [mmbCtaBndChkFn, mmbCtaBndPutFn, mmbCtaBndNextStep] at hOk
          | @var _ pos pos' sort adm bnd deps hs hbf =>
            cases bnd with
            | false => simp [MBool.ofBool, mmbCtaBndChkFn, mmbCtaBndPutFn, mmbCtaBndNextStep] at hOk
            | true =>
              simp only [MBool.ofBool, mmbCtaBndChkFn, natEqFn_ofNat, mmbUheapDisjFn_refine hU] at hOk
              cases hEq : decide (sort = ty.sort) with
              | false => rw [hEq] at hOk; simp [mmbCtaBndChk2Fn, mmbCtaBndPutFn, mmbCtaBndNextStep] at hOk
              | true =>
                rw [hEq] at hOk
                have hso : sort = ty.sort := of_decide_eq_true hEq
                rw [uheap_all_arg_disj_eq hPrevMap, hbf] at hOk
                cases hDv : earlier.all (fun prev => decide (Disjoint prev.deps deps)) with
                | false => rw [hDv] at hOk; simp [mmbCtaBndChk2Fn, mmbCtaBndPutFn, mmbCtaBndNextStep] at hOk
                | true =>
                  rw [hDv] at hOk
                  simp only [mmbCtaBndChk2Fn, mmbCtaBndPutFn, mmbCtaBndNextStep,
                    dsSingle?_ofNat, natIncFn_ofNat, bind, Option.bind] at hOk
                  have hE' : MbExprRel store (.var (.ofNat e) (.ofNat pos') .t (.ofNat sort) (DepSet.ofNat adm)) e :=
                    .var hs hbf
                  have hU' : UHeapTableRel store
                      (tblSetFn uh uhp (.uheap (.arg (.var (.ofNat e) (.ofNat pos') .t (.ofNat sort) (DepSet.ofNat adm)))))
                      (natIncFn uhp) ((prevEs ++ [e]).map (·, false)) := by
                    simpa [List.map_append] using uheapTableRel_set_next (saved := false) hU hE'
                  have hPrev' : (prevEs ++ [e]).mapM (fun x => (store[x]?).map (·.type)) =
                      some (earlier ++ [⟨sort, true, deps⟩]) := by
                    rw [List.mapM_append, hPrevMap]; simp [hs]
                  obtain ⟨types, hmap, hall, hkm, hUout⟩ := ih hRest hTRest (.cons hbf hB) hPrev' hU' hOk
                  refine ⟨⟨sort, true, deps⟩ :: types, by simp [hs, hmap],
                    by simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]; exact ⟨by simp [ExprType.fits, htb, hso], hall⟩,
                    by simp [kmCheckThmArgsGo, htb, hDv, hkm],
                    by simpa [List.append_assoc] using hUout⟩
        | false =>
          simp only [htb, MBool.ofBool, mmbCtaGo?] at hOk
          obtain ⟨node, sty, adm, hs, hb, hso, hdp, hbf⟩ := mbExprRel_fields hE
          have hChk : mmbCtaRegChkFn me (.ofNat ty.sort) (DepSet.ofNat tdm) mbdl =
              mmbCtaRegChk2Fn (.ofBool (decide (sty.sort = ty.sort)))
                (.ofBool (checkRegDv sty.deps ty.deps bdl)) := by
            cases hE with
            | var hs' hbf' =>
              rw [hs] at hs'; cases hs'
              simp only [mmbCtaRegChkFn, natEqFn_ofNat, mmbAllDisjBdlFn_refine hB, hbf', htdm]
            | app hs' hbf' _ =>
              rw [hs] at hs'; cases hs'
              simp only [mmbCtaRegChkFn, natEqFn_ofNat, mmbAllDisjBdlFn_refine hB, hbf', htdm]
          rw [hChk] at hOk
          cases hEq : decide (sty.sort = ty.sort) with
          | false => rw [hEq] at hOk; simp [MBool.ofBool, mmbCtaRegChk2Fn, mmbCtaRegPutFn, mmbCtaRegNextStep] at hOk
          | true =>
            rw [hEq] at hOk
            have hsoEq : sty.sort = ty.sort := of_decide_eq_true hEq
            cases hDv : checkRegDv sty.deps ty.deps bdl with
            | false => rw [hDv] at hOk; simp [MBool.ofBool, mmbCtaRegChk2Fn, mmbCtaRegPutFn, mmbCtaRegNextStep] at hOk
            | true =>
              rw [hDv] at hOk
              simp only [MBool.ofBool, mmbCtaRegChk2Fn, mmbCtaRegPutFn, mmbCtaRegNextStep] at hOk
              have hU' : UHeapTableRel store (tblSetFn uh uhp (.uheap (.arg me))) (natIncFn uhp)
                  ((prevEs ++ [e]).map (·, false)) := by
                simpa [List.map_append] using uheapTableRel_set_next (saved := false) hU hE
              have hPrev' : (prevEs ++ [e]).mapM (fun x => (store[x]?).map (·.type)) =
                  some (earlier ++ [sty]) := by
                rw [List.mapM_append, hPrevMap]; simp [hs]
              obtain ⟨types, hmap, hall, hkm, hUout⟩ := ih hRest hTRest hB hPrev' hU' hOk
              refine ⟨sty :: types, by simp [hs, hmap],
                by simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]; exact ⟨by simp [ExprType.fits, htb, hsoEq], hall⟩,
                by simp [kmCheckThmArgsGo, htb, hDv, hkm],
                by simpa [List.append_assoc] using hUout⟩

private theorem mmbCtaReg?_refine {store : List Alloc}
    {margs : M0MbExprList} {args : List Nat}
    {mtys : M0MbTyList} {tys : List ExprType}
    {uh : M0Table} {uhp : MM0Nat}
    {prevEs : List Nat} {earlier : List ExprType}
    {uhOut : M0Table} {uhpOut : MM0Nat}
    (hA : MbExprListRel store margs args)
    (hT : MbTyListRel mtys tys)
    (hPrevMap : prevEs.mapM (fun e => (store[e]?).map (·.type)) = some earlier)
    (hU : UHeapTableRel store uh uhp (prevEs.map (·, false)))
    (hOk : mmbCtaReg? margs mtys uh uhp = some (.ok uhOut uhpOut)) :
    ∃ types,
      args.mapM (fun e => (store[e]?).map (·.type)) = some types ∧
      (types.zip tys).all (fun (s, tgt) => s.fits tgt) = true ∧
      kmCheckThmArgsGo tys types earlier [] 0 = true ∧
      UHeapTableRel store uhOut uhpOut ((prevEs ++ args).map (·, false)) := by
  induction args generalizing margs mtys tys uh uhp prevEs earlier with
  | nil =>
    cases hA
    cases hT with
    | nil =>
      simp only [mmbCtaReg?, Option.some.injEq, M0ThmArgsRes.ok.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl, rfl, by simpa using hU⟩
    | cons _ _ => simp [mmbCtaReg?] at hOk
  | cons e rest ih =>
    cases hA with
    | @cons me _ mrest _ hE hRest =>
      cases hT with
      | nil => simp [mmbCtaReg?] at hOk
      | @cons mt ty mtRest tRest hMt hTRest =>
        rcases hMt with ⟨tdm, rfl, htdm⟩
        cases htb : ty.bound with
        | false =>
          simp only [htb, MBool.ofBool, mmbCtaReg?] at hOk
          obtain ⟨node, sty, adm, hs, _, _, _, _⟩ := mbExprRel_fields hE
          have hReg : mmbChkRegSortFn me (.ofNat ty.sort) = .ofBool (decide (sty.sort = ty.sort)) := by
            cases hE with
            | var hs' _ => rw [hs] at hs'; cases hs'; exact natEqFn_ofNat _ _
            | app hs' _ _ => rw [hs] at hs'; cases hs'; exact natEqFn_ofNat _ _
          rw [hReg] at hOk
          cases hEq : decide (sty.sort = ty.sort) with
          | false => rw [hEq] at hOk; simp [MBool.ofBool, mmbCtaRegGStep] at hOk
          | true =>
            rw [hEq] at hOk
            have hsoEq : sty.sort = ty.sort := of_decide_eq_true hEq
            simp only [MBool.ofBool, mmbCtaRegGStep] at hOk
            have hU' : UHeapTableRel store (tblSetFn uh uhp (.uheap (.arg me))) (natIncFn uhp)
                ((prevEs ++ [e]).map (·, false)) := by
              simpa [List.map_append] using uheapTableRel_set_next (saved := false) hU hE
            have hPrev' : (prevEs ++ [e]).mapM (fun x => (store[x]?).map (·.type)) =
                some (earlier ++ [sty]) := by
              rw [List.mapM_append, hPrevMap]; simp [hs]
            obtain ⟨types, hmap, hall, hkm, hUout⟩ := ih hRest hTRest hPrev' hU' hOk
            refine ⟨sty :: types, by simp [hs, hmap],
              by simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]; exact ⟨by simp [ExprType.fits, htb, hsoEq], hall⟩,
              by simp [kmCheckThmArgsGo, htb, checkRegDv, hkm],
              by simpa [List.append_assoc] using hUout⟩
        | true =>
          have hGoOk : mmbCtaGo? (.cons me mrest) (.cons (.mt .t (.ofNat ty.sort) (DepSet.ofNat tdm)) mtRest)
              .nil (.ofNat 0) uh uhp = some (.ok uhOut uhpOut) := by
            simpa [htb, MBool.ofBool, mmbCtaReg?, mmbCtaGo?, mmbCtaBndNext?, MM0Nat.ofNat_zero] using hOk
          exact mmbCtaGo?_refine (.cons hE hRest) (.cons ⟨tdm, by rw [htb]; rfl, htdm⟩ hTRest)
            .nil hPrevMap hU hGoOk

theorem mmbCheckThmArgs?_refine {store : List Alloc}
    {margs : M0MbExprList} {args : List Nat}
    {mtys : M0MbTyList} {tys : List ExprType}
    {uh uhOut : M0Table} {uhpOut : MM0Nat}
    (hA : MbExprListRel store margs args) (hT : MbTyListRel mtys tys)
    (hOk : mmbCheckThmArgs? margs mtys uh = some (.ok uhOut uhpOut)) :
    ∃ types,
      args.mapM (fun e => (store[e]?).map (·.type)) = some types ∧
      (types.zip tys).all (fun (s, tgt) => s.fits tgt) = true ∧
      kmThmArgsDisjoint tys types = true ∧
      UHeapTableRel store uhOut uhpOut (args.map (·, false)) := by
  have hRegOk : mmbCtaReg? margs mtys uh .z = some (.ok uhOut uhpOut) := by
    cases hA with
    | nil =>
      cases hT with
      | nil => simpa [mmbCheckThmArgs?, mmbCtaReg?] using hOk
      | cons _ _ => simp [mmbCheckThmArgs?] at hOk
    | cons _ _ =>
      cases hT with
      | nil => simp [mmbCheckThmArgs?] at hOk
      | cons hMt _ =>
        rcases hMt with ⟨tdm, rfl, _⟩
        cases htb : ExprType.bound _ <;>
          simpa [htb, MBool.ofBool, mmbCheckThmArgs?, mmbCtaReg?, mmbCtaRegG?] using hOk
  simpa [kmThmArgsDisjoint] using
    mmbCtaReg?_refine hA hT (prevEs := []) (earlier := []) rfl (uheapTableRel_empty store uh) hRegOk

/-! ## Section 4: Unification & Strict Proof-Machine Refinement -/

theorem mmbRunUnifyFn_refine {store : List Alloc} {umode : UMode} :
    ∀ (cmds : List KUCmd) (mustk : M0MbExprList) (muh : M0Table) (muhp : MM0Nat)
      (mue : M0UEnv) (u : Unifier) (uhOut : M0Table) (ueOut : M0UEnv),
      UnifierRel store umode mustk muh muhp mue u →
      mmbRunUnifyFn (ofKUCmdList cmds) mustk muh muhp mue = .ok uhOut ueOut →
      ∃ u', kmUnifyRun store umode u cmds = some u' ∧
        ∃ mstkOut mhypsOut dOut,
          ueOut = .uenv (ofUMode umode) mstkOut mhypsOut dOut ∧
          SlotListRel store mstkOut u'.main ∧
          MbExprListRel store mhypsOut u'.hyps := by
  intro cmds
  induction cmds with
  | nil =>
    intro mustk muh muhp mue u uhOut ueOut hU hRun
    rcases u with ⟨ustack, uheap, umain, uhyps⟩
    rcases hU with ⟨mstk, mhyps, d, rfl, hUstk, _, hMain, hHyps⟩
    simp only [ofKUCmdList, mmbRunUnifyFn] at hRun
    cases umode with
    | definition =>
      cases hUstk with
      | nil =>
        simp only [ofUMode, mmbUEndFn, M0UnifyRes.ok.injEq] at hRun
        rcases hRun with ⟨rfl, rfl⟩
        exact ⟨⟨[], uheap, umain, uhyps⟩, by simp [kmUnifyRun], mstk, mhyps, d, rfl, hMain, hHyps⟩
      | cons _ _ => simp [ofUMode, mmbUEndFn] at hRun
    | apply =>
      cases hUstk with
      | nil =>
        simp only [ofUMode, mmbUEndFn, M0UnifyRes.ok.injEq] at hRun
        rcases hRun with ⟨rfl, rfl⟩
        exact ⟨⟨[], uheap, umain, uhyps⟩, by simp [kmUnifyRun], mstk, mhyps, d, rfl, hMain, hHyps⟩
      | cons _ _ => simp [ofUMode, mmbUEndFn] at hRun
    | statement =>
      cases hUstk with
      | nil =>
        cases hHyps with
        | nil =>
          simp only [ofUMode, mmbUEndFn, M0UnifyRes.ok.injEq] at hRun
          rcases hRun with ⟨rfl, rfl⟩
          exact ⟨⟨[], uheap, umain, []⟩, by simp [kmUnifyRun], mstk, .nil, d, rfl, hMain, .nil⟩
        | cons _ _ => simp [ofUMode, mmbUEndFn] at hRun
      | cons _ _ =>
        cases hHyps <;> simp [ofUMode, mmbUEndFn] at hRun
  | cons cmd rest ih =>
    intro mustk muh muhp mue u uhOut ueOut hU hRun
    rcases u with ⟨ustack, uheap, umain, uhyps⟩
    rcases hU with ⟨mstk, mhyps, d, rfl, hUstk, hUh, hMain, hHyps⟩
    cases cmd with
    | bad => simp [ofKUCmdList, ofKUCmd, mmbRunUnifyFn] at hRun
    | err => simp [ofKUCmdList, ofKUCmd, mmbRunUnifyFn] at hRun
    | ref idx =>
      simp only [ofKUCmdList, ofKUCmd] at hRun
      cases hUstk with
      | nil => simp [mmbRunUnifyFn] at hRun
      | @cons me e mRest uRest hE hRest =>
        rcases hUh with ⟨rfl, hUhIn⟩
        simp only [mmbRunUnifyFn, natLtFn_ofNat] at hRun
        cases hlt : decide (idx < uheap.length) with
        | false => rw [hlt] at hRun; simp [MBool.ofBool, mmbURefChkFn, mmbURefNextStep] at hRun
        | true =>
          rw [hlt] at hRun
          have hlt' : idx < uheap.length := of_decide_eq_true hlt
          obtain ⟨me', hMe', hGet⟩ := hUhIn idx hlt'
          have hStep : mmbURefChkFn .t (tblGetFn muh (.ofNat idx)) me =
              mmbURefEqFn (.ofBool (decide (uheap[idx].1 = e))) := by
            rw [hGet]
            cases uheap[idx].2 <;> simp [mmbURefChkFn, mbExprRel_same hMe' hE]
          rw [MBool.ofBool, hStep] at hRun
          cases hEq : decide (uheap[idx].1 = e) with
          | false => rw [hEq] at hRun; simp [MBool.ofBool, mmbURefEqFn, mmbURefNextStep] at hRun
          | true =>
            rw [hEq] at hRun
            have heEq : e = uheap[idx].1 := (of_decide_eq_true hEq).symm
            simp only [MBool.ofBool, mmbURefEqFn, mmbURefNextStep] at hRun
            have huStep : kmUnifyStep store umode ⟨e :: uRest, uheap, umain, uhyps⟩ (.ref idx) =
                some ⟨uRest, uheap, umain, uhyps⟩ := by
              simp [kmUnifyStep, unifyStep, List.getElem?_eq_getElem hlt', heEq]
            obtain ⟨u', hKm, hOut⟩ := ih mRest muh (.ofNat uheap.length)
              (.uenv (ofUMode umode) mstk mhyps d) ⟨uRest, uheap, umain, uhyps⟩ uhOut ueOut
              ⟨mstk, mhyps, d, rfl, hRest, ⟨rfl, hUhIn⟩, hMain, hHyps⟩ hRun
            exact ⟨u', by simp [kmUnifyRun, huStep, hKm], hOut⟩
    | term tid =>
      simp only [ofKUCmdList, ofKUCmd] at hRun
      cases hUstk with
      | nil => simp [mmbRunUnifyFn] at hRun
      | @cons me e mRest uRest hE hRest =>
        cases hE with
        | var _ _ => simp [mmbRunUnifyFn] at hRun
        | @app _ id sort dm deps margs args hs _ hArgs =>
          simp only [mmbRunUnifyFn, natEqFn_ofNat] at hRun
          cases hEq : decide (id = tid) with
          | false => rw [hEq] at hRun; simp [MBool.ofBool, mmbUTermOkStep] at hRun
          | true =>
            rw [hEq] at hRun
            have hid : id = tid := of_decide_eq_true hEq
            simp only [MBool.ofBool, mmbUTermOkStep] at hRun
            have huStep : kmUnifyStep store umode ⟨e :: uRest, uheap, umain, uhyps⟩ (.term tid) =
                some ⟨args ++ uRest, uheap, umain, uhyps⟩ := by
              simp [kmUnifyStep, unifyStep, unifyTerm, hs, hid]
            obtain ⟨u', hKm, hOut⟩ := ih (mbePushArgsFn margs mRest) muh muhp
              (.uenv (ofUMode umode) mstk mhyps d) ⟨args ++ uRest, uheap, umain, uhyps⟩ uhOut ueOut
              ⟨mstk, mhyps, d, rfl, mbExprListRel_mbePushArgsFn hArgs hRest, hUh, hMain, hHyps⟩ hRun
            exact ⟨u', by simp [kmUnifyRun, huStep, hKm], hOut⟩
    | termSave tid =>
      simp only [ofKUCmdList, ofKUCmd] at hRun
      cases hUstk with
      | nil => simp [mmbRunUnifyFn] at hRun
      | @cons me e mRest uRest hE hRest =>
        cases hE with
        | var _ _ => simp [mmbRunUnifyFn, mmbUAppSaveFn, mmbUAppArgsFn, mmbUAppSaveGFn, mmbUTermsaveContStep] at hRun
        | @app _ id sort dm deps margs args hs hbf hArgs =>
          simp only [mmbRunUnifyFn, mmbUAppSaveFn, mmbUAppArgsFn, natEqFn_ofNat] at hRun
          cases hEq : decide (id = tid) with
          | false => rw [hEq] at hRun; simp [MBool.ofBool, mmbUAppArgsGFn, mmbUAppSaveGFn, mmbUTermsaveContStep] at hRun
          | true =>
            rw [hEq] at hRun
            have hid : id = tid := of_decide_eq_true hEq
            simp only [MBool.ofBool, mmbUAppArgsGFn, mmbUAppSaveGFn, mmbUTermsaveContStep] at hRun
            have hE' : MbExprRel store (.app (.ofNat e) (.ofNat id) (.ofNat sort) (DepSet.ofNat dm) margs) e :=
              .app hs hbf hArgs
            have hUh' := uheapTableRel_set_next (saved := true) hUh hE'
            have huStep : kmUnifyStep store umode ⟨e :: uRest, uheap, umain, uhyps⟩ (.termSave tid) =
                some ⟨args ++ uRest, uheap ++ [(e, true)], umain, uhyps⟩ := by
              simp [kmUnifyStep, unifyStep, unifyTerm, hs, hid]
            obtain ⟨u', hKm, hOut⟩ := ih (mbePushArgsFn margs mRest)
              (tblSetFn muh muhp (.uheap (.saved _))) (natIncFn muhp)
              (.uenv (ofUMode umode) mstk mhyps d)
              ⟨args ++ uRest, uheap ++ [(e, true)], umain, uhyps⟩ uhOut ueOut
              ⟨mstk, mhyps, d, rfl, mbExprListRel_mbePushArgsFn hArgs hRest, hUh', hMain, hHyps⟩ hRun
            exact ⟨u', by simp [kmUnifyRun, huStep, hKm], hOut⟩
    | dummy s =>
      simp only [ofKUCmdList, ofKUCmd, mmbRunUnifyFn] at hRun
      cases umode with
      | apply => simp [ofUMode, mmbUDummyStep] at hRun
      | statement => simp [ofUMode, mmbUDummyStep] at hRun
      | definition =>
        cases hUstk with
        | nil => simp [ofUMode, mmbUDummyStep] at hRun
        | @cons me e mRest uRest hE hRest =>
          cases hE with
          | app _ _ _ => simp [ofUMode, mmbUDummyStep, mmbUDummyChkFn, mmbUDummyPutFn, mmbUDummyContStep] at hRun
          | @var _ pos pos' sort dm bnd deps hs hbf =>
            cases bnd with
            | false => simp [ofUMode, MBool.ofBool, mmbUDummyStep, mmbUDummyChkFn, mmbUDummyPutFn, mmbUDummyContStep] at hRun
            | true =>
              simp only [ofUMode, mmbUDummyStep, MBool.ofBool, mmbUDummyChkFn, natEqFn_ofNat,
                mmbUheapDisjFn_refine hUh] at hRun
              cases hEq : decide (sort = s) with
              | false => rw [hEq] at hRun; simp [mmbUDummyChk2Fn, mmbUDummyPutFn, mmbUDummyContStep] at hRun
              | true =>
                rw [hEq] at hRun
                have hso : sort = s := of_decide_eq_true hEq
                cases hDv : uheap.all (fun (entry, saved) => saved ||
                    ((store[entry]?).map (fun a => decide (Disjoint a.type.deps (bitFinset dm)))).getD false) with
                | false => rw [hDv] at hRun; simp [mmbUDummyChk2Fn, mmbUDummyPutFn, mmbUDummyContStep] at hRun
                | true =>
                  rw [hDv] at hRun
                  simp only [mmbUDummyChk2Fn, mmbUDummyPutFn, mmbUDummyContStep] at hRun
                  rw [hbf] at hDv
                  have hE' : MbExprRel store (.var (.ofNat e) (.ofNat pos') .t (.ofNat sort) (DepSet.ofNat dm)) e :=
                    .var hs hbf
                  have hUh' := uheapTableRel_set_next (saved := false) hUh hE'
                  have huStep : kmUnifyStep store .definition ⟨e :: uRest, uheap, umain, uhyps⟩ (.dummy s) =
                      some ⟨uRest, uheap ++ [(e, false)], umain, uhyps⟩ := by
                    simp [kmUnifyStep, unifyStep, hs, hso, hDv]
                  obtain ⟨u', hKm, hOut⟩ := ih mRest
                    (tblSetFn muh muhp (.uheap (.arg _))) (natIncFn muhp)
                    (.uenv .defK mstk mhyps d)
                    ⟨uRest, uheap ++ [(e, false)], umain, uhyps⟩ uhOut ueOut
                    ⟨mstk, mhyps, d, rfl, hRest, hUh', hMain, hHyps⟩ hRun
                  exact ⟨u', by simp [kmUnifyRun, huStep, hKm], hOut⟩
    | hyp =>
      simp only [ofKUCmdList, ofKUCmd, mmbRunUnifyFn] at hRun
      cases umode with
      | definition => simp [ofUMode, mmbUHypStep] at hRun
      | apply =>
        cases hMain with
        | nil => simp [ofUMode, mmbUHypStep] at hRun
        | @cons _ _ mRest uMainRest hSl hSRest =>
          cases hSl with
          | expr _ => simp [ofUMode, mmbUHypStep] at hRun
          | conv _ _ => simp [ofUMode, mmbUHypStep] at hRun
          | coconv _ _ => simp [ofUMode, mmbUHypStep] at hRun
          | @proof me e d0 hE =>
            simp only [ofUMode, mmbUHypStep] at hRun
            have huStep : kmUnifyStep store .apply ⟨ustack, uheap, .proof e :: uMainRest, uhyps⟩ .hyp =
                some ⟨e :: ustack, uheap, uMainRest, uhyps⟩ := by
              simp [kmUnifyStep, unifyStep]
            obtain ⟨u', hKm, hOut⟩ := ih (.cons me mustk) muh muhp
              (.uenv .thmK mRest mhyps (depsUnionFn d d0))
              ⟨e :: ustack, uheap, uMainRest, uhyps⟩ uhOut ueOut
              ⟨mRest, mhyps, depsUnionFn d d0, rfl, .cons hE hUstk, hUh, hSRest, hHyps⟩ hRun
            exact ⟨u', by simp [kmUnifyRun, huStep, hKm], hOut⟩
      | statement =>
        cases hUstk with
        | cons _ _ => simp [ofUMode, mmbUHypStep] at hRun
        | nil =>
          cases hHyps with
          | nil => simp [ofUMode, mmbUHypStep] at hRun
          | @cons mh h mHRest hRest hH hHR =>
            simp only [ofUMode, mmbUHypStep] at hRun
            have huStep : kmUnifyStep store .statement ⟨[], uheap, umain, h :: hRest⟩ .hyp =
                some ⟨[h], uheap, umain, hRest⟩ := by
              simp [kmUnifyStep, unifyStep]
            obtain ⟨u', hKm, hOut⟩ := ih (.cons mh .nil) muh muhp
              (.uenv .thmEnd mstk mHRest d)
              ⟨[h], uheap, umain, hRest⟩ uhOut ueOut
              ⟨mstk, mHRest, d, rfl, .cons hH .nil, hUh, hMain, hHR⟩ hRun
            exact ⟨u', by simp [kmUnifyRun, huStep, hKm], hOut⟩

/-- Unconditional strict-mode `pc.sorry` rejection (`do-sorry-strict`). -/
theorem mmbDoSorryFn_strict_err (stk : M0SlotList) (hp : M0Table) (na : MM0Nat)
    (uh : M0Table) (t : M0Thy) (m : M0Mode) (nb : MM0Nat) (hyps : M0MbExprList)
    (hl : M0MbHoles) :
    mmbDoSorryFn stk hp na uh (.mbctx (.mbenv t m .strict) nb hyps hl) = .err .sorryK := rfl

private theorem mmbZipCoconv?_refine {store : List Alloc}
    {mxs mys : M0MbExprList} {xs ys : List Nat}
    {macc : M0SlotList} {acc : List Elem} {mres : M0SlotList}
    (hx : MbExprListRel store mxs xs) (hy : MbExprListRel store mys ys)
    (hacc : SlotListRel store macc acc)
    (hZip : mmbZipCoconv? mxs mys macc = some mres) :
    SlotListRel store mres (((xs.zip ys).map (fun (l, r) => Elem.goal l r)).reverse ++ acc) := by
  induction xs generalizing mxs mys ys macc acc with
  | nil =>
    cases hx
    cases hy with
    | nil =>
      simp only [mmbZipCoconv?, Option.some.injEq] at hZip
      subst hZip; simpa using hacc
    | cons _ _ => simp [mmbZipCoconv?] at hZip
  | cons x xRest ih =>
    cases hx with
    | @cons mx _ mxRest _ hx1 hxRest =>
      cases hy with
      | nil => simp [mmbZipCoconv?] at hZip
      | @cons my y myRest yRest hy1 hyRest =>
        simp only [mmbZipCoconv?] at hZip
        have hres := ih hxRest hyRest (.cons (.coconv hx1 hy1) hacc) hZip
        simpa [List.zip_cons_cons, List.map_cons, List.reverse_cons, List.append_assoc] using hres

private theorem mmbCongStep?_refine {store : List Alloc} {mstk : M0SlotList} {stk : List Elem}
    {mstk2 : M0SlotList}
    (hStk : SlotListRel store mstk stk)
    (hCong : mmbCongStep? mstk = some (.ok mstk2)) :
    ∃ stk2, SlotListRel store mstk2 stk2 ∧
      ∀ (tables : Tables) (mode : Mode) (st : State),
        st.store = store → st.stack = stk →
        kmStep tables mode .strict st .cong = some { st with stack := stk2 } := by
  cases hStk with
  | nil => simp [mmbCongStep?] at hCong
  | cons hSl hSRest =>
    cases hSl with
    | expr _ => simp [mmbCongStep?] at hCong
    | proof _ _ => simp [mmbCongStep?] at hCong
    | conv _ _ => simp [mmbCongStep?] at hCong
    | coconv hE1 hE2 =>
      cases hE1 with
      | var _ _ => simp [mmbCongStep?] at hCong
      | @app e1 id1 _ _ _ ma1 a1 hs1 _ hA1 =>
        cases hE2 with
        | var _ _ => simp [mmbCongStep?] at hCong
        | @app e2 id2 _ _ _ ma2 a2 hs2 _ hA2 =>
          simp only [mmbCongStep?, natEqFn_ofNat] at hCong
          cases hEq : decide (id1 = id2) with
          | false => rw [hEq] at hCong; simp [MBool.ofBool, mmbCongG?] at hCong
          | true =>
            rw [hEq] at hCong
            have hid : id1 = id2 := of_decide_eq_true hEq
            simp only [MBool.ofBool, mmbCongG?, bind, Option.bind] at hCong
            cases hZip : mmbZipCoconv? ma1 ma2 .nil with
            | none => rw [hZip] at hCong; simp at hCong
            | some rev =>
              rw [hZip] at hCong
              simp only [Option.some.injEq, M0RefRes.ok.injEq] at hCong
              subst hCong
              have hRev := mmbZipCoconv?_refine hA1 hA2 .nil hZip
              have hOut := slotListRel_slsRevOntoFn hRev hSRest
              simp only [List.append_nil, List.reverse_reverse] at hOut
              refine ⟨(a1.zip a2).map (fun (l, r) => Elem.goal l r) ++ _, hOut, ?_⟩
              intro tables mode st hst hsk
              simp [kmStep, step, hst, hsk, hs1, hs2, hid]

private theorem kmUnifyStep_def_keeps_main {store : List Alloc} {u u' : Unifier} {cmd : KUCmd}
    (h : kmUnifyStep store .definition u cmd = some u') : u'.main = u.main := by
  rcases u with ⟨us, uh, um, uhy⟩
  cases cmd with
  | ref i =>
    simp only [kmUnifyStep, unifyStep, bind, Option.bind] at h
    cases hu : uh[i]? with
    | none => simp [hu] at h
    | some p =>
      simp only [hu] at h
      cases us with
      | nil => simp at h
      | cons e rest =>
        simp only at h
        split at h
        · cases h; rfl
        · cases h
  | term t =>
    simp only [kmUnifyStep, unifyStep, unifyTerm, bind, Option.bind] at h
    cases us with
    | nil => simp at h
    | cons e rest =>
      simp only at h
      cases ha : store[e]? with
      | none => simp [ha] at h
      | some a =>
        simp only [ha] at h
        cases hn : a.node with
        | var _ => simp [hn] at h
        | app head args =>
          simp only [hn] at h
          split at h
          · cases h; rfl
          · cases h
  | termSave t =>
    simp only [kmUnifyStep, unifyStep, unifyTerm, bind, Option.bind] at h
    cases us with
    | nil => simp at h
    | cons e rest =>
      simp only at h
      cases ha : store[e]? with
      | none => simp [ha] at h
      | some a =>
        simp only [ha] at h
        cases hn : a.node with
        | var _ => simp [hn] at h
        | app head args =>
          simp only [hn] at h
          split at h
          · cases h; rfl
          · cases h
  | dummy s =>
    simp only [kmUnifyStep, unifyStep, bind, Option.bind] at h
    cases us with
    | nil => simp at h
    | cons e rest =>
      simp only at h
      cases ha : store[e]? with
      | none => simp [ha] at h
      | some a =>
        simp only [ha] at h
        cases hn : a.node with
        | app _ _ => simp [hn] at h
        | var _ =>
          simp only [hn, ne_eq, not_true_eq_false, ↓reduceIte] at h
          split at h
          · cases h; rfl
          · cases h
  | hyp => simp [kmUnifyStep, unifyStep] at h
  | bad => simp [kmUnifyStep] at h
  | err => simp [kmUnifyStep] at h

private theorem kmUnifyRun_def_keeps_main {store : List Alloc} {u u' : Unifier} {cmds : List KUCmd}
    (h : kmUnifyRun store .definition u cmds = some u') : u'.main = u.main := by
  induction cmds generalizing u with
  | nil =>
    simp only [kmUnifyRun] at h
    split at h
    · cases h; rfl
    · cases h
  | cons c rest ih =>
    simp only [kmUnifyRun, bind, Option.bind] at h
    cases hs : kmUnifyStep store .definition u c with
    | none => rw [hs] at h; simp at h
    | some u1 =>
      rw [hs] at h
      exact (ih h).trans (kmUnifyStep_def_keeps_main hs)

/-- **Master Strict Proof-Machine Refinement (`mmb.step-proofs.go` → `RuleModuleSoundness.kmRun`)**:
Every strict-mode proof execution accepted by `MM0Kernel.module` refines step-for-step onto
`kmRun tables mode .strict`, refusing `pc.sorry`, `pc.bad`, and `pc.err`. -/
theorem mmbStepProofsGo?_strict_refine {tables : Tables} {mode : Mode} :
    ∀ (cmds : List KPCmd) (t : M0Thy) (mhyps : M0MbExprList) (hl : M0MbHoles)
      (mstk : M0SlotList) (mhp muh : M0Table) (st : State) (msOut : M0MbState),
      ThyMmbRel t tables →
      SlotListRel st.store mstk st.stack →
      HeapTableRel st.store mhp st.heap →
      MbExprListRel st.store mhyps st.hyps →
      StoreArityOk tables.terms st.store →
      mmbStepProofsGo? (ofKPCmdList cmds) mstk mhp
        (.penv (.ofNat st.store.length) muh
          (.mbctx (.mbenv t (ofMode mode) .strict) (.ofNat st.nextBound) mhyps hl)) =
        some (.ok msOut) →
      ∃ st', kmRun tables mode .strict st cmds = some st' ∧
        MbStateRel mode tables msOut st' := by
  intro cmds
  induction cmds with
  | nil =>
    intro t mhyps hl mstk mhp muh st msOut hThy hStk hHp hHyps hArity hRun
    simp only [ofKPCmdList, mmbStepProofsGo?, Option.some.injEq, M0StateRes.ok.injEq] at hRun
    subst hRun
    exact ⟨st, rfl, t, mhyps, hl, mstk, mhp, muh, rfl, hThy, hStk, hHp, hHyps, hArity⟩
  | cons cmd rest ih =>
    intro t mhyps hl mstk mhp muh st msOut hThy hStk hHp hHyps hArity hRun
    rcases st with ⟨store, stack, heap, hyps, nextBound, varCount⟩
    let st : State := ⟨store, stack, heap, hyps, nextBound, varCount⟩
    cases cmd with
    | sorryCmd =>
      simp [ofKPCmdList, ofKPCmd, mmbStepProofsGo?, mmbDoSorryFn_strict_err, mmbGoColdStep] at hRun
    | bad =>
      simp [ofKPCmdList, ofKPCmd, mmbStepProofsGo?] at hRun
    | err =>
      simp [ofKPCmdList, ofKPCmd, mmbStepProofsGo?] at hRun
    | ref idx =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?] at hRun
      by_cases hlt : idx < heap.length
      · obtain ⟨sl, hg, hsr⟩ := hHp.2.1 idx hlt
        rw [hg] at hRun
        generalize hElem : heap[idx] = elem at hsr
        have hGetEl : st.heap[idx]? = some elem := by
          simp [st, List.getElem?_eq_getElem hlt, hElem]
        cases hsr with
        | @expr me e hE =>
          simp only [mmbGoRefStep] at hRun
          have hStep : kmStep tables mode .strict st (.ref idx) = some (st.push (.expr e)) := by
            simp [kmStep, step, hGetEl]
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl (.cons (.expr me) mstk) mhp muh
            (st.push (.expr e)) msOut hThy (.cons (.expr hE) hStk) hHp hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
        | @proof me e d hE =>
          simp only [mmbGoRefStep] at hRun
          have hStep : kmStep tables mode .strict st (.ref idx) = some (st.push (.proof e)) := by
            simp [kmStep, step, hGetEl]
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl (.cons (.proof me d) mstk) mhp muh
            (st.push (.proof e)) msOut hThy (.cons (.proof d hE) hStk) hHp hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
        | @conv l1 r1 e1 e2 h1 h2 =>
          cases hStk with
          | nil => simp [mmbGoRefStep] at hRun
          | @cons _ _ _ stkRest hTop hSRest =>
            cases hTop with
            | expr _ => simp [mmbGoRefStep] at hRun
            | proof _ _ => simp [mmbGoRefStep] at hRun
            | conv _ _ => simp [mmbGoRefStep] at hRun
            | @coconv ml mr el er hL hR =>
              simp only [mmbGoRefStep, mbExprRel_same h1 hL, mbExprRel_same h2 hR] at hRun
              cases hEq1 : decide (e1 = el) with
              | false => rw [hEq1] at hRun; simp [MBool.ofBool, boolAndFn, mmbGoConvrefStep] at hRun
              | true =>
                rw [hEq1] at hRun
                cases hEq2 : decide (e2 = er) with
                | false => rw [hEq2] at hRun; simp [MBool.ofBool, boolAndFn, mmbGoConvrefStep] at hRun
                | true =>
                  rw [hEq2] at hRun
                  simp only [MBool.ofBool, boolAndFn, mmbGoConvrefStep] at hRun
                  have he1 : el = e1 := (of_decide_eq_true hEq1).symm
                  have he2 : er = e2 := (of_decide_eq_true hEq2).symm
                  have hStep : kmStep tables mode .strict st (.ref idx) =
                      some { st with stack := stkRest } := by
                    simp [kmStep, step, hGetEl, he1, he2, st]
                  obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl _ mhp muh
                    { st with stack := stkRest } msOut hThy hSRest hHp hHyps hArity hRun
                  exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
        | coconv _ _ => simp [mmbGoRefStep] at hRun
      · rw [hHp.2.2 idx (Nat.le_of_not_lt hlt)] at hRun
        simp [mmbGoRefStep] at hRun
    | term tid =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?, bind, Option.bind] at hRun
      cases hBld : mmbTermBuild? _ (.ofNat tid) mstk (.ofNat store.length) _ with
      | none => rw [hBld] at hRun; simp at hRun
      | some br =>
        rw [hBld] at hRun
        cases br with
        | err _ => simp [mmbTermStepNsFn, mmbGoSoStep] at hRun
        | ok me mstk2 na2 =>
          simp only [mmbTermStepNsFn, mmbGoSoStep] at hRun
          obtain ⟨st1, hStep, _, rfl, _, hS1, hHp1, hHy1, hNb1, hAr1, ⟨extra, hStore⟩⟩ :=
            mmbTermBuild?_refine (st := st) hThy hStk hArity hBld
          have hHp' : HeapTableRel st1.store mhp st1.heap := by
            rw [hHp1, hStore]; exact heapTableRel_mono hHp
          have hHy' : MbExprListRel st1.store mhyps st1.hyps := by
            rw [hHy1, hStore]; exact mbExprListRel_mono hHyps
          dsimp only [st] at hNb1
          rw [← hNb1] at hRun
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl (.cons (.expr me) mstk2) mhp muh st1 msOut
            hThy hS1 hHp' hHy' hAr1 hRun
          exact ⟨st', by dsimp only [st] at hStep; simp [kmRun, hStep, hKm], hRel⟩
    | termSave tid =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?, bind, Option.bind] at hRun
      cases hBld : mmbTermBuild? _ (.ofNat tid) mstk (.ofNat store.length) _ with
      | none => rw [hBld] at hRun; simp at hRun
      | some br =>
        rw [hBld] at hRun
        cases br with
        | err _ => simp [mmbTermStepSvFn, mmbGoSoStep] at hRun
        | ok me mstk2 na2 =>
          simp only [mmbTermStepSvFn, mmbGoSoStep] at hRun
          obtain ⟨st1, _, hStep, rfl, hMe, hS1, hHp1, hHy1, hNb1, hAr1, ⟨extra, hStore⟩⟩ :=
            mmbTermBuild?_refine (st := st) hThy hStk hArity hBld
          let st1s : State := { st1 with heap := st1.heap ++ [.expr store.length] }
          have hHp' : HeapTableRel st1s.store (tblPutFn mhp (.slot (.expr me))) st1s.heap := by
            change HeapTableRel st1.store (tblPutFn mhp (.slot (.expr me)))
              (st1.heap ++ [.expr store.length])
            rw [hHp1]
            exact heapTableRel_put (by rw [hStore]; exact heapTableRel_mono hHp) (.expr hMe)
          have hHy' : MbExprListRel st1s.store mhyps st1s.hyps := by
            change MbExprListRel st1.store mhyps st1.hyps
            rw [hHy1, hStore]; exact mbExprListRel_mono hHyps
          dsimp only [st] at hNb1
          rw [← hNb1] at hRun
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl (.cons (.expr me) mstk2)
            (tblPutFn mhp (.slot (.expr me))) muh st1s msOut hThy hS1 hHp' hHy' hAr1 hRun
          exact ⟨st', by dsimp only [st] at hStep; dsimp only [st1s] at hKm; simp [kmRun, hStep, hKm], hRel⟩
    | thm tid =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?, bind, Option.bind] at hRun
      cases hTr : mmbThmRun? (.ofNat tid) mstk muh _ with
      | none => rw [hTr] at hRun; simp at hRun
      | some tr =>
        rw [hTr] at hRun
        cases tr with
        | err _ => simp [mmbThmStepNsFn, mmbGoSoStep] at hRun
        | ok goal uh2 ue2 =>
          cases ue2 with
          | uenv um2 stk2 hyps2 d2 =>
            simp only [mmbThmStepNsFn, mmbGoSoStep] at hRun
            cases mode with
            | definition => simp [ofMode, mmbThmRun?] at hTr
            | assertion =>
              rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
              simp only [ofMode, mmbThmRun?] at hTr
              by_cases hlt : tid < tables.thms.length
              · obtain ⟨argTys, auth, d0, isLocal, hArgT, hGetK⟩ := hKT.2.1 tid hlt
                set ke := tables.thms[tid]
                rw [hGetK] at hTr
                simp only [mmbThmRun1?, mmbKeNargsFn] at hTr
                cases hStk with
                | nil => simp [mmbThmRun1b?] at hTr
                | @cons _ _ _ stkRest hSl0 hSRest0 =>
                  cases hSl0 with
                  | proof _ _ => simp [mmbThmRun1b?] at hTr
                  | conv _ _ => simp [mmbThmRun1b?] at hTr
                  | coconv _ _ => simp [mmbThmRun1b?] at hTr
                  | @expr mgoal egoal hGoal =>
                    simp only [mmbThmRun1b?, bind, Option.bind] at hTr
                    cases hP : mmbPopExprs? (.ofNat ke.args.length) _ with
                    | none => rw [hP] at hTr; simp at hTr
                    | some pr =>
                      rw [hP] at hTr
                      cases pr with
                      | err _ => simp [mmbThmRun2?] at hTr
                      | ok margs mstk2 =>
                        simp only [mmbThmRun2?, bind, Option.bind] at hTr
                        cases hCta : mmbCheckThmArgs? margs argTys muh with
                        | none => rw [hCta] at hTr; simp at hTr
                        | some tar =>
                          rw [hCta] at hTr
                          cases tar with
                          | err _ => simp [mmbThmRun3Fn] at hTr
                          | ok uhMid uhpMid =>
                            simp only [mmbThmRun3Fn] at hTr
                            cases hU : mmbRunUnifyFn (ofUnifyCmdList ke.unify) (.cons mgoal .nil)
                                uhMid uhpMid (.uenv .thmK mstk2 mhyps d0) with
                            | err _ => rw [hU] at hTr; simp [mmbThmRun4Fn] at hTr
                            | ok uh3 ue3 =>
                              rw [hU] at hTr
                              simp only [mmbThmRun4Fn, Option.some.injEq, M0ThmRunRes.ok.injEq] at hTr
                              rcases hTr with ⟨rfl, rfl, rfl⟩
                              obtain ⟨args, stk2', hArgsR, hStk2R, hPopFn⟩ :=
                                mmbPopExprs?_refine hSRest0 hP
                              obtain ⟨types, hTypes, hFits, hDisj, hUhMid⟩ :=
                                mmbCheckThmArgs?_refine hArgsR hArgT hCta
                              obtain ⟨u', hUkm, mstkOut, mhypsOut, dOut, hUeEq, hStkOut, _⟩ :=
                                mmbRunUnifyFn_refine (umode := .apply) (ke.unify.map KUCmd.ofUnifyCmd)
                                  (.cons mgoal .nil) uhMid uhpMid (.uenv .thmK mstk2 mhyps d0)
                                  ⟨[egoal], args.map (·, false), stk2', hyps⟩ uh3 (.uenv um2 stk2 hyps2 d2)
                                  ⟨mstk2, mhyps, d0, rfl, .cons hGoal .nil, hUhMid, hStk2R, hHyps⟩ hU
                              cases hUeEq
                              have hKe : tables.thms[tid]? = some ke := List.getElem?_eq_getElem hlt
                              have hPop1 : st.popExpr = some (egoal, { st with stack := stkRest }) := by
                                simp [st, State.popExpr, State.pop]
                              have hPop2 := hPopFn { st with stack := stkRest } rfl
                              have hMap : args.mapM (⟨store, stk2', heap, hyps, nextBound, varCount⟩ : State).typeOf =
                                  some types := hTypes
                              have hStep : kmStep tables .assertion .strict st (.thm tid) =
                                  some { st with stack := .proof egoal :: u'.main } := by
                                simp [kmStep, hKe, hPop1, hPop2, hMap, hFits, hDisj, hUkm, st]
                              obtain ⟨st', hKm, hRel⟩ := ih (.thy stT ttT ktT htT) mhyps hl
                                (.cons (.proof mgoal d2) stk2) mhp uh3
                                { st with stack := .proof egoal :: u'.main } msOut
                                ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
                                (.cons (.proof d2 hGoal) hStkOut) hHp hHyps hArity hRun
                              exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
              · rw [hKT.2.2 tid (Nat.le_of_not_lt hlt)] at hTr
                simp [mmbThmRun1?] at hTr
    | thmSave tid =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?, bind, Option.bind] at hRun
      cases hTr : mmbThmRun? (.ofNat tid) mstk muh _ with
      | none => rw [hTr] at hRun; simp at hRun
      | some tr =>
        rw [hTr] at hRun
        cases tr with
        | err _ => simp [mmbThmStepSvFn, mmbGoSoStep] at hRun
        | ok goal uh2 ue2 =>
          cases ue2 with
          | uenv um2 stk2 hyps2 d2 =>
            simp only [mmbThmStepSvFn, mmbGoSoStep] at hRun
            cases mode with
            | definition => simp [ofMode, mmbThmRun?] at hTr
            | assertion =>
              rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
              simp only [ofMode, mmbThmRun?] at hTr
              by_cases hlt : tid < tables.thms.length
              · obtain ⟨argTys, auth, d0, isLocal, hArgT, hGetK⟩ := hKT.2.1 tid hlt
                set ke := tables.thms[tid]
                rw [hGetK] at hTr
                simp only [mmbThmRun1?, mmbKeNargsFn] at hTr
                cases hStk with
                | nil => simp [mmbThmRun1b?] at hTr
                | @cons _ _ _ stkRest hSl0 hSRest0 =>
                  cases hSl0 with
                  | proof _ _ => simp [mmbThmRun1b?] at hTr
                  | conv _ _ => simp [mmbThmRun1b?] at hTr
                  | coconv _ _ => simp [mmbThmRun1b?] at hTr
                  | @expr mgoal egoal hGoal =>
                    simp only [mmbThmRun1b?, bind, Option.bind] at hTr
                    cases hP : mmbPopExprs? (.ofNat ke.args.length) _ with
                    | none => rw [hP] at hTr; simp at hTr
                    | some pr =>
                      rw [hP] at hTr
                      cases pr with
                      | err _ => simp [mmbThmRun2?] at hTr
                      | ok margs mstk2 =>
                        simp only [mmbThmRun2?, bind, Option.bind] at hTr
                        cases hCta : mmbCheckThmArgs? margs argTys muh with
                        | none => rw [hCta] at hTr; simp at hTr
                        | some tar =>
                          rw [hCta] at hTr
                          cases tar with
                          | err _ => simp [mmbThmRun3Fn] at hTr
                          | ok uhMid uhpMid =>
                            simp only [mmbThmRun3Fn] at hTr
                            cases hU : mmbRunUnifyFn (ofUnifyCmdList ke.unify) (.cons mgoal .nil)
                                uhMid uhpMid (.uenv .thmK mstk2 mhyps d0) with
                            | err _ => rw [hU] at hTr; simp [mmbThmRun4Fn] at hTr
                            | ok uh3 ue3 =>
                              rw [hU] at hTr
                              simp only [mmbThmRun4Fn, Option.some.injEq, M0ThmRunRes.ok.injEq] at hTr
                              rcases hTr with ⟨rfl, rfl, rfl⟩
                              obtain ⟨args, stk2', hArgsR, hStk2R, hPopFn⟩ :=
                                mmbPopExprs?_refine hSRest0 hP
                              obtain ⟨types, hTypes, hFits, hDisj, hUhMid⟩ :=
                                mmbCheckThmArgs?_refine hArgsR hArgT hCta
                              obtain ⟨u', hUkm, mstkOut, mhypsOut, dOut, hUeEq, hStkOut, _⟩ :=
                                mmbRunUnifyFn_refine (umode := .apply) (ke.unify.map KUCmd.ofUnifyCmd)
                                  (.cons mgoal .nil) uhMid uhpMid (.uenv .thmK mstk2 mhyps d0)
                                  ⟨[egoal], args.map (·, false), stk2', hyps⟩ uh3 (.uenv um2 stk2 hyps2 d2)
                                  ⟨mstk2, mhyps, d0, rfl, .cons hGoal .nil, hUhMid, hStk2R, hHyps⟩ hU
                              cases hUeEq
                              have hKe : tables.thms[tid]? = some ke := List.getElem?_eq_getElem hlt
                              have hPop1 : st.popExpr = some (egoal, { st with stack := stkRest }) := by
                                simp [st, State.popExpr, State.pop]
                              have hPop2 := hPopFn { st with stack := stkRest } rfl
                              have hMap : args.mapM (⟨store, stk2', heap, hyps, nextBound, varCount⟩ : State).typeOf =
                                  some types := hTypes
                              have hStep : kmStep tables .assertion .strict st (.thmSave tid) =
                                  some { st with stack := .proof egoal :: u'.main,
                                                 heap := heap ++ [.proof egoal] } := by
                                simp [kmStep, hKe, hPop1, hPop2, hMap, hFits, hDisj, hUkm, st]
                              obtain ⟨st', hKm, hRel⟩ := ih (.thy stT ttT ktT htT) mhyps hl
                                (.cons (.proof mgoal d2) stk2)
                                (tblPutFn mhp (.slot (.proof mgoal d2))) uh3
                                { st with stack := .proof egoal :: u'.main,
                                          heap := heap ++ [.proof egoal] } msOut
                                ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
                                (.cons (.proof d2 hGoal) hStkOut)
                                (heapTableRel_put hHp (.proof d2 hGoal)) hHyps hArity hRun
                              exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
              · rw [hKT.2.2 tid (Nat.le_of_not_lt hlt)] at hTr
                simp [mmbThmRun1?] at hTr
    | refl =>
      simp only [ofKPCmdList, ofKPCmd] at hRun
      cases hStk with
      | nil => simp [mmbStepProofsGo?] at hRun
      | @cons _ _ msRest stkRest hSl hSRest =>
        cases hSl with
        | expr _ => simp [mmbStepProofsGo?] at hRun
        | proof _ _ => simp [mmbStepProofsGo?] at hRun
        | conv _ _ => simp [mmbStepProofsGo?] at hRun
        | @coconv m1 m2 e1 e2 h1 h2 =>
          simp only [mmbStepProofsGo?, mbExprRel_same h1 h2] at hRun
          cases hEq : decide (e1 = e2) with
          | false => rw [hEq] at hRun; simp [MBool.ofBool, mmbGoReflStep] at hRun
          | true =>
            rw [hEq] at hRun
            simp only [MBool.ofBool, mmbGoReflStep] at hRun
            have heq : e1 = e2 := of_decide_eq_true hEq
            have hStep : kmStep tables mode .strict st .refl = some { st with stack := stkRest } := by
              simp [kmStep, step, heq, st]
            obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl msRest mhp muh
              { st with stack := stkRest } msOut hThy hSRest hHp hHyps hArity hRun
            exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
    | cong =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?, bind, Option.bind] at hRun
      cases hC : mmbCongStep? mstk with
      | none => rw [hC] at hRun; simp at hRun
      | some rr =>
        rw [hC] at hRun
        cases rr with
        | err _ => simp [mmbGoStkStep] at hRun
        | ok mstk2 =>
          simp only [mmbGoStkStep] at hRun
          obtain ⟨stk2, hS2, hCongFn⟩ := mmbCongStep?_refine hStk hC
          have hStep := hCongFn tables mode st rfl rfl
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl mstk2 mhp muh
            { st with stack := stk2 } msOut hThy hS2 hHp hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
    | conv =>
      simp only [ofKPCmdList, ofKPCmd] at hRun
      cases hStk with
      | nil => simp [mmbStepProofsGo?] at hRun
      | cons hSl1 hSRest1 =>
        cases hSl1 with
        | expr _ => simp [mmbStepProofsGo?] at hRun
        | conv _ _ => simp [mmbStepProofsGo?] at hRun
        | coconv _ _ => simp [mmbStepProofsGo?] at hRun
        | @proof m2 e2 d h2 =>
          cases hSRest1 with
          | nil => simp [mmbStepProofsGo?] at hRun
          | @cons _ _ msRest stkRest hSl2 hSRest2 =>
            cases hSl2 with
            | proof _ _ => simp [mmbStepProofsGo?] at hRun
            | conv _ _ => simp [mmbStepProofsGo?] at hRun
            | coconv _ _ => simp [mmbStepProofsGo?] at hRun
            | @expr m1 e1 h1 =>
              simp only [mmbStepProofsGo?] at hRun
              have hStep : kmStep tables mode .strict st .conv =
                  some { st with stack := .goal e1 e2 :: .proof e1 :: stkRest } := by
                simp [kmStep, step, st]
              obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl
                (.cons (.coconv m1 m2) (.cons (.proof m1 d) msRest)) mhp muh
                { st with stack := .goal e1 e2 :: .proof e1 :: stkRest } msOut hThy
                (.cons (.coconv h1 h2) (.cons (.proof d h1) hSRest2)) hHp hHyps hArity hRun
              exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
    | symm =>
      simp only [ofKPCmdList, ofKPCmd] at hRun
      cases hStk with
      | nil => simp [mmbStepProofsGo?] at hRun
      | @cons _ _ msRest stkRest hSl hSRest =>
        cases hSl with
        | expr _ => simp [mmbStepProofsGo?] at hRun
        | proof _ _ => simp [mmbStepProofsGo?] at hRun
        | conv _ _ => simp [mmbStepProofsGo?] at hRun
        | @coconv m1 m2 e1 e2 h1 h2 =>
          simp only [mmbStepProofsGo?] at hRun
          have hStep : kmStep tables mode .strict st .symm =
              some { st with stack := .goal e2 e1 :: stkRest } := by
            simp [kmStep, step, st]
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl (.cons (.coconv m2 m1) msRest) mhp muh
            { st with stack := .goal e2 e1 :: stkRest } msOut hThy
            (.cons (.coconv h2 h1) hSRest) hHp hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
    | convCut =>
      simp only [ofKPCmdList, ofKPCmd] at hRun
      cases hStk with
      | nil => simp [mmbStepProofsGo?] at hRun
      | @cons _ _ msRest stkRest hSl hSRest =>
        cases hSl with
        | expr _ => simp [mmbStepProofsGo?] at hRun
        | proof _ _ => simp [mmbStepProofsGo?] at hRun
        | conv _ _ => simp [mmbStepProofsGo?] at hRun
        | @coconv m1 m2 e1 e2 h1 h2 =>
          simp only [mmbStepProofsGo?] at hRun
          have hStep : kmStep tables mode .strict st .convCut =
              some { st with stack := .goal e1 e2 :: .conv e1 e2 :: stkRest } := by
            simp [kmStep, step, st]
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl
            (.cons (.coconv m1 m2) (.cons (.conv m1 m2) msRest)) mhp muh
            { st with stack := .goal e1 e2 :: .conv e1 e2 :: stkRest } msOut hThy
            (.cons (.coconv h1 h2) (.cons (.conv h1 h2) hSRest)) hHp hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
    | convSave =>
      simp only [ofKPCmdList, ofKPCmd] at hRun
      cases hStk with
      | nil => simp [mmbStepProofsGo?] at hRun
      | @cons _ _ msRest stkRest hSl hSRest =>
        cases hSl with
        | expr _ => simp [mmbStepProofsGo?] at hRun
        | proof _ _ => simp [mmbStepProofsGo?] at hRun
        | coconv _ _ => simp [mmbStepProofsGo?] at hRun
        | @conv m1 m2 e1 e2 h1 h2 =>
          simp only [mmbStepProofsGo?] at hRun
          have hStep : kmStep tables mode .strict st .convSave =
              some { st with stack := stkRest, heap := heap ++ [.conv e1 e2] } := by
            simp [kmStep, step, st]
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl msRest (tblPutFn mhp (.slot (.conv m1 m2))) muh
            { st with stack := stkRest, heap := heap ++ [.conv e1 e2] } msOut hThy
            hSRest (heapTableRel_put hHp (.conv h1 h2)) hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
    | save =>
      simp only [ofKPCmdList, ofKPCmd] at hRun
      cases hStk with
      | nil => simp [mmbStepProofsGo?] at hRun
      | cons hSl hSRest =>
        cases hSl with
        | coconv _ _ => simp [mmbStepProofsGo?] at hRun
        | @expr me e hE =>
          simp only [mmbStepProofsGo?] at hRun
          have hStep : kmStep tables mode .strict st .save =
              some { st with heap := heap ++ [.expr e] } := by
            simp [kmStep, step, st]
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl (.cons (.expr me) _)
            (tblPutFn mhp (.slot (.expr me))) muh
            { st with heap := heap ++ [.expr e] } msOut hThy
            (.cons (.expr hE) hSRest) (heapTableRel_put hHp (.expr hE)) hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
        | @proof me e d hE =>
          simp only [mmbStepProofsGo?] at hRun
          have hStep : kmStep tables mode .strict st .save =
              some { st with heap := heap ++ [.proof e] } := by
            simp [kmStep, step, st]
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl (.cons (.proof me d) _)
            (tblPutFn mhp (.slot (.proof me d))) muh
            { st with heap := heap ++ [.proof e] } msOut hThy
            (.cons (.proof d hE) hSRest) (heapTableRel_put hHp (.proof d hE)) hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
        | @conv m1 m2 e1 e2 h1 h2 =>
          simp only [mmbStepProofsGo?] at hRun
          have hStep : kmStep tables mode .strict st .save =
              some { st with heap := heap ++ [.conv e1 e2] } := by
            simp [kmStep, step, st]
          obtain ⟨st', hKm, hRel⟩ := ih t mhyps hl (.cons (.conv m1 m2) _)
            (tblPutFn mhp (.slot (.conv m1 m2))) muh
            { st with heap := heap ++ [.conv e1 e2] } msOut hThy
            (.cons (.conv h1 h2) hSRest) (heapTableRel_put hHp (.conv h1 h2)) hHyps hArity hRun
          exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
    | dummy s =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?] at hRun
      rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
      simp only [mmbDoDummy?, hST.2 s] at hRun
      cases hSInfo : tables.sorts[s]? with
      | none => rw [hSInfo] at hRun; simp [mmbDoDummyG?, mmbGoColdStep] at hRun
      | some info =>
        rw [hSInfo] at hRun
        cases hStr : info.strict with
        | true => simp [ofSortInfo, hStr, MBool.ofBool, mmbDoDummyG?, mmbGoColdStep] at hRun
        | false =>
          cases hFr : info.free with
          | true => simp [ofSortInfo, hStr, hFr, MBool.ofBool, mmbDoDummyG?, mmbGoColdStep] at hRun
          | false =>
            simp only [ofSortInfo, hStr, hFr, MBool.ofBool] at hRun
            cases hCap : natLtFn (.ofNat st.nextBound) (.b1 (.b1 (.b1 (.b0 (.b1 (.b1 .z)))))) with
            | f => rw [hCap] at hRun; simp [mmbDoDummyG?, mmbGoColdStep] at hRun
            | t =>
              rw [hCap] at hRun
              simp only [mmbDoDummyG?, dsSingle?_ofNat, natIncFn_ofNat, bind, Option.bind,
                mmbPushSaveDummyFn, mmbGoColdStep, hHp.1] at hRun
              let st1 : State :=
                let (s', e) := st.alloc ⟨.var varCount, ⟨s, true, {nextBound}⟩⟩
                { s' with
                  stack := .expr e :: s'.stack
                  heap := s'.heap ++ [.expr e]
                  nextBound := s'.nextBound + 1
                  varCount := s'.varCount + 1 }
              have hStep : kmStep tables mode .strict st (.dummy s) = some st1 := by
                simp [kmStep, step, hSInfo, hStr, hFr, st1, st]
              have hStore : st1.store = store ++ [⟨.var varCount, ⟨s, true, {nextBound}⟩⟩] := rfl
              have hMe : MbExprRel st1.store
                  (.var (.ofNat store.length) (.ofNat heap.length) .t (.ofNat s)
                    (DepSet.ofNat (2 ^ nextBound)))
                  store.length :=
                .var (store := st1.store) (pos := varCount) (bnd := true)
                  (by rw [hStore]; simp) (bitFinset_two_pow nextBound)
              have hHp' : HeapTableRel st1.store
                  (tblPutFn mhp (.slot (.expr (.var (.ofNat store.length) (.ofNat heap.length)
                    .t (.ofNat s) (DepSet.ofNat (2 ^ nextBound))))))
                  st1.heap :=
                heapTableRel_put (by rw [hStore]; exact heapTableRel_mono hHp) (.expr hMe)
              have hStLen : store.length + 1 = st1.store.length := by simp [hStore]
              have hAr1 : StoreArityOk tables.terms st1.store := by
                rw [hStore]; exact storeArityOk_append_var hArity
              rw [hStLen] at hRun
              obtain ⟨st', hKm, hRel⟩ := ih (.thy stT ttT ktT htT) mhyps hl
                (.cons (.expr _) mstk) _ muh st1 msOut
                ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
                (.cons (.expr hMe) (slotListRel_mono hStk))
                hHp' (by rw [hStore]; exact mbExprListRel_mono hHyps) hAr1 hRun
              exact ⟨st', by dsimp only [st] at hStep; simp [kmRun, hStep, hKm], hRel⟩
    | hyp =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?] at hRun
      cases mode with
      | definition => simp [ofMode, mmbDoHypFn, mmbGoColdStep] at hRun
      | assertion =>
        cases hStk with
        | nil => simp [ofMode, mmbDoHypFn, mmbGoColdStep] at hRun
        | @cons _ _ msRest stkRest hSl hSRest =>
          cases hSl with
          | proof _ _ => simp [ofMode, mmbDoHypFn, mmbGoColdStep] at hRun
          | conv _ _ => simp [ofMode, mmbDoHypFn, mmbGoColdStep] at hRun
          | coconv _ _ => simp [ofMode, mmbDoHypFn, mmbGoColdStep] at hRun
          | @expr me e hE =>
            rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
            obtain ⟨ty, _, hty, _, hso, _, _⟩ := mbExprRel_typeOf hE
            simp only [ofMode, mmbDoHypFn, hso, hST.2 ty.sort] at hRun
            cases hSInfo : tables.sorts[ty.sort]? with
            | none => rw [hSInfo] at hRun; simp [mmbSortProvableFn, mmbDoHypGFn, mmbGoColdStep] at hRun
            | some info =>
              rw [hSInfo] at hRun
              cases hProv : info.provable with
              | false => simp [ofSortInfo, hProv, MBool.ofBool, mmbSortProvableFn, mmbDoHypGFn, mmbGoColdStep] at hRun
              | true =>
                simp only [ofSortInfo, hProv, MBool.ofBool, mmbSortProvableFn, mmbDoHypGFn,
                  mmbGoColdStep] at hRun
                let st1 : State := { st with stack := stkRest, hyps := e :: st.hyps, heap := st.heap ++ [.proof e] }
                have hStep : kmStep tables .assertion .strict st .hyp = some st1 := by
                  simp [kmStep, step, State.popExpr, State.pop, State.typeOf, hty, hSInfo, hProv, st1, st]
                obtain ⟨st', hKm, hRel⟩ := ih (.thy stT ttT ktT htT) (.cons me mhyps) hl msRest
                  (tblPutFn mhp (.slot (.proof me (.mk .nil .nil)))) muh st1 msOut
                  ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
                  hSRest (heapTableRel_put hHp (.proof (.mk .nil .nil) hE)) (.cons hE hHyps) hArity hRun
                exact ⟨st', by dsimp only [st] at hStep; simp [kmRun, hStep, hKm], hRel⟩
    | unfold =>
      simp only [ofKPCmdList, ofKPCmd, mmbStepProofsGo?] at hRun
      cases hStk with
      | nil => simp [mmbDoUnfoldFn, mmbGoColdStep] at hRun
      | cons hSl1 hSRest1 =>
        cases hSl1 with
        | proof _ _ => simp [mmbDoUnfoldFn, mmbGoColdStep] at hRun
        | conv _ _ => simp [mmbDoUnfoldFn, mmbGoColdStep] at hRun
        | coconv _ _ => simp [mmbDoUnfoldFn, mmbGoColdStep] at hRun
        | @expr me e hE =>
          cases hSRest1 with
          | nil => simp [mmbDoUnfoldFn, mmbGoColdStep] at hRun
          | @cons _ _ msRest stkRest hSl2 hSRest2 =>
            cases hSl2 with
            | expr _ => simp [mmbDoUnfoldFn, mmbGoColdStep] at hRun
            | proof _ _ => simp [mmbDoUnfoldFn, mmbGoColdStep] at hRun
            | conv _ _ => simp [mmbDoUnfoldFn, mmbGoColdStep] at hRun
            | @coconv m1 m2 e1 e2 h1 h2 =>
              cases h1 with
              | var _ _ => simp [mmbDoUnfoldFn, mmbDoUnfoldAppFn, mmbGoColdStep] at hRun
              | @app _ tid _ _ _ margs args hs1 _ hArgs =>
                rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
                simp only [mmbDoUnfoldFn, mmbDoUnfoldAppFn, mmbCtxTtFn] at hRun
                by_cases hlt : tid < tables.terms.length
                · have hTe : tables.terms[tid]? = some tables.terms[tid] :=
                    List.getElem?_eq_getElem hlt
                  obtain ⟨_, argTys, retTy, isLocal, _, _, hGet⟩ := hTT.2.1 tid hlt
                  cases hVal : tables.terms[tid].value with
                  | none =>
                    rw [hVal] at hGet
                    rw [hGet] at hRun
                    simp [mmbDoUnfoldTeFn, mmbGoColdStep] at hRun
                  | some ucs =>
                    rw [hVal] at hGet
                    rw [hGet] at hRun
                    simp only [mmbDoUnfoldTeFn] at hRun
                    have hArgsLen : args.length = tables.terms[tid].args.length :=
                      hArity e1 tid args _ _ hs1 hTe
                    cases hU : mmbRunUnifyFn (ofUnifyCmdList ucs) (.cons me .nil)
                        (mmbCopyArgsUheapFn margs muh .z) (.ofNat tables.terms[tid].args.length)
                        (.uenv .defK msRest mhyps (.mk .nil .nil)) with
                    | err _ => rw [hU] at hRun; simp [mmbDoUnfoldUFn, mmbGoColdStep] at hRun
                    | ok uh3 ue3 =>
                      rw [hU] at hRun
                      simp only [mmbDoUnfoldUFn, mmbGoColdStep] at hRun
                      have hUh0 : UHeapTableRel st.store (mmbCopyArgsUheapFn margs muh .z)
                          (.ofNat tables.terms[tid].args.length) (args.map (·, false)) := by
                        rw [← hArgsLen]; exact mmbCopyArgsUheapFn_rel muh hArgs
                      obtain ⟨u', hUkm, _, _, _, _, _, _⟩ :=
                        mmbRunUnifyFn_refine (umode := .definition) (ucs.map KUCmd.ofUnifyCmd)
                          (.cons me .nil) (mmbCopyArgsUheapFn margs muh .z)
                          (.ofNat tables.terms[tid].args.length)
                          (.uenv .defK msRest mhyps (.mk .nil .nil))
                          ⟨[e], args.map (·, false), stkRest, st.hyps⟩ uh3 ue3
                          ⟨msRest, mhyps, .mk .nil .nil, rfl, .cons hE .nil, hUh0, hSRest2, hHyps⟩ hU
                      have hMainEq : u'.main = stkRest := kmUnifyRun_def_keeps_main hUkm
                      have hUkm' : unifyRun st.store .definition
                          ⟨[e], args.map (·, false), stkRest, st.hyps⟩ ucs = some u' := by
                        simpa [kmUnifyRun_refines] using hUkm
                      have hStep : kmStep tables mode .strict st .unfold =
                          some { st with stack := .goal e e2 :: stkRest } := by
                        simp [kmStep, step, hs1, hTe, hVal, hUkm', hMainEq, st]
                      obtain ⟨st', hKm, hRel⟩ := ih (.thy stT ttT ktT htT) mhyps hl
                        (.cons (.coconv me m2) msRest) mhp uh3
                        { st with stack := .goal e e2 :: stkRest } msOut
                        ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
                        (.cons (.coconv hE h2) hSRest2) hHp hHyps hArity hRun
                      exact ⟨st', by dsimp only [st] at hStep hKm; simp [kmRun, hStep, hKm], hRel⟩
                · rw [hTT.2.2 tid (Nat.le_of_not_lt hlt)] at hRun
                  simp [mmbDoUnfoldTeFn, mmbGoColdStep] at hRun

theorem mmbStepProofs?_strict_refine {tables : Tables} {mode : Mode}
    {ms msOut : M0MbState} {st : State} {cmds : List KPCmd}
    (hRel : MbStateRel mode tables ms st)
    (hRun : mmbStepProofs? (.ok ms) (ofKPCmdList cmds) = some (.ok msOut)) :
    ∃ st', kmRun tables mode .strict st cmds = some st' ∧
      MbStateRel mode tables msOut st' := by
  rcases hRel with ⟨t, mhyps, hl, mstk, mhp, muh, rfl, hThy, hStk, hHp, hHyps, hArity⟩
  exact mmbStepProofsGo?_strict_refine cmds t mhyps hl mstk mhp muh st msOut
    hThy hStk hHp hHyps hArity hRun

private theorem kmStep_preserves_heapArgsPrefix {tables : Tables} {mode : Mode}
    {st st' : State} {cmd : KPCmd} {n : Nat}
    (hPref : HeapArgsPrefix n st.heap)
    (hStep : kmStep tables mode .strict st cmd = some st') :
    HeapArgsPrefix n st'.heap := by
  have hSameOrAppend : st'.heap = st.heap ∨ ∃ el, st'.heap = st.heap ++ [el] := by
    obtain ⟨p, _, hp⟩ := kmStep_strict_refines tables mode st st' cmd hStep
    cases p with
    | term t =>
      simp only [step, stepTerm, bind, Option.bind, pure] at hp
      cases h1 : tables.terms[t]? with
      | none => simp [h1] at hp
      | some entry =>
        simp only [h1] at hp
        cases h2 : st.popExprs entry.args.length with
        | none => simp [h2] at hp
        | some pr =>
          rcases pr with ⟨args, s1⟩
          simp only [h2] at hp
          have hst1 := State.popExprs_keeps_state st s1 entry.args.length args h2
          cases h3 : args.mapM s1.typeOf with
          | none => simp [h3] at hp
          | some tys =>
            simp only [h3] at hp
            split at hp
            · cases hp; left
              simp only [State.alloc, State.push, Bool.false_eq_true, ↓reduceIte]
              simpa using congrArg State.heap hst1
            · cases hp
    | termSave t =>
      simp only [step, stepTerm, bind, Option.bind, pure] at hp
      cases h1 : tables.terms[t]? with
      | none => simp [h1] at hp
      | some entry =>
        simp only [h1] at hp
        cases h2 : st.popExprs entry.args.length with
        | none => simp [h2] at hp
        | some pr =>
          rcases pr with ⟨args, s1⟩
          simp only [h2] at hp
          have hst1 := State.popExprs_keeps_state st s1 entry.args.length args h2
          cases h3 : args.mapM s1.typeOf with
          | none => simp [h3] at hp
          | some tys =>
            simp only [h3] at hp
            split at hp
            · cases hp; right
              have hh1 : s1.heap = st.heap := by simpa using congrArg State.heap hst1
              exact ⟨_, by simp only [State.alloc, State.push, ↓reduceIte]; rw [hh1]⟩
            · cases hp
    | ref i =>
      simp only [step] at hp
      cases h1 : st.heap[i]? with
      | none => simp [h1] at hp
      | some el =>
        simp only [h1] at hp
        cases el with
        | conv l r =>
          cases hs : st.stack with
          | nil => simp [hs] at hp
          | cons top rest =>
            simp only [hs] at hp
            cases top with
            | expr _ | proof _ | conv _ _ => simp at hp
            | goal l' r' =>
              simp only at hp; split at hp
              · cases hp; left; rfl
              · cases hp
        | expr _ | proof _ | goal _ _ => cases hp; left; rfl
    | dummy s =>
      simp only [step] at hp
      cases h1 : tables.sorts[s]? with
      | none => simp [h1] at hp
      | some info =>
        simp only [h1] at hp; split at hp
        · cases hp; right; exact ⟨_, rfl⟩
        · cases hp
    | thm T =>
      simp only [step, stepThm, bind, Option.bind, pure] at hp
      split at hp
      · cases h1 : tables.thms[T]? with
        | none => simp [h1] at hp
        | some entry =>
          simp only [h1] at hp
          cases h2 : st.popExpr with
          | none => simp [h2] at hp
          | some p1 =>
            rcases p1 with ⟨e, s1⟩
            simp only [h2] at hp
            have hs1 := State.popExpr_keeps_state st s1 e h2
            cases h3 : s1.popExprs entry.args.length with
            | none => simp [h3] at hp
            | some p2 =>
              rcases p2 with ⟨args, s2⟩
              simp only [h3] at hp
              have hs2 := State.popExprs_keeps_state s1 s2 entry.args.length args h3
              cases h4 : args.mapM s2.typeOf with
              | none => simp [h4] at hp
              | some tys =>
                simp only [h4] at hp
                split at hp
                · cases h5 : unifyRun s2.store .apply
                      ⟨[e], args.map (·, false), s2.stack, s2.hyps⟩ entry.unify with
                  | none => simp [h5] at hp
                  | some u =>
                    simp only [h5] at hp; cases hp; left
                    have hh1 : s1.heap = st.heap := by simpa using congrArg State.heap hs1
                    have hh2 : s2.heap = s1.heap := by simpa using congrArg State.heap hs2
                    exact hh2.trans hh1
                · cases hp
      · cases hp
    | thmSave T =>
      simp only [step, stepThm, bind, Option.bind, pure] at hp
      split at hp
      · cases h1 : tables.thms[T]? with
        | none => simp [h1] at hp
        | some entry =>
          simp only [h1] at hp
          cases h2 : st.popExpr with
          | none => simp [h2] at hp
          | some p1 =>
            rcases p1 with ⟨e, s1⟩
            simp only [h2] at hp
            have hs1 := State.popExpr_keeps_state st s1 e h2
            cases h3 : s1.popExprs entry.args.length with
            | none => simp [h3] at hp
            | some p2 =>
              rcases p2 with ⟨args, s2⟩
              simp only [h3] at hp
              have hs2 := State.popExprs_keeps_state s1 s2 entry.args.length args h3
              cases h4 : args.mapM s2.typeOf with
              | none => simp [h4] at hp
              | some tys =>
                simp only [h4] at hp
                split at hp
                · cases h5 : unifyRun s2.store .apply
                      ⟨[e], args.map (·, false), s2.stack, s2.hyps⟩ entry.unify with
                  | none => simp [h5] at hp
                  | some u =>
                    simp only [h5] at hp; cases hp; right
                    have hh1 : s1.heap = st.heap := by simpa using congrArg State.heap hs1
                    have hh2 : s2.heap = s1.heap := by simpa using congrArg State.heap hs2
                    exact ⟨Elem.proof e, by simp [hh2, hh1]⟩
                · cases hp
      · cases hp
    | hyp =>
      simp only [step, bind, Option.bind] at hp
      split at hp
      · cases h1 : st.popExpr with
        | none => simp [h1] at hp
        | some p1 =>
          rcases p1 with ⟨e, s1⟩
          simp only [h1] at hp
          have hs1 := State.popExpr_keeps_state st s1 e h1
          cases h2 : s1.typeOf e with
          | none => simp [h2] at hp
          | some ty =>
            simp only [h2] at hp
            cases h3 : tables.sorts[ty.sort]? with
            | none => simp [h3] at hp
            | some info =>
              simp only [h3] at hp
              split at hp
              · cases hp; right; exact ⟨_, by rw [congrArg State.heap hs1]⟩
              · cases hp
      · cases hp
    | conv =>
      simp only [step] at hp
      cases hs : st.stack with
      | nil => simp [hs] at hp
      | cons a r1 =>
        simp only [hs] at hp
        cases a with
        | expr _ | conv _ _ | goal _ _ => simp at hp
        | proof _ =>
          cases r1 with
          | nil => simp at hp
          | cons b r2 =>
            cases b with
            | proof _ | conv _ _ | goal _ _ => simp at hp
            | expr _ => cases hp; left; rfl
    | refl =>
      simp only [step] at hp
      cases hs : st.stack with
      | nil => simp [hs] at hp
      | cons a r1 =>
        simp only [hs] at hp
        cases a with
        | expr _ | proof _ | conv _ _ => simp at hp
        | goal _ _ =>
          simp only at hp; split at hp
          · cases hp; left; rfl
          · cases hp
    | symm =>
      simp only [step] at hp
      cases hs : st.stack with
      | nil => simp [hs] at hp
      | cons a r1 =>
        simp only [hs] at hp
        cases a with
        | expr _ | proof _ | conv _ _ => simp at hp
        | goal _ _ => cases hp; left; rfl
    | cong =>
      simp only [step, bind, Option.bind] at hp
      cases hs : st.stack with
      | nil => simp [hs] at hp
      | cons a r1 =>
        simp only [hs] at hp
        cases a with
        | expr _ | proof _ | conv _ _ => simp at hp
        | goal l r =>
          cases h1 : st.store[l]? with
          | none => simp [h1] at hp
          | some a1 =>
            simp only [h1] at hp
            cases h2 : st.store[r]? with
            | none => simp [h2] at hp
            | some a2 =>
              simp only [h2] at hp
              cases hn1 : a1.node with
              | var _ => simp [hn1] at hp
              | app t1 as1 =>
                simp only [hn1] at hp
                cases hn2 : a2.node with
                | var _ => simp [hn2] at hp
                | app t2 as2 =>
                  simp only [hn2] at hp; split at hp
                  · cases hp; left; rfl
                  · cases hp
    | unfold =>
      simp only [step, bind, Option.bind] at hp
      cases hs : st.stack with
      | nil => simp [hs] at hp
      | cons a r1 =>
        simp only [hs] at hp
        cases a with
        | proof _ | conv _ _ | goal _ _ => simp at hp
        | expr e =>
          cases r1 with
          | nil => simp at hp
          | cons b r2 =>
            cases b with
            | expr _ | proof _ | conv _ _ => simp at hp
            | goal l r =>
              cases h1 : st.store[l]? with
              | none => simp [h1] at hp
              | some al =>
                simp only [h1] at hp
                cases hn : al.node with
                | var _ => simp [hn] at hp
                | app t args =>
                  simp only [hn] at hp
                  cases h2 : tables.terms[t]? with
                  | none => simp [h2] at hp
                  | some te =>
                    simp only [h2] at hp
                    cases h3 : te.value with
                    | none => simp [h3] at hp
                    | some ucs =>
                      simp only [h3] at hp
                      cases h4 : unifyRun st.store .definition
                          ⟨[e], args.map (·, false), r2, st.hyps⟩ ucs with
                      | none => simp [h4] at hp
                      | some u => simp only [h4] at hp; cases hp; left; rfl
    | convCut =>
      simp only [step] at hp
      cases hs : st.stack with
      | nil => simp [hs] at hp
      | cons a r1 =>
        simp only [hs] at hp
        cases a with
        | expr _ | proof _ | conv _ _ => simp at hp
        | goal _ _ => cases hp; left; rfl
    | convSave =>
      simp only [step] at hp
      cases hs : st.stack with
      | nil => simp [hs] at hp
      | cons a r1 =>
        simp only [hs] at hp
        cases a with
        | expr _ | proof _ | goal _ _ => simp at hp
        | conv _ _ => cases hp; right; exact ⟨_, rfl⟩
    | save =>
      simp only [step] at hp
      cases hs : st.stack with
      | nil => simp [hs] at hp
      | cons a r1 =>
        simp only [hs] at hp
        cases a with
        | goal _ _ => simp at hp
        | expr _ | proof _ | conv _ _ => cases hp; right; exact ⟨_, rfl⟩
  rcases hSameOrAppend with hEq | ⟨el, hApp⟩
  · rw [hEq]; exact hPref
  · rw [hApp]; exact heapArgsPrefix_append el hPref

theorem kmRun_preserves_heapArgsPrefix {tables : Tables} {mode : Mode}
    {st st' : State} {cmds : List KPCmd} {n : Nat}
    (hPref : HeapArgsPrefix n st.heap)
    (hRun : kmRun tables mode .strict st cmds = some st') :
    HeapArgsPrefix n st'.heap := by
  induction cmds generalizing st with
  | nil => simp only [kmRun, Option.some.injEq] at hRun; subst hRun; exact hPref
  | cons c rest ih =>
    simp only [kmRun, bind, Option.bind] at hRun
    cases hs : kmStep tables mode .strict st c with
    | none => rw [hs] at hRun; simp at hRun
    | some mid =>
      rw [hs] at hRun
      exact ih (kmStep_preserves_heapArgsPrefix hPref hs) hRun

/-! ## Section 5: Statement Loading, Finalization & Whole-File Strict Soundness -/

private theorem mmbLoadArgs?_refine_go {tables : Tables} {mode : Mode}
    {stT : M0Table} {t : M0Thy} {nh : MM0Nat}
    (hThy : ThyMmbRel t tables)
    (hST : SortTableRel stT tables.sorts) :
    ∀ (mts : M0MbTyList) (tys : List ExprType) (mhp : M0Table) (st : State) (msOut : M0MbState),
      MbTyListRel mts tys →
      st.stack = [] → st.hyps = [] →
      st.store.length = st.varCount →
      st.heap.length = st.varCount →
      HeapArgsPrefix st.varCount st.heap →
      HeapTableRel st.store mhp st.heap →
      StoreArityOk tables.terms st.store →
      mmbLoadArgs? stT mts (.ofNat st.varCount) (.ofNat st.store.length) (.ofNat st.nextBound)
        mhp (.mbenv t (ofMode mode) .strict) nh = some (.ok msOut) →
      ∃ st',
        (tys.zipIdx st.varCount).foldlM (fun state (type, position) => do
          let info ← tables.sorts[type.sort]?
          if type.bound then
            if info.strict = false ∧ type.deps = {state.nextBound} then
              let (state, e) := state.alloc ⟨.var position, type⟩
              some { state with
                heap := state.heap ++ [.expr e], nextBound := state.nextBound + 1
                varCount := state.varCount + 1 }
            else none
          else if type.deps ⊆ Finset.range state.nextBound then
              let (state, e) := state.alloc ⟨.var position, type⟩
              some { state with heap := state.heap ++ [.expr e], varCount := state.varCount + 1 }
            else none) st = some st' ∧
        MbStateRel mode tables msOut st' ∧
        st'.stack = [] ∧ st'.hyps = [] ∧
        st'.store.length = st.varCount + tys.length ∧
        st'.heap.length = st.varCount + tys.length ∧
        st'.varCount = st.varCount + tys.length ∧
        HeapArgsPrefix (st.varCount + tys.length) st'.heap := by
  intro mts tys
  induction tys generalizing mts with
  | nil =>
    intro mhp st msOut hT hStk hHy hSL hHL hPref hHp hAr hLoad
    cases hT
    simp only [mmbLoadArgs?, Option.some.injEq, M0StateRes.ok.injEq] at hLoad
    subst hLoad
    exact ⟨st, rfl, ⟨t, .nil, .mbh nh .nil, .nil, mhp, tblEmptyFn, rfl, hThy,
      by rw [hStk]; exact .nil, hHp, by rw [hHy]; exact .nil, hAr⟩,
      hStk, hHy, by simp [hSL], by simp [hHL], by simp, by simpa using hPref⟩
  | cons ty tRest ih =>
    intro mhp st msOut hT hStk hHy hSL hHL hPref hHp hAr hLoad
    cases hT with
    | @cons mt _ mtRest _ hMt hTRest =>
      rcases hMt with ⟨dm, rfl, hbf⟩
      cases htb : ty.bound with
      | true =>
        simp only [htb, MBool.ofBool, mmbLoadArgs?, hST.2 ty.sort, dsSingle?_ofNat,
          dsEqFn_ofNat, bind, Option.bind] at hLoad
        cases hSInfo : tables.sorts[ty.sort]? with
        | none => rw [hSInfo] at hLoad; simp [mmbLoadArgBoundStep] at hLoad
        | some info =>
          rw [hSInfo] at hLoad
          cases hStr : info.strict with
          | true => simp [ofSortInfo, hStr, MBool.ofBool, mmbLoadArgBoundStep] at hLoad
          | false =>
            simp only [ofSortInfo, hStr, MBool.ofBool] at hLoad
            cases hCap : natLtFn (.ofNat st.nextBound) (.b1 (.b1 (.b1 (.b0 (.b1 (.b1 .z)))))) with
            | f => rw [hCap] at hLoad; simp [mmbLoadArgBoundStep] at hLoad
            | t =>
              rw [hCap] at hLoad
              cases hDep : decide (dm = 2 ^ st.nextBound) with
              | false => rw [hDep] at hLoad; simp [mmbLoadArgBoundStep] at hLoad
              | true =>
                rw [hDep] at hLoad
                simp only [mmbLoadArgBoundStep, natIncFn_ofNat] at hLoad
                have hdm : dm = 2 ^ st.nextBound := of_decide_eq_true hDep
                have hDepsEq : ty.deps = {st.nextBound} := by
                  rw [← hbf, hdm, bitFinset_two_pow]
                let st1 : State :=
                  let (s', e) := st.alloc ⟨.var st.varCount, ty⟩
                  { s' with
                    heap := s'.heap ++ [.expr e], nextBound := s'.nextBound + 1
                    varCount := s'.varCount + 1 }
                have hStore : st1.store = st.store ++ [⟨.var st.varCount, ty⟩] := rfl
                have hMe : MbExprRel st1.store
                    (.var (.ofNat st.store.length) (.ofNat st.varCount) .t (.ofNat ty.sort) (DepSet.ofNat dm))
                    st.store.length := by
                  rcases ty with ⟨tySort, tyBound, tyDeps⟩
                  simp only at htb hbf ⊢
                  subst htb
                  exact .var (store := st1.store) (pos := st.varCount) (bnd := true)
                    (by rw [hStore]; simp) hbf
                have hHp1 : HeapTableRel st1.store
                    (tblPutFn mhp (.slot (.expr (.var (.ofNat st.store.length) (.ofNat st.varCount)
                      .t (.ofNat ty.sort) (DepSet.ofNat dm)))))
                    st1.heap :=
                  heapTableRel_put (by rw [hStore]; exact heapTableRel_mono hHp) (.expr hMe)
                have hPref1 : HeapArgsPrefix st1.varCount st1.heap := by
                  rcases hPref with ⟨hle, hget⟩
                  have hvc1 : st1.varCount = st.varCount + 1 := rfl
                  have hhp1 : st1.heap = st.heap ++ [Elem.expr st.store.length] := rfl
                  refine ⟨by rw [hvc1, hhp1]; simp; omega, fun j hj => ?_⟩
                  have hj1 : j < st1.heap.length := by rw [hhp1]; rw [hvc1] at hj; simp; omega
                  have hj2 : j < (st.heap ++ [Elem.expr st.store.length]).length := by
                    simpa [hhp1] using hj1
                  have hEq : st1.heap[j]'hj1 = (st.heap ++ [Elem.expr st.store.length])[j]'hj2 := by
                    simp [hhp1]
                  rw [hEq]
                  by_cases hlt : j < st.varCount
                  · rw [List.getElem_append_left (by omega)]
                    exact hget j hlt
                  · have heq : j = st.varCount := by rw [hvc1] at hj; omega
                    subst heq
                    rw [List.getElem_append_right (by omega)]
                    simp [hHL, hSL]
                have hStLen1 : st.store.length + 1 = st1.store.length := by simp [hStore]
                rw [hStLen1] at hLoad
                obtain ⟨st', hFold, hRel, hStk', hHy', hSL', hHL', hVC', hPref'⟩ :=
                  ih mtRest _ st1 msOut hTRest hStk hHy (by simp [st1, State.alloc, hSL])
                    (by simp [st1, State.alloc, hHL]) hPref1 hHp1
                    (by rw [hStore]; exact storeArityOk_append_var hAr) hLoad
                refine ⟨st', ?_, hRel, hStk', hHy',
                  by change st'.store.length = st.varCount + 1 + tRest.length at hSL'; simp only [List.length_cons]; omega,
                  by change st'.heap.length = st.varCount + 1 + tRest.length at hHL'; simp only [List.length_cons]; omega,
                  by change st'.varCount = st.varCount + 1 + tRest.length at hVC'; simp only [List.length_cons]; omega,
                  by change HeapArgsPrefix (st.varCount + 1 + tRest.length) st'.heap at hPref'
                     simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hPref'⟩
                simp only [List.zipIdx_cons, List.foldlM_cons, bind, Option.bind, hSInfo, htb, hStr,
                  hDepsEq, and_self, ↓reduceIte]
                exact hFold
      | false =>
        simp only [htb, MBool.ofBool, mmbLoadArgs?, hST.2 ty.sort, dsBelow?_ofNat,
          bind, Option.bind] at hLoad
        cases hSInfo : tables.sorts[ty.sort]? with
        | none => rw [hSInfo] at hLoad; simp [mmbSortExistsFn, mmbLoadArgRegStep] at hLoad
        | some info =>
          rw [hSInfo] at hLoad
          simp only [mmbSortExistsFn] at hLoad
          cases hDep : decide (dm < 2 ^ st.nextBound) with
          | false => rw [hDep] at hLoad; simp [mmbLoadArgRegStep] at hLoad
          | true =>
            rw [hDep] at hLoad
            simp only [mmbLoadArgRegStep, natIncFn_ofNat] at hLoad
            have hSub : ty.deps ⊆ Finset.range st.nextBound := by
              rw [← hbf, bitFinset_subset_range_iff]
              exact of_decide_eq_true hDep
            let st1 : State :=
              let (s', e) := st.alloc ⟨.var st.varCount, ty⟩
              { s' with heap := s'.heap ++ [.expr e], varCount := s'.varCount + 1 }
            have hStore : st1.store = st.store ++ [⟨.var st.varCount, ty⟩] := rfl
            have hMe : MbExprRel st1.store
                (.var (.ofNat st.store.length) (.ofNat st.varCount) .f (.ofNat ty.sort) (DepSet.ofNat dm))
                st.store.length := by
              rcases ty with ⟨tySort, tyBound, tyDeps⟩
              simp only at htb hbf ⊢
              subst htb
              exact .var (store := st1.store) (pos := st.varCount) (bnd := false)
                (by rw [hStore]; simp) hbf
            have hHp1 : HeapTableRel st1.store
                (tblPutFn mhp (.slot (.expr (.var (.ofNat st.store.length) (.ofNat st.varCount)
                  .f (.ofNat ty.sort) (DepSet.ofNat dm)))))
                st1.heap :=
              heapTableRel_put (by rw [hStore]; exact heapTableRel_mono hHp) (.expr hMe)
            have hPref1 : HeapArgsPrefix st1.varCount st1.heap := by
              rcases hPref with ⟨hle, hget⟩
              have hvc1 : st1.varCount = st.varCount + 1 := rfl
              have hhp1 : st1.heap = st.heap ++ [Elem.expr st.store.length] := rfl
              refine ⟨by rw [hvc1, hhp1]; simp; omega, fun j hj => ?_⟩
              have hj1 : j < st1.heap.length := by rw [hhp1]; rw [hvc1] at hj; simp; omega
              have hj2 : j < (st.heap ++ [Elem.expr st.store.length]).length := by
                simpa [hhp1] using hj1
              have hEq : st1.heap[j]'hj1 = (st.heap ++ [Elem.expr st.store.length])[j]'hj2 := by
                simp [hhp1]
              rw [hEq]
              by_cases hlt : j < st.varCount
              · rw [List.getElem_append_left (by omega)]
                exact hget j hlt
              · have heq : j = st.varCount := by rw [hvc1] at hj; omega
                subst heq
                rw [List.getElem_append_right (by omega)]
                simp [hHL, hSL]
            have hStLen1 : st.store.length + 1 = st1.store.length := by simp [hStore]
            rw [hStLen1] at hLoad
            obtain ⟨st', hFold, hRel, hStk', hHy', hSL', hHL', hVC', hPref'⟩ :=
              ih mtRest _ st1 msOut hTRest hStk hHy (by simp [st1, State.alloc, hSL])
                (by simp [st1, State.alloc, hHL]) hPref1 hHp1
                (by rw [hStore]; exact storeArityOk_append_var hAr) hLoad
            refine ⟨st', ?_, hRel, hStk', hHy',
              by change st'.store.length = st.varCount + 1 + tRest.length at hSL'; simp only [List.length_cons]; omega,
              by change st'.heap.length = st.varCount + 1 + tRest.length at hHL'; simp only [List.length_cons]; omega,
              by change st'.varCount = st.varCount + 1 + tRest.length at hVC'; simp only [List.length_cons]; omega,
              by change HeapArgsPrefix (st.varCount + 1 + tRest.length) st'.heap at hPref'
                 simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hPref'⟩
            simp only [List.zipIdx_cons, List.foldlM_cons, bind, Option.bind, hSInfo, htb,
              Bool.false_eq_true, ↓reduceIte, hSub]
            exact hFold

theorem mmbLoadArgs?_refine {tables : Tables} {mode : Mode}
    {stT : M0Table} {t : M0Thy} {mts : M0MbTyList} {tys : List ExprType}
    {nh : MM0Nat} {msOut : M0MbState}
    (hThy : ThyMmbRel t tables) (hST : SortTableRel stT tables.sorts)
    (hT : MbTyListRel mts tys)
    (hLoad : mmbLoadArgs? stT mts .z .z .z tblEmptyFn (.mbenv t (ofMode mode) .strict) nh =
      some (.ok msOut)) :
    ∃ st,
      loadArgs tables.sorts tys = some st ∧
      MbStateRel mode tables msOut st ∧
      st.stack = [] ∧ st.hyps = [] ∧
      st.store.length = tys.length ∧
      st.heap.length = tys.length ∧
      st.varCount = tys.length ∧
      HeapArgsPrefix tys.length st.heap := by
  have h0 : StoreArityOk tables.terms [] := fun _ _ _ _ _ hs _ => by simp at hs
  have hP0 : HeapArgsPrefix 0 [] := ⟨Nat.le_refl 0, fun _ hj => by omega⟩
  obtain ⟨st, hFold, hRel, hStk, hHy, hSL, hHL, hVC, hPref⟩ :=
    mmbLoadArgs?_refine_go hThy hST mts tys tblEmptyFn ⟨[], [], [], [], 0, 0⟩ msOut
      hT rfl rfl rfl rfl hP0 (heapTableRel_empty []) h0
      (by simpa [MM0Nat.ofNat_zero] using hLoad)
  exact ⟨st, hFold, hRel, hStk, hHy, by simpa using hSL, by simpa using hHL,
    by simpa using hVC, by simpa using hPref⟩

theorem loadArgs_append_ret_forTermProof {sorts : List SortInfo} {args : List ExprType}
    {ret : ExprType} {st0 : State} {info : SortInfo}
    (hLoad : loadArgs sorts args = some st0)
    (hVarCount : st0.varCount = args.length)
    (hSort : sorts[ret.sort]? = some info)
    (hNotBound : ret.bound = false)
    (hDeps : ret.deps ⊆ Finset.range st0.nextBound) :
    ∃ loaded, loadArgs sorts (args ++ [ret]) = some loaded ∧
      loaded.forTermProof args.length = st0 := by
  unfold loadArgs at hLoad ⊢
  rw [List.zipIdx_append, List.foldlM_append, hLoad]
  simp only [bind, Option.bind, List.zipIdx, List.foldlM_cons, List.foldlM_nil, hSort, hNotBound,
    Bool.false_eq_true, ↓reduceIte, hDeps, Option.pure_def]
  refine ⟨_, rfl, ?_⟩
  rcases st0 with ⟨store, stack, heap, hyps, nb, vc⟩
  simp only at hVarCount
  subst hVarCount
  simp [State.forTermProof, State.alloc]

/-- Refines `mmb.stmt-sort` onto `sorts < numSorts` + `ThyMmbRel` extension. -/
theorem mmbStmtSortFn_refine {t t' : M0Thy} {tables : Tables}
    {numSorts sz data : Nat} {info : SortInfo}
    (hThy : ThyMmbRel t tables)
    (hOk : mmbStmtSortFn t (.ofNat numSorts) (.ofNat sz) (.ofNat data) (ofSortInfo info) = .ok t') :
    tables.sorts.length < numSorts ∧
    ThyMmbRel t' ⟨tables.sorts ++ [info], tables.terms, tables.thms⟩ := by
  rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
  simp only [mmbStmtSortFn, hST.1, natEqFn_ofNat, natLtFn_ofNat] at hOk
  cases h1 : decide (data = sz) with
  | false => rw [h1] at hOk; simp [MBool.ofBool, mmbStmtSortGFn] at hOk
  | true =>
    rw [h1] at hOk
    cases h2 : decide (tables.sorts.length < numSorts) with
    | false => rw [h2] at hOk; simp [MBool.ofBool, mmbStmtSortGFn] at hOk
    | true =>
      rw [h2] at hOk
      simp only [MBool.ofBool, mmbStmtSortGFn, M0ThyRes.ok.injEq] at hOk
      subst hOk
      exact ⟨of_decide_eq_true h2,
        _, ttT, ktT, htT, rfl, sortTableRel_put hST info, hTT, hKT⟩

/-- Refines `mmb.term-precheck` onto `terms.length < numTerms`, `sorts[retSort]? = some info`, `!info.pure`. -/
theorem mmbTermPrecheckFn_refine {t : M0Thy} {tables : Tables} {numTerms retSort : Nat}
    (hThy : ThyMmbRel t tables)
    (hOk : mmbTermPrecheckFn t (.ofNat numTerms) (.ofNat retSort) = .ok) :
    tables.terms.length < numTerms ∧
    ∃ info, tables.sorts[retSort]? = some info ∧ info.pure = false := by
  rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, _⟩
  simp only [mmbTermPrecheckFn, hTT.1, natLtFn_ofNat] at hOk
  cases hCap : decide (tables.terms.length < numTerms) with
  | false => rw [hCap] at hOk; simp [MBool.ofBool, mmbTermPrecheckCapFn] at hOk
  | true =>
    rw [hCap] at hOk
    simp only [MBool.ofBool, mmbTermPrecheckCapFn, hST.2 retSort] at hOk
    cases hs : tables.sorts[retSort]? with
    | none => rw [hs] at hOk; simp [mmbTermPrecheckSortFn] at hOk
    | some info =>
      rw [hs] at hOk
      cases hp : info.pure with
      | true => simp [ofSortInfo, hp, MBool.ofBool, mmbTermPrecheckSortFn] at hOk
      | false => exact ⟨of_decide_eq_true hCap, info, rfl, hp⟩

/-- Refines `mmb.def-begin` (paired with `mmb.term-precheck`) onto `loadArgs ... (args ++ [ret])`
and its `forTermProof args.length` initial machine state. -/
theorem mmbDefBegin?_refine {t : M0Thy} {tables : Tables}
    {retSort : Nat} {info : SortInfo} {argTys : M0MbTyList} {retTy : M0MbTy}
    {args : List ExprType} {ret : ExprType} {ms : M0MbState}
    (hThy : ThyMmbRel t tables)
    (hSort : tables.sorts[retSort]? = some info)
    (hArgsT : MbTyListRel argTys args) (hRetT : MbTyRel retTy ret)
    (hOk : mmbDefBegin? t .strict (.ofNat retSort) argTys retTy = some (.ok ms)) :
    ret.sort = retSort ∧ ret.bound = false ∧
    ∃ loaded st0,
      loadArgs tables.sorts (args ++ [ret]) = some loaded ∧
      loaded.forTermProof args.length = st0 ∧
      MbStateRel .definition tables ms st0 ∧
      HeapArgsPrefix args.length st0.heap := by
  rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
  simp only [mmbDefBegin?, bind, Option.bind] at hOk
  cases hL : mmbLoadArgs? stT argTys .z .z .z tblEmptyFn
      (.mbenv (.thy stT ttT ktT htT) .defK .strict) .z with
  | none => rw [hL] at hOk; simp at hOk
  | some sr =>
    rw [hL] at hOk
    cases sr with
    | err _ => simp [mmbDefBeginRet?] at hOk
    | ok ms0 =>
      obtain ⟨st0, hLoad, hRel, hStk, hHy, hSL, hHL, hVC, hPref⟩ :=
        mmbLoadArgs?_refine (mode := .definition)
          ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩ hST hArgsT hL
      rcases hRel with ⟨t0, mhyps0, hl0, mstk0, mhp0, muh0, rfl, hThy0, hStk0, hHp0, hHy0, hAr0⟩
      rcases hRetT with ⟨rdm, rfl, hrdm⟩
      cases hrb : ret.bound with
      | true => simp [hrb, MBool.ofBool, mmbDefBeginRet?] at hOk
      | false =>
        simp only [hrb, MBool.ofBool, mmbDefBeginRet?, natEqFn_ofNat, dsBelow?_ofNat,
          bind, Option.bind] at hOk
        cases hEq : decide (ret.sort = retSort) with
        | false => rw [hEq] at hOk; simp [mmbDefBeginRetGFn] at hOk
        | true =>
          rw [hEq] at hOk
          cases hBel : decide (rdm < 2 ^ st0.nextBound) with
          | false => rw [hBel] at hOk; simp [mmbDefBeginRetGFn] at hOk
          | true =>
            rw [hBel] at hOk
            simp only [mmbDefBeginRetGFn, Option.some.injEq, M0StateRes.ok.injEq] at hOk
            subst hOk
            have hrs : ret.sort = retSort := of_decide_eq_true hEq
            have hDeps : ret.deps ⊆ Finset.range st0.nextBound := by
              rw [← hrdm, bitFinset_subset_range_iff]; exact of_decide_eq_true hBel
            have hS' : tables.sorts[ret.sort]? = some info := by rw [hrs]; exact hSort
            obtain ⟨loaded, hLoadFull, hFor⟩ :=
              loadArgs_append_ret_forTermProof hLoad hVC hS' hrb hDeps
            exact ⟨hrs, rfl, loaded, st0, hLoadFull, hFor,
              ⟨t0, mhyps0, hl0, mstk0, mhp0, muh0, rfl, hThy0, hStk0, hHp0, hHy0, hAr0⟩, hPref⟩

/-- Refines `mmb.term-precheck` + `mmb.stmt-term-prim` onto `kmCheckTermDecl ... [] = true`
and `ThyMmbRel` extension. -/
theorem mmbStmtTermPrim?_refine {t t' : M0Thy} {tables : Tables}
    {numTerms bodyOff nextOff : Nat} {isLocal : MBool}
    {te : TermEntry} {argTys : M0MbTyList} {retTy : M0MbTy}
    (hThy : ThyMmbRel t tables) (hNoVal : te.value = none)
    (hArgsT : MbTyListRel argTys te.args) (hRetT : MbTyRel retTy te.ret)
    (hPre : mmbTermPrecheckFn t (.ofNat numTerms) (.ofNat te.sort) = .ok)
    (hOk : mmbStmtTermPrim? t (.ofNat bodyOff) (.ofNat nextOff) isLocal (.ofNat te.sort) argTys retTy =
      some (.ok t')) :
    tables.terms.length < numTerms ∧
    kmCheckTermDecl tables te [] = true ∧
    ThyMmbRel t' ⟨tables.sorts, tables.terms ++ [te], tables.thms⟩ := by
  obtain ⟨hLt, info, hSort, hPure⟩ := mmbTermPrecheckFn_refine hThy hPre
  simp only [mmbStmtTermPrim?, bind, Option.bind] at hOk
  cases hBeg : mmbDefBegin? t .strict (.ofNat te.sort) argTys retTy with
  | none => rw [hBeg] at hOk; simp at hOk
  | some sr =>
    rw [hBeg] at hOk
    cases sr with
    | err _ => simp [mmbStmtTermPrimGFn] at hOk
    | ok ms =>
      obtain ⟨hrs, hrb, loaded, st0, hLoadFull, _, hRel, _⟩ :=
        mmbDefBegin?_refine hThy hSort hArgsT hRetT hBeg
      rcases hRel with ⟨t0, _, _, _, _, _, rfl, hThy0, _, _, _, _⟩
      rcases hThy0 with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
      rw [natEqFn_ofNat] at hOk
      cases hOff : decide (bodyOff = nextOff) with
      | false => rw [hOff] at hOk; simp [MBool.ofBool, mmbStmtTermPrimGFn] at hOk
      | true =>
        rw [hOff] at hOk
        cases isLocal with
        | t => simp [MBool.ofBool, mmbStmtTermPrimGFn] at hOk
        | f =>
          simp only [MBool.ofBool, mmbStmtTermPrimGFn, Option.some.injEq, M0ThyRes.ok.injEq] at hOk
          subst hOk
          rw [mtsLenFn_rel hArgsT]
          have hKm : kmCheckTermDecl tables te [] = true := by
            simp [kmCheckTermDecl, hSort, hPure, hrs, hrb, hLoadFull, hNoVal]
          have hTT' := mmbTermTableRel_put (isLocal := .f) hTT hrs hArgsT hRetT
          rw [hNoVal] at hTT'
          exact ⟨hLt, hKm, stT, _, ktT, htT, rfl, hST, hTT', hKT⟩

/-- Refines `mmb.term-precheck` + `mmb.def-begin` + `mmb.step-proofs` + `mmb.def-finish` (strict mode)
onto `kmCheckTermDecl tables te cmds = true` and `ThyMmbRel` extension. -/
theorem mmbDefCheck_strict_refine {t t' : M0Thy} {tables : Tables}
    {numTerms endOff nextOff : Nat} {isLocal : MBool}
    {te : TermEntry} {ucs : List UnifyCmd} {argTys : M0MbTyList} {retTy : M0MbTy}
    {cmds : List KPCmd} {ms0 ms1 : M0MbState}
    (hThy : ThyMmbRel t tables) (hVal : te.value = some ucs)
    (hArgsT : MbTyListRel argTys te.args) (hRetT : MbTyRel retTy te.ret)
    (hPre : mmbTermPrecheckFn t (.ofNat numTerms) (.ofNat te.sort) = .ok)
    (hBeg : mmbDefBegin? t .strict (.ofNat te.sort) argTys retTy = some (.ok ms0))
    (hRun : mmbStepProofs? (.ok ms0) (ofKPCmdList cmds) = some (.ok ms1))
    (hFin : mmbDefFinishFn ms1 (.ofNat endOff) (.ofNat nextOff) isLocal (.ofNat te.sort) argTys retTy
      (ofUnifyCmdList ucs) = .ok t') :
    tables.terms.length < numTerms ∧
    kmCheckTermDecl tables te cmds = true ∧
    ThyMmbRel t' ⟨tables.sorts, tables.terms ++ [te], tables.thms⟩ := by
  obtain ⟨hLt, info, hSort, hPure⟩ := mmbTermPrecheckFn_refine hThy hPre
  obtain ⟨hrs, hrb, loaded, st0, hLoadFull, hFor, hRel0, hPref0⟩ :=
    mmbDefBegin?_refine hThy hSort hArgsT hRetT hBeg
  obtain ⟨st1, hKmRun, hRel1⟩ := mmbStepProofs?_strict_refine hRel0 hRun
  have hPref1 := kmRun_preserves_heapArgsPrefix hPref0 hKmRun
  rcases hRel1 with ⟨t1, mhyps1, hl1, mstk1, mhp1, muh1, rfl, hThy1, hStk1, hHp1, hHy1, _⟩
  rcases st1 with ⟨store1, stack1, heap1, hyps1, nb1, vc1⟩
  let st1 : State := ⟨store1, stack1, heap1, hyps1, nb1, vc1⟩
  simp only [mmbDefFinishFn, natEqFn_ofNat] at hFin
  cases hOff : decide (endOff = nextOff) with
  | false => rw [hOff] at hFin; simp [MBool.ofBool, mmbDefFinishOffFn] at hFin
  | true =>
    rw [hOff] at hFin
    simp only [MBool.ofBool] at hFin
    cases hStk1 with
    | nil => simp [mmbDefFinishOffFn] at hFin
    | cons hSl hSRest =>
      cases hSRest with
      | cons _ _ => simp [mmbDefFinishOffFn] at hFin
      | nil =>
        cases hSl with
        | proof _ _ => simp [mmbDefFinishOffFn] at hFin
        | conv _ _ => simp [mmbDefFinishOffFn] at hFin
        | coconv _ _ => simp [mmbDefFinishOffFn] at hFin
        | @expr mval eval hValE =>
          rcases hRetT with ⟨rdm, rfl, hrdm⟩
          obtain ⟨vty, vdm, hvty, hvb, hvs, hvdp, hvbf⟩ := mbExprRel_typeOf hValE
          simp only [mmbDefFinishOffFn, hvb, hvs, hvdp, hrb, MBool.ofBool,
            mbSortsCompatFn, natEqFn_ofNat, dsSubsetFn_ofNat] at hFin
          cases hEqS : decide (vty.sort = te.ret.sort) with
          | false => rw [hEqS] at hFin; simp [mmbDefFinishValFn] at hFin
          | true =>
            rw [hEqS] at hFin
            cases hSub : dsSubsetMask vdm rdm with
            | false => rw [hSub] at hFin; simp [mmbDefFinishValFn] at hFin
            | true =>
              rw [hSub] at hFin
              simp only [mmbDefFinishValFn, mtsLenFn_rel hArgsT] at hFin
              rcases hPref1 with ⟨hlenHp, hGetHp⟩
              have hUh2 := mmbCopyHeapUheapFn_rel hHp1 te.args.length hlenHp hGetHp muh1
              cases hU : mmbRunUnifyFn (ofUnifyCmdList ucs) (.cons mval .nil)
                  (mmbCopyHeapUheapFn mhp1 muh1 .z (.ofNat te.args.length))
                  (.ofNat te.args.length) (.uenv .defK .nil mhyps1 (.mk .nil .nil)) with
              | err _ => rw [hU] at hFin; simp [mmbDefFinishUFn] at hFin
              | ok uh3 ue3 =>
                rw [hU] at hFin
                rcases hThy1 with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
                simp only [mmbDefFinishUFn, M0ThyRes.ok.injEq] at hFin
                subst hFin
                obtain ⟨u', hUkm, _, _, _, _, _, _⟩ :=
                  mmbRunUnifyFn_refine (umode := .definition) (ucs.map KUCmd.ofUnifyCmd)
                    (.cons mval .nil) (mmbCopyHeapUheapFn mhp1 muh1 .z (.ofNat te.args.length))
                    (.ofNat te.args.length) (.uenv .defK .nil mhyps1 (.mk .nil .nil))
                    ⟨[eval], (List.range te.args.length).map (·, false), [], st1.hyps⟩ uh3 ue3
                    ⟨.nil, mhyps1, .mk .nil .nil, rfl, .cons hValE .nil, hUh2, .nil, hHy1⟩ hU
                -- Note: in `.definition` mode, `kmUnifyRun` never inspects `u.hyps`!
                have hUkmNil : (kmUnifyRun st1.store .definition
                    ⟨[eval], (List.range te.args.length).map (·, false), [], []⟩
                    (ucs.map KUCmd.ofUnifyCmd)).isSome = true := by
                  have hInd : ∀ (cs : List KUCmd) (u : Unifier) (hs1 hs2 : List Nat) (uOut : Unifier),
                      kmUnifyRun st1.store .definition { u with hyps := hs1 } cs = some uOut →
                      ∃ uOut', kmUnifyRun st1.store .definition { u with hyps := hs2 } cs = some uOut' := by
                    intro cs
                    induction cs with
                    | nil =>
                      intro u hs1 hs2 uOut hr
                      simp only [kmUnifyRun] at hr ⊢
                      split at hr
                      · rename_i hc; simp [hc.1]
                      · cases hr
                    | cons c cr ihc =>
                      intro u hs1 hs2 uOut hr
                      rcases u with ⟨us, uh, um, uhy⟩
                      simp only [kmUnifyRun, bind, Option.bind] at hr ⊢
                      cases hstC : kmUnifyStep st1.store .definition ⟨us, uh, um, hs1⟩ c with
                      | none => rw [hstC] at hr; simp at hr
                      | some uMid =>
                        rw [hstC] at hr
                        have hStep2 : ∃ uMid', kmUnifyStep st1.store .definition ⟨us, uh, um, hs2⟩ c = some uMid' ∧
                            uMid'.stack = uMid.stack ∧ uMid'.heap = uMid.heap ∧ uMid'.main = uMid.main := by
                          cases c with
                          | ref i =>
                            simp only [kmUnifyStep, unifyStep, bind, Option.bind] at hstC ⊢
                            cases hh : uh[i]? with
                            | none => rw [hh] at hstC; simp at hstC
                            | some p =>
                              rw [hh] at hstC
                              cases us with
                              | nil => simp at hstC
                              | cons e r =>
                                simp only at hstC ⊢; split at hstC
                                · rename_i hc; cases hstC
                                  exact ⟨⟨r, uh, um, hs2⟩, by simp [hc], rfl, rfl, rfl⟩
                                · cases hstC
                          | term t =>
                            simp only [kmUnifyStep, unifyStep, unifyTerm, bind, Option.bind] at hstC ⊢
                            cases us with
                            | nil => simp at hstC
                            | cons e r =>
                              simp only at hstC ⊢
                              cases ha : st1.store[e]? with
                              | none => rw [ha] at hstC; simp at hstC
                              | some a =>
                                rw [ha] at hstC; simp only at hstC ⊢
                                cases hn : a.node with
                                | var _ => rw [hn] at hstC; simp at hstC
                                | app hd as =>
                                  rw [hn] at hstC; simp only at hstC ⊢; split at hstC
                                  · rename_i hc; cases hstC
                                    exact ⟨⟨as ++ r, uh, um, hs2⟩, by simp [hc], rfl, rfl, rfl⟩
                                  · cases hstC
                          | termSave t =>
                            simp only [kmUnifyStep, unifyStep, unifyTerm, bind, Option.bind] at hstC ⊢
                            cases us with
                            | nil => simp at hstC
                            | cons e r =>
                              simp only at hstC ⊢
                              cases ha : st1.store[e]? with
                              | none => rw [ha] at hstC; simp at hstC
                              | some a =>
                                rw [ha] at hstC; simp only at hstC ⊢
                                cases hn : a.node with
                                | var _ => rw [hn] at hstC; simp at hstC
                                | app hd as =>
                                  rw [hn] at hstC; simp only at hstC ⊢; split at hstC
                                  · rename_i hc; cases hstC
                                    exact ⟨⟨as ++ r, uh ++ [(e, true)], um, hs2⟩, by simp [hc], rfl, rfl, rfl⟩
                                  · cases hstC
                          | dummy s =>
                            simp only [kmUnifyStep, unifyStep, bind, Option.bind,
                              ne_eq, not_true_eq_false, ↓reduceIte] at hstC ⊢
                            cases us with
                            | nil => simp at hstC
                            | cons e r =>
                              simp only at hstC ⊢
                              cases ha : st1.store[e]? with
                              | none => rw [ha] at hstC; simp at hstC
                              | some a =>
                                rw [ha] at hstC; simp only at hstC ⊢
                                cases hn : a.node with
                                | app _ _ => rw [hn] at hstC; simp at hstC
                                | var _ =>
                                  rw [hn] at hstC; simp only at hstC ⊢; split at hstC
                                  · rename_i hc; cases hstC
                                    exact ⟨⟨r, uh ++ [(e, false)], um, hs2⟩, by simp [hc], rfl, rfl, rfl⟩
                                  · cases hstC
                          | hyp => simp [kmUnifyStep, unifyStep] at hstC
                          | bad => simp [kmUnifyStep] at hstC
                          | err => simp [kmUnifyStep] at hstC
                        obtain ⟨uMid', hst2, hS, hH, hM⟩ := hStep2
                        rw [hst2]
                        have hEq2 : uMid' = { uMid with hyps := uMid'.hyps } := by
                          rcases uMid with ⟨s1, h1, m1, hy1⟩
                          rcases uMid' with ⟨s2, h2, m2, hy2⟩
                          simp only at hS hH hM; subst hS; subst hH; subst hM; rfl
                        rw [hEq2]
                        exact ihc uMid uMid.hyps uMid'.hyps uOut hr
                  obtain ⟨uOut', hOut'⟩ := hInd (ucs.map KUCmd.ofUnifyCmd)
                    ⟨[eval], (List.range te.args.length).map (·, false), [], []⟩ st1.hyps [] u' hUkm
                  simp [hOut']
                have hFits : vty.fits te.ret = true := by
                  simp [ExprType.fits, hrb, of_decide_eq_true hEqS]
                have hSubDeps : vty.deps ⊆ te.ret.deps := by
                  rw [← hvbf, ← hrdm]; exact (dsSubsetMask_iff vdm rdm).mp hSub
                have hKm : kmCheckTermDecl tables te cmds = true := by
                  unfold kmCheckTermDecl
                  simp [hSort, hPure, hrs, hrb, hLoadFull, hFor, hVal, hKmRun,
                    hvty, hFits, hSubDeps, hUkmNil, st1]
                have hTT' := mmbTermTableRel_put (isLocal := isLocal) hTT hrs hArgsT ⟨rdm, rfl, hrdm⟩
                have hTT'' : MmbTermTableRel
                    (tblPutFn ttT (.term (.entry (.ofNat te.args.length) .t
                      (.mt .f (.ofNat te.ret.sort) (DepSet.ofNat rdm)) argTys
                      (ofUnifyCmdList ucs) isLocal)))
                    (tables.terms ++ [te]) := by
                  simpa [hVal, hrb, MBool.ofBool] using hTT'
                exact ⟨hLt, hKm, stT, _, ktT, htT, rfl, hST, hTT'', hKT⟩

/-- Refines `mmb.thm-precheck` + `mmb.thm-begin` + `mmb.step-proofs` + `mmb.thm-finish` (strict mode)
onto `kmCheckAssertion tables ke cmds isAxiom = true` and `ThyMmbRel` extension. -/
theorem mmbThmCheck_strict_refine {t t' : M0Thy} {tables : Tables}
    {numThms endOff nextOff : Nat} {isAxiom : Bool} {isLocal : MBool}
    {ke : ThmEntry} {argTys : M0MbTyList} {cmds : List KPCmd}
    {nh : MM0Nat} {ms0 ms1 : M0MbState} {hrs : M0HoleRecList}
    (hThy : ThyMmbRel t tables)
    (hArgsT : MbTyListRel argTys ke.args)
    (hPre : mmbThmPrecheckFn t (.ofNat numThms) = .ok)
    (hBeg : mmbThmBegin? t .strict argTys nh = some (.ok ms0))
    (hRun : mmbStepProofs? (.ok ms0) (ofKPCmdList cmds) = some (.ok ms1))
    (hFin : mmbThmFinishFn ms1 (.ofNat endOff) (.ofNat nextOff) (.ofBool (!isAxiom)) (.ofBool isAxiom)
      isLocal argTys (ofUnifyCmdList ke.unify) = .okHoles t' hrs) :
    tables.thms.length < numThms ∧
    kmCheckAssertion tables ke cmds isAxiom = true ∧
    ThyMmbRel t' ⟨tables.sorts, tables.terms, tables.thms ++ [ke]⟩ := by
  rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
  simp only [mmbThmPrecheckFn, hKT.1, natLtFn_ofNat] at hPre
  cases hCap : decide (tables.thms.length < numThms) with
  | false => rw [hCap] at hPre; simp [MBool.ofBool, mmbThmPrecheckCapFn] at hPre
  | true =>
    have hLt : tables.thms.length < numThms := of_decide_eq_true hCap
    obtain ⟨st0, hLoad, hRel0, _, _, _, _, _, hPref0⟩ :=
      mmbLoadArgs?_refine (mode := .assertion)
        ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩ hST hArgsT hBeg
    obtain ⟨st1, hKmRun, hRel1⟩ := mmbStepProofs?_strict_refine hRel0 hRun
    have hPref1 := kmRun_preserves_heapArgsPrefix hPref0 hKmRun
    rcases hRel1 with ⟨t1, mhyps1, hl1, mstk1, mhp1, muh1, rfl, hThy1, hStk1, hHp1, hHy1, _⟩
    rcases st1 with ⟨store1, stack1, heap1, hyps1, nb1, vc1⟩
    let st1 : State := ⟨store1, stack1, heap1, hyps1, nb1, vc1⟩
    simp only [mmbThmFinishFn, natEqFn_ofNat] at hFin
    cases hOff : decide (endOff = nextOff) with
    | false => rw [hOff] at hFin; simp [MBool.ofBool, mmbThmFinishOffFn] at hFin
    | true =>
      rw [hOff] at hFin
      simp only [MBool.ofBool] at hFin
      cases hStk1 with
      | nil => cases isAxiom <;> simp [mmbThmFinishOffFn] at hFin
      | cons hSl hSRest =>
        cases hSRest with
        | cons _ _ => cases isAxiom <;> simp [mmbThmFinishOffFn] at hFin
        | nil =>
          rcases hThy1 with ⟨stT1, ttT1, ktT1, htT1, rfl, hST1, hTT1, hKT1⟩
          rcases hl1 with ⟨nh1, hrs1⟩
          cases isAxiom with
          | false =>
            simp only [Bool.not_false] at hFin
            cases hSl with
            | expr _ => simp [mmbThmFinishOffFn] at hFin
            | conv _ _ => simp [mmbThmFinishOffFn] at hFin
            | coconv _ _ => simp [mmbThmFinishOffFn] at hFin
            | @proof mval eval dVal hValE =>
              obtain ⟨vty, _, hvty, _, hvs, _, _⟩ := mbExprRel_typeOf hValE
              simp only [mmbThmFinishOffFn, mmbCtxStFn, hvs, hST1.2 vty.sort] at hFin
              cases hSInfo : tables.sorts[vty.sort]? with
              | none => rw [hSInfo] at hFin; simp [mmbSortProvableFn, mmbThmFinishValFn] at hFin
              | some info =>
                rw [hSInfo] at hFin
                cases hProv : info.provable with
                | false => simp [ofSortInfo, hProv, MBool.ofBool, mmbSortProvableFn, mmbThmFinishValFn] at hFin
                | true =>
                  simp only [ofSortInfo, hProv, MBool.ofBool, mmbSortProvableFn, mmbThmFinishValFn,
                    mtsLenFn_rel hArgsT] at hFin
                  rcases hPref1 with ⟨hlenHp, hGetHp⟩
                  have hUh2 := mmbCopyHeapUheapFn_rel hHp1 ke.args.length hlenHp hGetHp muh1
                  cases hU : mmbRunUnifyFn (ofUnifyCmdList ke.unify) (.cons mval .nil)
                      (mmbCopyHeapUheapFn mhp1 muh1 .z (.ofNat ke.args.length))
                      (.ofNat ke.args.length) (.uenv .thmEnd .nil mhyps1 dVal) with
                  | err _ => rw [hU] at hFin; simp [mmbThmFinishUFn] at hFin
                  | ok uh3 ue3 =>
                    rw [hU] at hFin
                    simp only [mmbThmFinishUFn, M0ThyRes.okHoles.injEq] at hFin
                    rcases hFin with ⟨rfl, rfl⟩
                    obtain ⟨u', hUkm, _, _, _, _, _, _⟩ :=
                      mmbRunUnifyFn_refine (umode := .statement) (ke.unify.map KUCmd.ofUnifyCmd)
                        (.cons mval .nil) (mmbCopyHeapUheapFn mhp1 muh1 .z (.ofNat ke.args.length))
                        (.ofNat ke.args.length) (.uenv .thmEnd .nil mhyps1 dVal)
                        ⟨[eval], (List.range ke.args.length).map (·, false), [], st1.hyps⟩ uh3 ue3
                        ⟨.nil, mhyps1, dVal, rfl, .cons hValE .nil, hUh2, .nil, hHy1⟩ hU
                    have hUkm' : unifyRun store1 .statement
                        ⟨[eval], (List.range ke.args.length).map (·, false), [], hyps1⟩ ke.unify = some u' := by
                      simpa [kmUnifyRun_refines, st1] using hUkm
                    have hKm : kmCheckAssertion tables ke cmds false = true := by
                      unfold kmCheckAssertion
                      rw [hLoad, Option.bind_some, hKmRun]
                      simp [finishAssertion, State.typeOf, hvty, hSInfo, hProv, hUkm']
                    exact ⟨hLt, hKm, stT1, ttT1, _, htT1, rfl, hST1, hTT1,
                      mmbThmTableRel_put hKT1 hArgsT⟩
          | true =>
            simp only [Bool.not_true] at hFin
            cases hSl with
            | proof _ _ => simp [mmbThmFinishOffFn] at hFin
            | conv _ _ => simp [mmbThmFinishOffFn] at hFin
            | coconv _ _ => simp [mmbThmFinishOffFn] at hFin
            | @expr mval eval hValE =>
              obtain ⟨vty, _, hvty, _, hvs, _, _⟩ := mbExprRel_typeOf hValE
              simp only [mmbThmFinishOffFn, mmbCtxStFn, hvs, hST1.2 vty.sort] at hFin
              cases hSInfo : tables.sorts[vty.sort]? with
              | none => rw [hSInfo] at hFin; simp [mmbSortProvableFn, mmbThmFinishValFn] at hFin
              | some info =>
                rw [hSInfo] at hFin
                cases hProv : info.provable with
                | false => simp [ofSortInfo, hProv, MBool.ofBool, mmbSortProvableFn, mmbThmFinishValFn] at hFin
                | true =>
                  simp only [ofSortInfo, hProv, MBool.ofBool, mmbSortProvableFn, mmbThmFinishValFn,
                    mtsLenFn_rel hArgsT] at hFin
                  rcases hPref1 with ⟨hlenHp, hGetHp⟩
                  have hUh2 := mmbCopyHeapUheapFn_rel hHp1 ke.args.length hlenHp hGetHp muh1
                  cases hU : mmbRunUnifyFn (ofUnifyCmdList ke.unify) (.cons mval .nil)
                      (mmbCopyHeapUheapFn mhp1 muh1 .z (.ofNat ke.args.length))
                      (.ofNat ke.args.length) (.uenv .thmEnd .nil mhyps1 (.mk .nil .nil)) with
                  | err _ => rw [hU] at hFin; simp [mmbThmFinishUFn] at hFin
                  | ok uh3 ue3 =>
                    rw [hU] at hFin
                    simp only [mmbThmFinishUFn, M0ThyRes.okHoles.injEq] at hFin
                    rcases hFin with ⟨rfl, rfl⟩
                    obtain ⟨u', hUkm, _, _, _, _, _, _⟩ :=
                      mmbRunUnifyFn_refine (umode := .statement) (ke.unify.map KUCmd.ofUnifyCmd)
                        (.cons mval .nil) (mmbCopyHeapUheapFn mhp1 muh1 .z (.ofNat ke.args.length))
                        (.ofNat ke.args.length) (.uenv .thmEnd .nil mhyps1 (.mk .nil .nil))
                        ⟨[eval], (List.range ke.args.length).map (·, false), [], st1.hyps⟩ uh3 ue3
                        ⟨.nil, mhyps1, .mk .nil .nil, rfl, .cons hValE .nil, hUh2, .nil, hHy1⟩ hU
                    have hUkm' : unifyRun store1 .statement
                        ⟨[eval], (List.range ke.args.length).map (·, false), [], hyps1⟩ ke.unify = some u' := by
                      simpa [kmUnifyRun_refines, st1] using hUkm
                    have hKm : kmCheckAssertion tables ke cmds true = true := by
                      unfold kmCheckAssertion
                      rw [hLoad, Option.bind_some, hKmRun]
                      simp [finishAssertion, State.typeOf, hvty, hSInfo, hProv, hUkm']
                    exact ⟨hLt, hKm, stT1, ttT1, _, htT1, rfl, hST1, hTT1,
                      mmbThmTableRel_put hKT1 hArgsT⟩

theorem mmbFinishFileFn_refine {t : M0Thy} {tables : Tables}
    {numSorts numTerms numThms : Nat}
    (hThy : ThyMmbRel t tables)
    (hFin : mmbFinishFileFn t (.ofNat numSorts) (.ofNat numTerms) (.ofNat numThms) = .ok) :
    tables.sorts.length = numSorts ∧
    tables.terms.length = numTerms ∧
    tables.thms.length = numThms := by
  rcases hThy with ⟨stT, ttT, ktT, htT, rfl, hST, hTT, hKT⟩
  simp only [mmbFinishFileFn, hST.1, hTT.1, hKT.1, natEqFn_ofNat] at hFin
  cases h1 : decide (tables.sorts.length = numSorts) with
  | false => rw [h1] at hFin; simp [MBool.ofBool, mmbFinishFileGFn] at hFin
  | true =>
    rw [h1] at hFin
    cases h2 : decide (tables.terms.length = numTerms) with
    | false => rw [h2] at hFin; simp [MBool.ofBool, mmbFinishFileGFn] at hFin
    | true =>
      rw [h2] at hFin
      cases h3 : decide (tables.thms.length = numThms) with
      | false => rw [h3] at hFin; simp [MBool.ofBool, mmbFinishFileGFn] at hFin
      | true =>
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩

/-- Strict-mode sequential MMB file verification run of `MM0Kernel.module`'s Phase A judgments. -/
inductive MmbSourceVerify (source : Tables) :
    Nat → Nat → Nat → M0Thy → List KStatement → Prop where
  | finish {sorts terms thms : Nat} {t : M0Thy} :
      mmbFinishFileFn t (.ofNat source.sorts.length) (.ofNat source.terms.length)
        (.ofNat source.thms.length) = .ok →
      MmbSourceVerify source sorts terms thms t []
  | sort {sorts terms thms sz data : Nat} {t t' : M0Thy} {info : SortInfo} {rest : List KStatement} :
      source.sorts[sorts]? = some info →
      mmbStmtSortFn t (.ofNat source.sorts.length) (.ofNat sz) (.ofNat data) (ofSortInfo info) = .ok t' →
      MmbSourceVerify source (sorts + 1) terms thms t' rest →
      MmbSourceVerify source sorts terms thms t (⟨.sort, []⟩ :: rest)
  | termPrim {sorts terms thms bodyOff nextOff : Nat} {t t' : M0Thy}
      {te : TermEntry} {argTys : M0MbTyList} {retTy : M0MbTy} {isLocal : MBool}
      {rest : List KStatement} :
      source.terms[terms]? = some te →
      te.value = none →
      MbTyListRel argTys te.args → MbTyRel retTy te.ret →
      mmbTermPrecheckFn t (.ofNat source.terms.length) (.ofNat te.sort) = .ok →
      mmbStmtTermPrim? t (.ofNat bodyOff) (.ofNat nextOff) isLocal (.ofNat te.sort) argTys retTy =
        some (.ok t') →
      MmbSourceVerify source sorts (terms + 1) thms t' rest →
      MmbSourceVerify source sorts terms thms t (⟨.term, []⟩ :: rest)
  | defDecl {sorts terms thms endOff nextOff : Nat} {t t' : M0Thy}
      {te : TermEntry} {ucs : List UnifyCmd} {argTys : M0MbTyList} {retTy : M0MbTy}
      {isLocal : MBool} {cmds : List KPCmd} {ms0 ms1 : M0MbState}
      {rest : List KStatement} :
      source.terms[terms]? = some te →
      te.value = some ucs →
      MbTyListRel argTys te.args → MbTyRel retTy te.ret →
      mmbTermPrecheckFn t (.ofNat source.terms.length) (.ofNat te.sort) = .ok →
      mmbDefBegin? t .strict (.ofNat te.sort) argTys retTy = some (.ok ms0) →
      mmbStepProofs? (.ok ms0) (ofKPCmdList cmds) = some (.ok ms1) →
      mmbDefFinishFn ms1 (.ofNat endOff) (.ofNat nextOff) isLocal (.ofNat te.sort) argTys retTy
        (ofUnifyCmdList ucs) = .ok t' →
      MmbSourceVerify source sorts (terms + 1) thms t' rest →
      MmbSourceVerify source sorts terms thms t (⟨.term, cmds⟩ :: rest)
  | assertion {sorts terms thms endOff nextOff : Nat} {t t' : M0Thy}
      {ke : ThmEntry} {argTys : M0MbTyList} {isAxiom : Bool} {isLocal : MBool}
      {cmds : List KPCmd} {nh : MM0Nat} {ms0 ms1 : M0MbState} {hrs : M0HoleRecList}
      {rest : List KStatement} :
      source.thms[thms]? = some ke →
      MbTyListRel argTys ke.args →
      mmbThmPrecheckFn t (.ofNat source.thms.length) = .ok →
      mmbThmBegin? t .strict argTys nh = some (.ok ms0) →
      mmbStepProofs? (.ok ms0) (ofKPCmdList cmds) = some (.ok ms1) →
      mmbThmFinishFn ms1 (.ofNat endOff) (.ofNat nextOff) (.ofBool (!isAxiom)) (.ofBool isAxiom)
        isLocal argTys (ofUnifyCmdList ke.unify) = .okHoles t' hrs →
      MmbSourceVerify source sorts terms (thms + 1) t' rest →
      MmbSourceVerify source sorts terms thms t
        (⟨if isAxiom then .axiomDecl else .theoremDecl, cmds⟩ :: rest)

private theorem take_succ_eq_append {α : Type*} (xs : List α) {i : Nat} {a : α}
    (h : xs[i]? = some a) : xs.take (i + 1) = xs.take i ++ [a] := by
  rw [List.take_add_one, h, Option.toList_some]

theorem mmbSourceVerify_refines_kmVerifyFrom {source : Tables}
    {sorts terms thms : Nat} {t : M0Thy} {stmts : List KStatement}
    (hSL : sorts ≤ source.sorts.length)
    (hTL : terms ≤ source.terms.length)
    (hKL : thms ≤ source.thms.length)
    (hRel : ThyMmbRel t ⟨source.sorts.take sorts, source.terms.take terms, source.thms.take thms⟩)
    (hVer : MmbSourceVerify source sorts terms thms t stmts) :
    kmVerifyFrom source sorts terms thms stmts = true := by
  induction hVer with
  | @finish s tr k t hFin =>
    obtain ⟨hs, ht, hk⟩ := mmbFinishFileFn_refine hRel hFin
    simp only [List.length_take, Nat.min_eq_left hSL, Nat.min_eq_left hTL, Nat.min_eq_left hKL] at hs ht hk
    simp [kmVerifyFrom, hs, ht, hk]
  | @sort s tr k sz data t t' info rest hGet hStmt _ ih =>
    obtain ⟨hLt, hRel'⟩ := mmbStmtSortFn_refine hRel hStmt
    simp only [List.length_take, Nat.min_eq_left hSL] at hLt
    have hNext : (source.sorts.take s ++ [info]) = source.sorts.take (s + 1) :=
      (take_succ_eq_append source.sorts hGet).symm
    rw [hNext] at hRel'
    simp only [kmVerifyFrom, List.isEmpty_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hLt, ih (by omega) hTL hKL hRel'⟩
  | @termPrim s tr k bodyOff nextOff t t' te argTys retTy isLocal rest hGet hNoVal hAT hRT hPre hPrim _ ih =>
    obtain ⟨hLt, hKm, hRel'⟩ := mmbStmtTermPrim?_refine hRel hNoVal hAT hRT hPre hPrim
    simp only [List.length_take, Nat.min_eq_left hTL] at hLt
    have hNext : (source.terms.take tr ++ [te]) = source.terms.take (tr + 1) :=
      (take_succ_eq_append source.terms hGet).symm
    rw [hNext] at hRel'
    simp only [kmVerifyFrom, hGet, Bool.and_eq_true]
    exact ⟨hKm, ih hSL (by omega) hKL hRel'⟩
  | @defDecl s tr k endOff nextOff t t' te ucs argTys retTy isLocal cmds ms0 ms1 rest hGet hVal hAT hRT hPre hBeg hRun hFin _ ih =>
    obtain ⟨hLt, hKm, hRel'⟩ := mmbDefCheck_strict_refine hRel hVal hAT hRT hPre hBeg hRun hFin
    simp only [List.length_take, Nat.min_eq_left hTL] at hLt
    have hNext : (source.terms.take tr ++ [te]) = source.terms.take (tr + 1) :=
      (take_succ_eq_append source.terms hGet).symm
    rw [hNext] at hRel'
    simp only [kmVerifyFrom, hGet, Bool.and_eq_true]
    exact ⟨hKm, ih hSL (by omega) hKL hRel'⟩
  | @assertion s tr k endOff nextOff t t' ke argTys isAxiom isLocal cmds nh ms0 ms1 hrs rest hGet hAT hPre hBeg hRun hFin _ ih =>
    obtain ⟨hLt, hKm, hRel'⟩ := mmbThmCheck_strict_refine hRel hAT hPre hBeg hRun hFin
    simp only [List.length_take, Nat.min_eq_left hKL] at hLt
    have hNext : (source.thms.take k ++ [ke]) = source.thms.take (k + 1) :=
      (take_succ_eq_append source.thms hGet).symm
    rw [hNext] at hRel'
    cases isAxiom with
    | true =>
      simp only [↓reduceIte, kmVerifyFrom, hGet, beq_self_eq_true, Bool.and_eq_true]
      exact ⟨hKm, ih hSL hTL (by omega) hRel'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, kmVerifyFrom, hGet, Bool.and_eq_true]
      exact ⟨by exact hKm, ih hSL hTL (by omega) hRel'⟩

theorem mmbSourceVerify_refines_kmVerify {source : Tables} {stmts : List KStatement}
    (hVer : MmbSourceVerify source 0 0 0 thyEmptyFn stmts) :
    kmVerify source stmts = true :=
  mmbSourceVerify_refines_kmVerifyFrom (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (by simpa using thyEmptyFn_mmbRel) hVer

/-- **Closed End-to-End Whole-File Strict MMB Soundness (`MM0Kernel.module` → `Kernel.Derives`):**
Any theorem verified in a complete strict-mode `MM0Kernel.module` Phase A run from `thy.empty`
yields `KernelDeclarations`, `Statements.theoremDecl`, and a genuine `Kernel.Derives` proof
in MM0 with zero `sorry`/`bad`/`err` opcodes. -/
theorem mmbSourceVerify_strict_theorem_derives
    (source : Tables) (preceding suffix : List KStatement)
    (statement : KStatement) (entry : ThmEntry)
    (kind : statement.kind = .theoremDecl)
    (read : source.thms[preceding.countP fun row =>
        row.kind == .axiomDecl || row.kind == .theoremDecl]? = some entry)
    (accepted : MmbSourceVerify source 0 0 0 thyEmptyFn (preceding ++ statement :: suffix)) :
    ∃ (signature : TermSignature) (definitions : Definition.Signature)
      (theorems : TheoremSignature) (declaration : TheoremDecl)
      (mPreceding : List Statement) (proof : List ProofCmd),
      preceding = mPreceding.map KStatement.ofStatement ∧
      statement.proof = proof.map KPCmd.ofProofCmd ∧
      KernelDeclarations signature definitions theorems (precedingTables source mPreceding) ∧
      Statements.theoremDecl (precedingTables source mPreceding).terms entry = some declaration ∧
      Derives signature definitions theorems
        (Statements.context entry.args ++ (dummySorts proof).map Binder.bound)
        declaration.hypotheses declaration.conclusion :=
  kmVerify_strict_theorem_derives source preceding suffix statement entry kind read
    (mmbSourceVerify_refines_kmVerify accepted)

end Mettapedia.Languages.MM0.RuleModuleSourceMmbRefine

end
