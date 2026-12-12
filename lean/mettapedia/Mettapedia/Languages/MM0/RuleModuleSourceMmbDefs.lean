module

public import Mettapedia.Languages.MM0.RuleModuleSourceDataDefs

/-!
# Source-Bound Phase A MMB Machine Specifications for `MM0Kernel.module`

Defines exact functional specifications for all 133 Phase A MMB machine judgments of
`MM0Kernel.module` (`mb.*`, `mmb.*`), using pure structural recursion via non-recursive
continuation `Step` combinators (zero `PSum` mutual overhead, definitional `rfl` unfolding
for every continuation step) and `natRank`-bounded termination for the two counted loops
(`mmb.uheap-disj` and `mmb.copy-heap-uheap`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs

open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs

def mbAllocFn : M0MbExpr → MM0Nat
  | (.var al _ _ _ _) => al
  | (.app al _ _ _ _) => al

def mbBoundFn : M0MbExpr → MBool
  | (.var _ _ b _ _) => b
  | (.app _ _ _ _ _) => MBool.f

def mbDepsFn : M0MbExpr → DepSet
  | (.var _ _ _ _ d) => d
  | (.app _ _ _ d _) => d

def mbSameFn : M0MbExpr → M0MbExpr → MBool
  | a, b => let aa := (mbAllocFn a); let ab := (mbAllocFn b); let r := (natEqFn aa ab); r

def mbSortFn : M0MbExpr → MM0Nat
  | (.var _ _ _ s _) => s
  | (.app _ _ s _ _) => s

def mbSortsCompatFn : MBool → MM0Nat → MBool → MM0Nat → MBool
  | _, fs, .f, ts => let r := (natEqFn fs ts); r
  | .t, fs, .t, ts => let r := (natEqFn fs ts); r
  | .f, _, .t, _ => MBool.f

def mmbAddRetBdlGStep (recP : DepSet → DepSet → DepSet) : MBool → DepSet → DepSet → DepSet → DepSet
  | .t, accum, _, retDeps => let r := (recP accum retDeps); r
  | .f, accum, bd, retDeps => let acc2 := (dsOrFn accum bd); let r := (recP acc2 retDeps); r

def mmbAddRetBdlFn : DepSet → DepSet → M0BoundDepList → DepSet
  | accum, _, .nil => accum
  | accum, retDeps, (.cons (.bd bm bd) rest) => let miss := (dsDisjointFn retDeps bm); let r := (mmbAddRetBdlGStep (fun _a0 _a1 => mmbAddRetBdlFn _a0 _a1 rest) miss accum bd retDeps); r

def mmbAddRetBdlGFn (_x0 : MBool) (_x1 : DepSet) (_x2 : DepSet) (_x3 : DepSet) (_x4 : M0BoundDepList) : DepSet :=
  mmbAddRetBdlGStep (fun _a0 _a1 => mmbAddRetBdlFn _a0 _a1 _x4) _x0 _x1 _x2 _x3

def mmbAllDisjBdlFn : DepSet → DepSet → M0BoundDepList → MBool
  | _, _, .nil => MBool.t
  | d, tDeps, (.cons (.bd bm bd) rest) => let miss := (dsDisjointFn tDeps bm); let has := (boolNotFn miss); let disj := (dsDisjointFn bd d); let ok1 := (boolOrFn has disj); let ok2 := (mmbAllDisjBdlFn d tDeps rest); let r := (boolAndFn ok1 ok2); r

def mmbChkRegSortFn : M0MbExpr → MM0Nat → MBool
  | (.var _ _ _ so _), ts => let ok := (natEqFn so ts); ok
  | (.app _ _ so _ _), ts => let ok := (natEqFn so ts); ok

def mmbCtaBndChk2Fn : MBool → MBool → DepSet → M0DepRes
  | .f, _, _ => (M0DepRes.err M0ErrKind.typeMismatch)
  | .t, .f, _ => (M0DepRes.err M0ErrKind.dv)
  | .t, .t, ad => (M0DepRes.ok ad)

def mmbUheapDisjFn (uh : M0Table) (i uhp : MM0Nat) (d : DepSet) : MBool :=
  match hlt : natLtFn i uhp with
  | .f => .t
  | .t =>
    have : natRank uhp - natRank (natIncFn i) < natRank uhp - natRank i := by
      have h1 := (natLtFn_eq_t_iff_rank i uhp).mp hlt
      have h2 := natRank_natIncFn_gt i
      omega
    match tblGetFn uh i with
    | .uheap (.saved _) => mmbUheapDisjFn uh (natIncFn i) uhp d
    | .uheap (.arg e) => boolAndFn (dsDisjointFn (mbDepsFn e) d) (mmbUheapDisjFn uh (natIncFn i) uhp d)
    | .none | .slot _ | .sortK _ | .term _ | .thmK _ => .t
termination_by natRank uhp - natRank i

def mmbUheapDisjCFn : M0Cell → M0Table → MM0Nat → MM0Nat → DepSet → MBool
  | .uheap (.saved _), uh, i, uhp, d => mmbUheapDisjFn uh (natIncFn i) uhp d
  | .uheap (.arg e), uh, i, uhp, d =>
      boolAndFn (dsDisjointFn (mbDepsFn e) d) (mmbUheapDisjFn uh (natIncFn i) uhp d)
  | .none, _, _, _, _ => .t
  | .slot _, _, _, _, _ => .t
  | .sortK _, _, _, _, _ => .t
  | .term _, _, _, _, _ => .t
  | .thmK _, _, _, _, _ => .t

def mmbUheapDisjGFn : MBool → M0Table → MM0Nat → MM0Nat → DepSet → MBool
  | .f, _, _, _, _ => .t
  | .t, uh, i, uhp, d => mmbUheapDisjCFn (tblGetFn uh i) uh i uhp d

theorem mmbUheapDisjFn_eq (uh : M0Table) (i uhp : MM0Nat) (d : DepSet) :
    mmbUheapDisjFn uh i uhp d = mmbUheapDisjGFn (natLtFn i uhp) uh i uhp d := by
  rw [mmbUheapDisjFn]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; simp only [h, mmbUheapDisjGFn]
    cases tblGetFn uh i with
    | uheap u => cases u <;> rfl
    | none | slot _ | sortK _ | term _ | thmK _ => rfl

def mmbCtaBndChkFn : M0MbExpr → MM0Nat → M0Table → MM0Nat → M0DepRes
  | (.var _ _ .t so ad), tSort, uh, uhp => let okSort := (natEqFn so tSort); let okDv := (mmbUheapDisjFn uh MM0Nat.z uhp ad); let r := (mmbCtaBndChk2Fn okSort okDv ad); r
  | (.var _ _ .f _ _), _, _, _ => (M0DepRes.err M0ErrKind.typeMismatch)
  | (.app _ _ _ _ _), _, _, _ => (M0DepRes.err M0ErrKind.typeMismatch)

def mmbCtaBndPutFn : M0DepRes → M0MbExpr → M0Table → MM0Nat → M0CtaBndRes
  | (.err e), _, _, _ => (M0CtaBndRes.err e)
  | (.ok ad), a, uh, uhp => let uh2 := (tblSetFn uh uhp (M0Cell.uheap (M0UHeapEntry.arg a))); let uhp2 := (natIncFn uhp); (M0CtaBndRes.ok ad uh2 uhp2)

def mmbCtaBndStepFn : M0MbExpr → MM0Nat → M0Table → MM0Nat → M0CtaBndRes
  | a, tSort, uh, uhp => let dr := (mmbCtaBndChkFn a tSort uh uhp); let r := (mmbCtaBndPutFn dr a uh uhp); r

def mmbCtaRegChk2Fn : MBool → MBool → M0BoolRes
  | .f, _ => (M0BoolRes.err M0ErrKind.typeMismatch)
  | .t, .f => (M0BoolRes.err M0ErrKind.dv)
  | .t, .t => M0BoolRes.ok

def mmbCtaRegChkFn : M0MbExpr → MM0Nat → DepSet → M0BoundDepList → M0BoolRes
  | (.var _ _ _ so ad), tSort, tDeps, bdl => let okSort := (natEqFn so tSort); let okDv := (mmbAllDisjBdlFn ad tDeps bdl); let r := (mmbCtaRegChk2Fn okSort okDv); r
  | (.app _ _ so ad _), tSort, tDeps, bdl => let okSort := (natEqFn so tSort); let okDv := (mmbAllDisjBdlFn ad tDeps bdl); let r := (mmbCtaRegChk2Fn okSort okDv); r

def mmbCtaRegPutFn : M0BoolRes → M0MbExpr → M0Table → MM0Nat → M0ThmArgsRes
  | (.err e), _, _, _ => (M0ThmArgsRes.err e)
  | .ok, a, uh, uhp => let uh2 := (tblSetFn uh uhp (M0Cell.uheap (M0UHeapEntry.arg a))); let uhp2 := (natIncFn uhp); (M0ThmArgsRes.ok uh2 uhp2)

def mmbCtaBndNextStep (recP : M0MbExprList → M0BoundDepList → MM0Nat → M0Table → MM0Nat → Option M0ThmArgsRes) : M0CtaBndRes → M0MbExprList → M0BoundDepList → MM0Nat → Option M0ThmArgsRes
  | (.err e), _, _, _ => some ((M0ThmArgsRes.err e))
  | (.ok ad uh2 uhp2), aRest, bdl, nb => do let bm ← (dsSingle? nb); let nb2 := (natIncFn nb); (recP aRest (M0BoundDepList.cons (M0BoundDep.bd bm ad) bdl) nb2 uh2 uhp2)

def mmbCtaRegNextStep (recP : M0MbExprList → M0BoundDepList → MM0Nat → M0Table → MM0Nat → Option M0ThmArgsRes) : M0ThmArgsRes → M0MbExprList → M0BoundDepList → MM0Nat → Option M0ThmArgsRes
  | (.err e), _, _, _ => some ((M0ThmArgsRes.err e))
  | (.ok uh2 uhp2), aRest, bdl, nb => (recP aRest bdl nb uh2 uhp2)

def mmbCtaGo? : M0MbExprList → M0MbTyList → M0BoundDepList → MM0Nat → M0Table → MM0Nat → Option M0ThmArgsRes
  | .nil, .nil, _, _, uh, uhp => some ((M0ThmArgsRes.ok uh uhp))
  | (.cons a aRest), (.cons (.mt .t tSort _) tRest), bdl, nb, uh, uhp => do let cbr := (mmbCtaBndStepFn a tSort uh uhp); (mmbCtaBndNextStep (fun _a0 _a1 _a2 _a3 _a4 => mmbCtaGo? _a0 tRest _a1 _a2 _a3 _a4) cbr aRest bdl nb)
  | (.cons a aRest), (.cons (.mt .f tSort tDeps) tRest), bdl, nb, uh, uhp => do let br := (mmbCtaRegChkFn a tSort tDeps bdl); let tar := (mmbCtaRegPutFn br a uh uhp); (mmbCtaRegNextStep (fun _a0 _a1 _a2 _a3 _a4 => mmbCtaGo? _a0 tRest _a1 _a2 _a3 _a4) tar aRest bdl nb)
  | _, _, _, _, _, _ => none

def mmbCtaBndNext? (_x0 : M0CtaBndRes) (_x1 : M0MbExprList) (_x2 : M0MbTyList) (_x3 : M0BoundDepList) (_x4 : MM0Nat) : Option M0ThmArgsRes :=
  mmbCtaBndNextStep (fun _a0 _a1 _a2 _a3 _a4 => mmbCtaGo? _a0 _x2 _a1 _a2 _a3 _a4) _x0 _x1 _x3 _x4

def mmbCtaRegNext? (_x0 : M0ThmArgsRes) (_x1 : M0MbExprList) (_x2 : M0MbTyList) (_x3 : M0BoundDepList) (_x4 : MM0Nat) : Option M0ThmArgsRes :=
  mmbCtaRegNextStep (fun _a0 _a1 _a2 _a3 _a4 => mmbCtaGo? _a0 _x2 _a1 _a2 _a3 _a4) _x0 _x1 _x3 _x4

def mmbCtaRegGStep (recP : M0MbExprList → M0Table → MM0Nat → Option M0ThmArgsRes) : MBool → M0MbExprList → M0Table → MM0Nat → Option M0ThmArgsRes
  | .f, _, _, _ => some ((M0ThmArgsRes.err M0ErrKind.typeMismatch))
  | .t, .nil, uh, uhp => some ((M0ThmArgsRes.ok uh uhp))
  | .t, (.cons a aRest), uh, uhp => do let uh2 := (tblSetFn uh uhp (M0Cell.uheap (M0UHeapEntry.arg a))); let uhp2 := (natIncFn uhp); (recP aRest uh2 uhp2)

def mmbCtaReg? : M0MbExprList → M0MbTyList → M0Table → MM0Nat → Option M0ThmArgsRes
  | .nil, .nil, uh, uhp => some ((M0ThmArgsRes.ok uh uhp))
  | (.cons a aRest), (.cons (.mt .f tSort _) tRest), uh, uhp => do let ok := (mmbChkRegSortFn a tSort); (mmbCtaRegGStep (fun _a0 _a1 _a2 => mmbCtaReg? _a0 tRest _a1 _a2) ok (M0MbExprList.cons a aRest) uh uhp)
  | (.cons a aRest), (.cons (.mt .t tSort _) tRest), uh, uhp => do let cbr := (mmbCtaBndStepFn a tSort uh uhp); (mmbCtaBndNext? cbr aRest tRest M0BoundDepList.nil MM0Nat.z)
  | _, _, _, _ => none

def mmbCtaRegG? (_x0 : MBool) (_x1 : M0MbExprList) (_x2 : M0MbTyList) (_x3 : M0Table) (_x4 : MM0Nat) : Option M0ThmArgsRes :=
  mmbCtaRegGStep (fun _a0 _a1 _a2 => mmbCtaReg? _a0 _x2 _a1 _a2) _x0 _x1 _x3 _x4

def mmbCheckThmArgs? : M0MbExprList → M0MbTyList → M0Table → Option M0ThmArgsRes
  | .nil, .nil, uh => some ((M0ThmArgsRes.ok uh MM0Nat.z))
  | (.cons a aRest), (.cons (.mt .f tSort _) tRest), uh => do let ok := (mmbChkRegSortFn a tSort); (mmbCtaRegG? ok (M0MbExprList.cons a aRest) tRest uh MM0Nat.z)
  | (.cons a aRest), (.cons (.mt .t tSort _) tRest), uh => do let cbr := (mmbCtaBndStepFn a tSort uh MM0Nat.z); (mmbCtaBndNext? cbr aRest tRest M0BoundDepList.nil MM0Nat.z)
  | _, _, _ => none

def mmbChk2argDeps3Fn : M0DepRes → DepSet → M0DepRes
  | (.err e), _ => (M0DepRes.err e)
  | (.ok d1), d0 => let d := (dsOrFn d0 d1); (M0DepRes.ok d)

def mmbChkArgDepGFn : MBool → DepSet → M0DepRes
  | .t, ad => (M0DepRes.ok ad)
  | .f, _ => (M0DepRes.err M0ErrKind.typeMismatch)

def mmbChkArgDepFn : M0MbExpr → MBool → MM0Nat → M0DepRes
  | (.var _ _ _ so ad), .f, ts => let ok := (natEqFn so ts); let r := (mmbChkArgDepGFn ok ad); r
  | (.var _ _ .t so ad), .t, ts => let ok := (natEqFn so ts); let r := (mmbChkArgDepGFn ok ad); r
  | (.var _ _ .f _ _), .t, _ => (M0DepRes.err M0ErrKind.typeMismatch)
  | (.app _ _ so ad _), .f, ts => let ok := (natEqFn so ts); let r := (mmbChkArgDepGFn ok ad); r
  | (.app _ _ _ _ _), .t, _ => (M0DepRes.err M0ErrKind.typeMismatch)

def mmbChk2argDeps2Fn : M0DepRes → M0MbExpr → MBool → MM0Nat → M0DepRes
  | (.err e), _, _, _ => (M0DepRes.err e)
  | (.ok d0), e1, tb1, ts1 => let dr1 := (mmbChkArgDepFn e1 tb1 ts1); let r := (mmbChk2argDeps3Fn dr1 d0); r

def mmbChk2argDepsFn : M0MbExpr → MBool → MM0Nat → M0MbExpr → MBool → MM0Nat → M0DepRes
  | e0, tb0, ts0, e1, tb1, ts1 => let dr0 := (mmbChkArgDepFn e0 tb0 ts0); let r := (mmbChk2argDeps2Fn dr0 e1 tb1 ts1); r

def mmbZipCoconv? : M0MbExprList → M0MbExprList → M0SlotList → Option M0SlotList
  | .nil, .nil, acc => some (acc)
  | (.cons x xs), (.cons y ys), acc => (mmbZipCoconv? xs ys (M0SlotList.cons (M0MbSlot.coconv x y) acc))
  | _, _, _ => none

def mmbCongG? : MBool → M0MbExprList → M0MbExprList → M0SlotList → Option M0RefRes
  | .f, _, _, _ => some ((M0RefRes.err M0ErrKind.cong))
  | .t, a1, a2, rest => do let rev ← (mmbZipCoconv? a1 a2 M0SlotList.nil); let stk2 := (slsRevOntoFn rev rest); some ((M0RefRes.ok stk2))

def mmbCongStep? : M0SlotList → Option M0RefRes
  | (.cons (.coconv (.app _ id1 _ _ a1) (.app _ id2 _ _ a2)) rest) => do let eq := (natEqFn id1 id2); (mmbCongG? eq a1 a2 rest)
  | (.cons (.coconv (.var _ _ _ _ _) _) _) => some ((M0RefRes.err M0ErrKind.cong))
  | (.cons (.coconv (.app _ _ _ _ _) (.var _ _ _ _ _)) _) => some ((M0RefRes.err M0ErrKind.cong))
  | .nil => some ((M0RefRes.err M0ErrKind.badStackSlot))
  | (.cons (.expr _) _) => some ((M0RefRes.err M0ErrKind.badStackSlot))
  | (.cons (.proof _ _) _) => some ((M0RefRes.err M0ErrKind.badStackSlot))
  | (.cons (.conv _ _) _) => some ((M0RefRes.err M0ErrKind.badStackSlot))

def mmbCopyArgsUheapFn : M0MbExprList → M0Table → MM0Nat → M0Table
  | .nil, uh, _ => uh
  | (.cons e rest), uh, i => let uh2 := (tblSetFn uh i (M0Cell.uheap (M0UHeapEntry.arg e))); let i2 := (natIncFn i); let r := (mmbCopyArgsUheapFn rest uh2 i2); r

def mmbCopyHeapUheapFn (hp uh : M0Table) (i n : MM0Nat) : M0Table :=
  match hlt : natLtFn i n with
  | .f => uh
  | .t =>
    have : natRank n - natRank (natIncFn i) < natRank n - natRank i := by
      have h1 := (natLtFn_eq_t_iff_rank i n).mp hlt
      have h2 := natRank_natIncFn_gt i
      omega
    match tblGetFn hp i with
    | .slot (.expr e) => mmbCopyHeapUheapFn hp (tblSetFn uh i (.uheap (.arg e))) (natIncFn i) n
    | .none | .uheap _ | .sortK _ | .term _ | .thmK _
    | .slot (.proof _ _) | .slot (.conv _ _) | .slot (.coconv _ _) => uh
termination_by natRank n - natRank i

def mmbCopyHeapUheapCFn : M0Cell → M0Table → M0Table → MM0Nat → MM0Nat → M0Table
  | .slot (.expr e), hp, uh, i, n =>
      mmbCopyHeapUheapFn hp (tblSetFn uh i (.uheap (.arg e))) (natIncFn i) n
  | .none, _, uh, _, _ => uh
  | .uheap _, _, uh, _, _ => uh
  | .sortK _, _, uh, _, _ => uh
  | .term _, _, uh, _, _ => uh
  | .thmK _, _, uh, _, _ => uh
  | .slot (.proof _ _), _, uh, _, _ => uh
  | .slot (.conv _ _), _, uh, _, _ => uh
  | .slot (.coconv _ _), _, uh, _, _ => uh

def mmbCopyHeapUheapGFn : MBool → M0Table → M0Table → MM0Nat → MM0Nat → M0Table
  | .f, _, uh, _, _ => uh
  | .t, hp, uh, i, n => mmbCopyHeapUheapCFn (tblGetFn hp i) hp uh i n

theorem mmbCopyHeapUheapFn_eq (hp uh : M0Table) (i n : MM0Nat) :
    mmbCopyHeapUheapFn hp uh i n = mmbCopyHeapUheapGFn (natLtFn i n) hp uh i n := by
  rw [mmbCopyHeapUheapFn]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; simp only [h, mmbCopyHeapUheapGFn]
    cases tblGetFn hp i with
    | slot s => cases s <;> rfl
    | none | uheap _ | sortK _ | term _ | thmK _ => rfl

def mmbCtxModeFn : M0MbCtx → M0Mode
  | (.mbctx (.mbenv _ m _) _ _ _) => m

def mmbCtxStFn : M0MbCtx → M0Table
  | (.mbctx (.mbenv (.thy st _ _ _) _ _) _ _ _) => st

def mmbCtxTtFn : M0MbCtx → M0Table
  | (.mbctx (.mbenv (.thy _ tt _ _) _ _) _ _ _) => tt

def mmbDefBeginRetGFn : MBool → MBool → M0MbState → M0StateRes
  | .t, .t, s => (M0StateRes.ok s)
  | .f, _, _ => (M0StateRes.err M0ErrKind.badRetType)
  | .t, .f, _ => (M0StateRes.err M0ErrKind.badRetType)

def mmbDefBeginRet? : M0StateRes → MM0Nat → M0MbTy → Option M0StateRes
  | (.err e), _, _ => some ((M0StateRes.err e))
  | (.ok _), _, (.mt .t _ _) => some ((M0StateRes.err M0ErrKind.badRetType))
  | (.ok (.mbs (.mbctx env nb hyps hl) na stk hp uh)), retSort, (.mt .f rs rd) => do let okSort := (natEqFn rs retSort); let okDep ← (dsBelow? rd nb); let r := (mmbDefBeginRetGFn okSort okDep (M0MbState.mbs (M0MbCtx.mbctx env nb hyps hl) na stk hp uh)); some (r)

def mmbLoadArgBoundStep (recP : M0Table → MM0Nat → MM0Nat → MM0Nat → M0Table → M0MbEnv → MM0Nat → Option M0StateRes) : M0Cell → MBool → MBool → MM0Nat → DepSet → M0Table → MM0Nat → MM0Nat → MM0Nat → M0Table → M0MbEnv → MM0Nat → Option M0StateRes
  | (.sortK (.sm _ .t _ _)), _, _, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.boundStrict))
  | (.sortK (.sm _ .f _ _)), .t, .t, sort_, deps, st, idx, na, nb, hp, env, nh => do let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.expr (M0MbExpr.var na idx MBool.t sort_ deps)))); let idx2 := (natIncFn idx); let na2 := (natIncFn na); let nb2 := (natIncFn nb); (recP st idx2 na2 nb2 hp2 env nh)
  | (.sortK (.sm _ .f _ _)), .f, _, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.dummyLimit))
  | (.sortK (.sm _ .f _ _)), .t, .f, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.badBinderDeps))
  | .none, _, _, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.badBinderSort))
  | (.slot _), _, _, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.badBinderSort))
  | (.uheap _), _, _, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.badBinderSort))
  | (.term _), _, _, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.badBinderSort))
  | (.thmK _), _, _, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.badBinderSort))

def mmbLoadArgRegStep (recP : M0Table → MM0Nat → MM0Nat → MM0Nat → M0Table → M0MbEnv → MM0Nat → Option M0StateRes) : MBool → MBool → MM0Nat → DepSet → M0Table → MM0Nat → MM0Nat → MM0Nat → M0Table → M0MbEnv → MM0Nat → Option M0StateRes
  | .t, .t, sort_, deps, st, idx, na, nb, hp, env, nh => do let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.expr (M0MbExpr.var na idx MBool.f sort_ deps)))); let idx2 := (natIncFn idx); let na2 := (natIncFn na); (recP st idx2 na2 nb hp2 env nh)
  | .f, _, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.badBinderSort))
  | .t, .f, _, _, _, _, _, _, _, _, _ => some ((M0StateRes.err M0ErrKind.badBinderDeps))

def mmbLoadArgs? : M0Table → M0MbTyList → MM0Nat → MM0Nat → MM0Nat → M0Table → M0MbEnv → MM0Nat → Option M0StateRes
  | _, .nil, _, na, nb, hp, env, nh => do let uh := tblEmptyFn; some ((M0StateRes.ok (M0MbState.mbs (M0MbCtx.mbctx env nb M0MbExprList.nil (M0MbHoles.mbh nh M0HoleRecList.nil)) na M0SlotList.nil hp uh)))
  | st, (.cons (.mt .t sort_ deps) rest), idx, na, nb, hp, env, nh => do let c := (tblGetFn st sort_); let okCap := (natLtFn nb (MM0Nat.b1 (MM0Nat.b1 (MM0Nat.b1 (MM0Nat.b0 (MM0Nat.b1 (MM0Nat.b1 MM0Nat.z))))))); let expDep ← (dsSingle? nb); let okDep := (dsEqFn deps expDep); (mmbLoadArgBoundStep (fun _a0 _a1 _a2 _a3 _a4 _a5 _a6 => mmbLoadArgs? _a0 rest _a1 _a2 _a3 _a4 _a5 _a6) c okCap okDep sort_ deps st idx na nb hp env nh)
  | st, (.cons (.mt .f sort_ deps) rest), idx, na, nb, hp, env, nh => do let c := (tblGetFn st sort_); let okSort := (mmbSortExistsFn c); let okDep ← (dsBelow? deps nb); (mmbLoadArgRegStep (fun _a0 _a1 _a2 _a3 _a4 _a5 _a6 => mmbLoadArgs? _a0 rest _a1 _a2 _a3 _a4 _a5 _a6) okSort okDep sort_ deps st idx na nb hp env nh)

def mmbLoadArgBound? (_x0 : M0Cell) (_x1 : MBool) (_x2 : MBool) (_x3 : MM0Nat) (_x4 : DepSet) (_x5 : M0MbTyList) (_x6 : M0Table) (_x7 : MM0Nat) (_x8 : MM0Nat) (_x9 : MM0Nat) (_x10 : M0Table) (_x11 : M0MbEnv) (_x12 : MM0Nat) : Option M0StateRes :=
  mmbLoadArgBoundStep (fun _a0 _a1 _a2 _a3 _a4 _a5 _a6 => mmbLoadArgs? _a0 _x5 _a1 _a2 _a3 _a4 _a5 _a6) _x0 _x1 _x2 _x3 _x4 _x6 _x7 _x8 _x9 _x10 _x11 _x12

def mmbLoadArgReg? (_x0 : MBool) (_x1 : MBool) (_x2 : MM0Nat) (_x3 : DepSet) (_x4 : M0MbTyList) (_x5 : M0Table) (_x6 : MM0Nat) (_x7 : MM0Nat) (_x8 : MM0Nat) (_x9 : M0Table) (_x10 : M0MbEnv) (_x11 : MM0Nat) : Option M0StateRes :=
  mmbLoadArgRegStep (fun _a0 _a1 _a2 _a3 _a4 _a5 _a6 => mmbLoadArgs? _a0 _x4 _a1 _a2 _a3 _a4 _a5 _a6) _x0 _x1 _x2 _x3 _x5 _x6 _x7 _x8 _x9 _x10 _x11

def mmbDefBegin? : M0Thy → M0Policy → MM0Nat → M0MbTyList → M0MbTy → Option M0StateRes
  | (.thy st tt kt ht), pol, retSort, argTys, retTy => do let hp0 := tblEmptyFn; let sr ← (mmbLoadArgs? st argTys MM0Nat.z MM0Nat.z MM0Nat.z hp0 (M0MbEnv.mbenv (M0Thy.thy st tt kt ht) M0Mode.defK pol) MM0Nat.z); (mmbDefBeginRet? sr retSort retTy)

def mmbStripBdlGStep (recP : DepSet → DepSet → DepSet) : MBool → DepSet → DepSet → DepSet → DepSet
  | .t, d, _, tDeps => let r := (recP d tDeps); r
  | .f, d, bd, tDeps => let d2 := (dsAndnotFn d bd); let r := (recP d2 tDeps); r

def mmbStripBdlFn : DepSet → DepSet → M0BoundDepList → DepSet
  | d, _, .nil => d
  | d, tDeps, (.cons (.bd bm bd) rest) => let miss := (dsDisjointFn tDeps bm); let r := (mmbStripBdlGStep (fun _a0 _a1 => mmbStripBdlFn _a0 _a1 rest) miss d bd tDeps); r

def mmbStripBdlGFn (_x0 : MBool) (_x1 : DepSet) (_x2 : DepSet) (_x3 : DepSet) (_x4 : M0BoundDepList) : DepSet :=
  mmbStripBdlGStep (fun _a0 _a1 => mmbStripBdlFn _a0 _a1 _x4) _x0 _x1 _x2 _x3

def mmbDefDepsBStep (recP : M0MbExprList → M0BoundDepList → MM0Nat → DepSet → DepSet → Option M0DepRes) : M0DepRes → M0MbExprList → M0BoundDepList → MM0Nat → DepSet → DepSet → Option M0DepRes
  | (.err e), _, _, _, _, _ => some ((M0DepRes.err e))
  | (.ok ad), aRest, bdl, nb, accum, retDeps => do let bm ← (dsSingle? nb); let nb2 := (natIncFn nb); (recP aRest (M0BoundDepList.cons (M0BoundDep.bd bm ad) bdl) nb2 accum retDeps)

def mmbDefDepsRStep (recP : M0MbExprList → M0BoundDepList → MM0Nat → DepSet → DepSet → Option M0DepRes) : M0DepRes → DepSet → M0MbExprList → M0BoundDepList → MM0Nat → DepSet → DepSet → Option M0DepRes
  | (.err e), _, _, _, _, _, _ => some ((M0DepRes.err e))
  | (.ok ad), tDeps, aRest, bdl, nb, accum, retDeps => do let d2 := (mmbStripBdlFn ad tDeps bdl); let acc2 := (dsOrFn accum d2); (recP aRest bdl nb acc2 retDeps)

def mmbDefDeps? : M0MbExprList → M0MbTyList → M0BoundDepList → MM0Nat → DepSet → DepSet → Option M0DepRes
  | .nil, .nil, bdl, _, accum, retDeps => do let out := (mmbAddRetBdlFn accum retDeps bdl); some ((M0DepRes.ok out))
  | (.cons a aRest), (.cons (.mt .t tSort _) tRest), bdl, nb, accum, retDeps => do let dr := (mmbChkArgDepFn a MBool.t tSort); (mmbDefDepsBStep (fun _a0 _a1 _a2 _a3 _a4 => mmbDefDeps? _a0 tRest _a1 _a2 _a3 _a4) dr aRest bdl nb accum retDeps)
  | (.cons a aRest), (.cons (.mt .f tSort tDeps) tRest), bdl, nb, accum, retDeps => do let dr := (mmbChkArgDepFn a MBool.f tSort); (mmbDefDepsRStep (fun _a0 _a1 _a2 _a3 _a4 => mmbDefDeps? _a0 tRest _a1 _a2 _a3 _a4) dr tDeps aRest bdl nb accum retDeps)
  | _, _, _, _, _, _ => none

def mmbDefDepsB? (_x0 : M0DepRes) (_x1 : M0MbExprList) (_x2 : M0MbTyList) (_x3 : M0BoundDepList) (_x4 : MM0Nat) (_x5 : DepSet) (_x6 : DepSet) : Option M0DepRes :=
  mmbDefDepsBStep (fun _a0 _a1 _a2 _a3 _a4 => mmbDefDeps? _a0 _x2 _a1 _a2 _a3 _a4) _x0 _x1 _x3 _x4 _x5 _x6

def mmbDefDepsR? (_x0 : M0DepRes) (_x1 : DepSet) (_x2 : M0MbExprList) (_x3 : M0MbTyList) (_x4 : M0BoundDepList) (_x5 : MM0Nat) (_x6 : DepSet) (_x7 : DepSet) : Option M0DepRes :=
  mmbDefDepsRStep (fun _a0 _a1 _a2 _a3 _a4 => mmbDefDeps? _a0 _x3 _a1 _a2 _a3 _a4) _x0 _x1 _x2 _x4 _x5 _x6 _x7

def mmbDefFinishUFn : M0UnifyRes → M0Thy → MM0Nat → M0MbTy → M0MbTyList → M0UCmdList → MBool → M0ThyRes
  | (.err e), _, _, _, _, _, _ => (M0ThyRes.err e)
  | (.ok _ _), (.thy st tt kt ht), nargs, retTy, argTys, ucmds, isLocal => let tt2 := (tblPutFn tt (M0Cell.term (M0TermEntry.entry nargs MBool.t retTy argTys ucmds isLocal))); (M0ThyRes.ok (M0Thy.thy st tt2 kt ht))

def mmbUAppArgsGFn : MBool → M0MbExprList → M0OptArgs
  | .f, _ => M0OptArgs.err
  | .t, args => (M0OptArgs.ok args)

def mmbUAppArgsFn : M0MbExpr → MM0Nat → M0OptArgs
  | (.var _ _ _ _ _), _ => M0OptArgs.err
  | (.app _ id _ _ args), tid => let eq := (natEqFn id tid); let r := (mmbUAppArgsGFn eq args); r

def mmbUAppSaveGFn : M0OptArgs → M0MbExpr → M0Table → MM0Nat → M0UAppSave
  | .err, _, _, _ => M0UAppSave.err
  | (.ok args), e, uh, uhp => let uh2 := (tblSetFn uh uhp (M0Cell.uheap (M0UHeapEntry.saved e))); let uhp2 := (natIncFn uhp); (M0UAppSave.ok args uh2 uhp2)

def mmbUAppSaveFn : M0MbExpr → MM0Nat → M0Table → MM0Nat → M0UAppSave
  | e, tid, uh, uhp => let oa := (mmbUAppArgsFn e tid); let r := (mmbUAppSaveGFn oa e uh uhp); r

def mmbUDummyChk2Fn : MBool → MBool → M0BoolRes
  | .f, _ => (M0BoolRes.err M0ErrKind.uDummy)
  | .t, .f => (M0BoolRes.err M0ErrKind.uDummyDv)
  | .t, .t => M0BoolRes.ok

def mmbUDummyChkFn : MM0Nat → M0MbExpr → M0Table → MM0Nat → M0BoolRes
  | _, (.app _ _ _ _ _), _, _ => (M0BoolRes.err M0ErrKind.uDummy)
  | _, (.var _ _ .f _ _), _, _ => (M0BoolRes.err M0ErrKind.uDummy)
  | s, (.var _ _ .t so ds), uh, uhp => let okSort := (natEqFn so s); let okDv := (mmbUheapDisjFn uh MM0Nat.z uhp ds); let r := (mmbUDummyChk2Fn okSort okDv); r

def mmbUDummyPutFn : M0BoolRes → M0MbExpr → M0Table → MM0Nat → M0UDummyRes
  | (.err err), _, _, _ => (M0UDummyRes.err err)
  | .ok, e, uh, uhp => let uh2 := (tblSetFn uh uhp (M0Cell.uheap (M0UHeapEntry.arg e))); let uhp2 := (natIncFn uhp); (M0UDummyRes.ok uh2 uhp2)

def mmbUEndFn : M0UEnv → M0MbExprList → M0Table → M0UnifyRes
  | (.uenv .defK stk hyps d), .nil, uh => (M0UnifyRes.ok uh (M0UEnv.uenv M0UMode.defK stk hyps d))
  | (.uenv .defK _ _ _), (.cons _ _), _ => (M0UnifyRes.err M0ErrKind.uUnfinished)
  | (.uenv .thmK stk hyps d), .nil, uh => (M0UnifyRes.ok uh (M0UEnv.uenv M0UMode.thmK stk hyps d))
  | (.uenv .thmK _ _ _), (.cons _ _), _ => (M0UnifyRes.err M0ErrKind.uUnfinished)
  | (.uenv .thmEnd stk .nil d), .nil, uh => (M0UnifyRes.ok uh (M0UEnv.uenv M0UMode.thmEnd stk M0MbExprList.nil d))
  | (.uenv .thmEnd _ (.cons _ _) _), _, _ => (M0UnifyRes.err M0ErrKind.uHypsLeft)
  | (.uenv .thmEnd _ .nil _), (.cons _ _), _ => (M0UnifyRes.err M0ErrKind.uUnfinished)

def mmbURefEqFn : MBool → M0URefRes
  | .t => M0URefRes.ok
  | .f => M0URefRes.mismatch

def mmbURefChkFn : MBool → M0Cell → M0MbExpr → M0URefRes
  | .f, _, _ => M0URefRes.badRef
  | .t, (.uheap (.arg x)), e => let eq := (mbSameFn x e); let r := (mmbURefEqFn eq); r
  | .t, (.uheap (.saved x)), e => let eq := (mbSameFn x e); let r := (mmbURefEqFn eq); r
  | .t, .none, _ => M0URefRes.badRef
  | .t, (.slot _), _ => M0URefRes.badRef
  | .t, (.sortK _), _ => M0URefRes.badRef
  | .t, (.term _), _ => M0URefRes.badRef
  | .t, (.thmK _), _ => M0URefRes.badRef

def mmbUDummyContStep (recP : M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes) : M0UDummyRes → M0MbExprList → M0UEnv → M0UnifyRes
  | (.err err), _, _ => (M0UnifyRes.err err)
  | (.ok uh2 uhp2), uRest, ue => let r := (recP uRest uh2 uhp2 ue); r

def mmbUDummyStep (recP : M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes) : M0UEnv → MM0Nat → M0MbExprList → M0Table → MM0Nat → M0UnifyRes
  | (.uenv .thmK _ _ _), _, _, _, _ => (M0UnifyRes.err M0ErrKind.uDummyThm)
  | (.uenv .thmEnd _ _ _), _, _, _, _ => (M0UnifyRes.err M0ErrKind.uDummyThm)
  | (.uenv .defK _ _ _), _, .nil, _, _ => (M0UnifyRes.err M0ErrKind.uDummy)
  | (.uenv .defK stk hyps d), s, (.cons e uRest), uh, uhp => let br := (mmbUDummyChkFn s e uh uhp); let udr := (mmbUDummyPutFn br e uh uhp); let r := (mmbUDummyContStep recP udr uRest (M0UEnv.uenv M0UMode.defK stk hyps d)); r

def mmbUHypStep (recP : M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes) : M0UEnv → M0MbExprList → M0Table → MM0Nat → M0UnifyRes
  | (.uenv .defK _ _ _), _, _, _ => (M0UnifyRes.err M0ErrKind.uHypDef)
  | (.uenv .thmK .nil _ _), _, _, _ => (M0UnifyRes.err M0ErrKind.badStackSlot)
  | (.uenv .thmK (.cons (.expr _) _) _ _), _, _, _ => (M0UnifyRes.err M0ErrKind.badStackSlot)
  | (.uenv .thmK (.cons (.conv _ _) _) _ _), _, _, _ => (M0UnifyRes.err M0ErrKind.badStackSlot)
  | (.uenv .thmK (.cons (.coconv _ _) _) _ _), _, _, _ => (M0UnifyRes.err M0ErrKind.badStackSlot)
  | (.uenv .thmK (.cons (.proof e hd) sRest) hyps d), ustk, uh, uhp => let d2 := (depsUnionFn d hd); let r := (recP (M0MbExprList.cons e ustk) uh uhp (M0UEnv.uenv M0UMode.thmK sRest hyps d2)); r
  | (.uenv .thmEnd _ _ _), (.cons _ _), _, _ => (M0UnifyRes.err M0ErrKind.uUnfinished)
  | (.uenv .thmEnd _ .nil _), .nil, _, _ => (M0UnifyRes.err M0ErrKind.uHypUnderflow)
  | (.uenv .thmEnd stk (.cons h hRest) d), .nil, uh, uhp => let r := (recP (M0MbExprList.cons h M0MbExprList.nil) uh uhp (M0UEnv.uenv M0UMode.thmEnd stk hRest d)); r

def mmbURefNextStep (recP : M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes) : M0URefRes → M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes
  | .badRef, _, _, _, _ => (M0UnifyRes.err M0ErrKind.badRef)
  | .mismatch, _, _, _, _ => (M0UnifyRes.err M0ErrKind.uRef)
  | .ok, uRest, uh, uhp, ue => let r := (recP uRest uh uhp ue); r

def mmbUTermOkStep (recP : M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes) : MBool → M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes
  | .f, _, _, _, _ => (M0UnifyRes.err M0ErrKind.uTerm)
  | .t, ustk2, uh, uhp, ue => let r := (recP ustk2 uh uhp ue); r

def mmbUTermsaveContStep (recP : M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes) : M0UAppSave → M0MbExprList → M0UEnv → M0UnifyRes
  | .err, _, _ => (M0UnifyRes.err M0ErrKind.uTerm)
  | (.ok args uh2 uhp2), uRest, ue => let ustk2 := (mbePushArgsFn args uRest); let r := (recP ustk2 uh2 uhp2 ue); r

def mmbRunUnifyFn : M0UCmdList → M0MbExprList → M0Table → MM0Nat → M0UEnv → M0UnifyRes
  | .nil, ustk, uh, _, ue => let r := (mmbUEndFn ue ustk uh); r
  | (.cons .bad _), _, _, _, _ => (M0UnifyRes.err M0ErrKind.badOpcode)
  | (.cons .err _), _, _, _, _ => (M0UnifyRes.err M0ErrKind.truncStream)
  | (.cons (.ref _) _), .nil, _, _, _ => (M0UnifyRes.err M0ErrKind.uRef)
  | (.cons (.ref idx) cRest), (.cons e uRest), uh, uhp, ue => let okIdx := (natLtFn idx uhp); let c := (tblGetFn uh idx); let ur := (mmbURefChkFn okIdx c e); let r := (mmbURefNextStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn cRest _a0 _a1 _a2 _a3) ur uRest uh uhp ue); r
  | (.cons (.term _) _), .nil, _, _, _ => (M0UnifyRes.err M0ErrKind.uTerm)
  | (.cons (.term _) _), (.cons (.var _ _ _ _ _) _), _, _, _ => (M0UnifyRes.err M0ErrKind.uTerm)
  | (.cons (.term tid) cRest), (.cons (.app _ id _ _ args) uRest), uh, uhp, ue => let eq := (natEqFn id tid); let ustk2 := (mbePushArgsFn args uRest); let r := (mmbUTermOkStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn cRest _a0 _a1 _a2 _a3) eq ustk2 uh uhp ue); r
  | (.cons (.termSave _) _), .nil, _, _, _ => (M0UnifyRes.err M0ErrKind.uTerm)
  | (.cons (.termSave tid) cRest), (.cons e uRest), uh, uhp, ue => let uas := (mmbUAppSaveFn e tid uh uhp); let r := (mmbUTermsaveContStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn cRest _a0 _a1 _a2 _a3) uas uRest ue); r
  | (.cons (.dummy s) cRest), ustk, uh, uhp, ue => let r := (mmbUDummyStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn cRest _a0 _a1 _a2 _a3) ue s ustk uh uhp); r
  | (.cons .hyp cRest), ustk, uh, uhp, ue => let r := (mmbUHypStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn cRest _a0 _a1 _a2 _a3) ue ustk uh uhp); r

def mmbUDummyContFn (_x0 : M0UDummyRes) (_x1 : M0UCmdList) (_x2 : M0MbExprList) (_x3 : M0UEnv) : M0UnifyRes :=
  mmbUDummyContStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn _x1 _a0 _a1 _a2 _a3) _x0 _x2 _x3

def mmbUDummyFn (_x0 : M0UEnv) (_x1 : MM0Nat) (_x2 : M0UCmdList) (_x3 : M0MbExprList) (_x4 : M0Table) (_x5 : MM0Nat) : M0UnifyRes :=
  mmbUDummyStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn _x2 _a0 _a1 _a2 _a3) _x0 _x1 _x3 _x4 _x5

def mmbUHypFn (_x0 : M0UEnv) (_x1 : M0UCmdList) (_x2 : M0MbExprList) (_x3 : M0Table) (_x4 : MM0Nat) : M0UnifyRes :=
  mmbUHypStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn _x1 _a0 _a1 _a2 _a3) _x0 _x2 _x3 _x4

def mmbURefNextFn (_x0 : M0URefRes) (_x1 : M0UCmdList) (_x2 : M0MbExprList) (_x3 : M0Table) (_x4 : MM0Nat) (_x5 : M0UEnv) : M0UnifyRes :=
  mmbURefNextStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn _x1 _a0 _a1 _a2 _a3) _x0 _x2 _x3 _x4 _x5

def mmbUTermOkFn (_x0 : MBool) (_x1 : M0UCmdList) (_x2 : M0MbExprList) (_x3 : M0Table) (_x4 : MM0Nat) (_x5 : M0UEnv) : M0UnifyRes :=
  mmbUTermOkStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn _x1 _a0 _a1 _a2 _a3) _x0 _x2 _x3 _x4 _x5

def mmbUTermsaveContFn (_x0 : M0UAppSave) (_x1 : M0UCmdList) (_x2 : M0MbExprList) (_x3 : M0UEnv) : M0UnifyRes :=
  mmbUTermsaveContStep (fun _a0 _a1 _a2 _a3 => mmbRunUnifyFn _x1 _a0 _a1 _a2 _a3) _x0 _x2 _x3

def mmbDefFinishValFn : MBool → MBool → M0MbExpr → M0MbState → MBool → M0MbTyList → M0MbTy → M0UCmdList → M0ThyRes
  | .f, _, _, _, _, _, _, _ => (M0ThyRes.err M0ErrKind.typeMismatch)
  | .t, .f, _, _, _, _, _, _ => (M0ThyRes.err M0ErrKind.unaccountedDeps)
  | .t, .t, val, (.mbs (.mbctx (.mbenv t _ _) _ hyps _) _ stk hp uh), isLocal, argTys, retTy, ucmds => let nargs := (mtsLenFn argTys); let uh2 := (mmbCopyHeapUheapFn hp uh MM0Nat.z nargs); let ur := (mmbRunUnifyFn ucmds (M0MbExprList.cons val M0MbExprList.nil) uh2 nargs (M0UEnv.uenv M0UMode.defK stk hyps (Deps.mk IdSet.nil IdSet.nil))); let res := (mmbDefFinishUFn ur t nargs retTy argTys ucmds isLocal); res

def mmbDefFinishOffFn : MBool → M0MbState → MBool → M0MbTyList → M0MbTy → M0UCmdList → M0ThyRes
  | .f, _, _, _, _, _ => (M0ThyRes.err M0ErrKind.nextStmt)
  | .t, (.mbs _ _ .nil _ _), _, _, _, _ => (M0ThyRes.err M0ErrKind.stackNotOne)
  | .t, (.mbs _ _ (.cons _ (.cons _ _)) _ _), _, _, _, _ => (M0ThyRes.err M0ErrKind.stackNotOne)
  | .t, (.mbs _ _ (.cons (.proof _ _) .nil) _ _), _, _, _, _ => (M0ThyRes.err M0ErrKind.badStackSlot)
  | .t, (.mbs _ _ (.cons (.conv _ _) .nil) _ _), _, _, _, _ => (M0ThyRes.err M0ErrKind.badStackSlot)
  | .t, (.mbs _ _ (.cons (.coconv _ _) .nil) _ _), _, _, _, _ => (M0ThyRes.err M0ErrKind.badStackSlot)
  | .t, (.mbs ctx na (.cons (.expr val) .nil) hp uh), isLocal, argTys, (.mt rb rs retDeps), ucmds => let vb := (mbBoundFn val); let vs := (mbSortFn val); let vd := (mbDepsFn val); let okCompat := (mbSortsCompatFn vb vs rb rs); let okDeps := (dsSubsetFn vd retDeps); let res := (mmbDefFinishValFn okCompat okDeps val (M0MbState.mbs ctx na M0SlotList.nil hp uh) isLocal argTys (M0MbTy.mt rb rs retDeps) ucmds); res

def mmbDefFinishFn : M0MbState → MM0Nat → MM0Nat → MBool → MM0Nat → M0MbTyList → M0MbTy → M0UCmdList → M0ThyRes
  | s, endOff, nextOff, isLocal, _, argTys, retTy, ucmds => let okOff := (natEqFn endOff nextOff); let r := (mmbDefFinishOffFn okOff s isLocal argTys retTy ucmds); r

def mmbPushSaveDummyFn : M0MbExpr → M0MbState → M0StateRes
  | e, (.mbs ctx na stk hp uh) => let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.expr e))); (M0StateRes.ok (M0MbState.mbs ctx na (M0SlotList.cons (M0MbSlot.expr e) stk) hp2 uh))

def mmbDoDummyG? : M0Cell → MBool → MM0Nat → M0MbState → Option M0StateRes
  | (.sortK (.sm _ .t _ _)), _, _, _ => some ((M0StateRes.err M0ErrKind.dummyStrict))
  | (.sortK (.sm _ .f _ .t)), _, _, _ => some ((M0StateRes.err M0ErrKind.dummyFree))
  | (.sortK (.sm _ .f _ .f)), .f, _, _ => some ((M0StateRes.err M0ErrKind.dummyLimit))
  | (.sortK (.sm _ .f _ .f)), .t, sort_, (.mbs (.mbctx env nb hyps hl) na stk hp uh) => do let idx := (tblNextFn hp); let dep ← (dsSingle? nb); let na2 := (natIncFn na); let nb2 := (natIncFn nb); let r := (mmbPushSaveDummyFn (M0MbExpr.var na idx MBool.t sort_ dep) (M0MbState.mbs (M0MbCtx.mbctx env nb2 hyps hl) na2 stk hp uh)); some (r)
  | .none, _, _, _ => some ((M0StateRes.err M0ErrKind.badDummySort))
  | (.slot _), _, _, _ => some ((M0StateRes.err M0ErrKind.badDummySort))
  | (.uheap _), _, _, _ => some ((M0StateRes.err M0ErrKind.badDummySort))
  | (.term _), _, _, _ => some ((M0StateRes.err M0ErrKind.badDummySort))
  | (.thmK _), _, _, _ => some ((M0StateRes.err M0ErrKind.badDummySort))

def mmbDoDummy? : MM0Nat → M0SlotList → M0Table → MM0Nat → M0Table → M0MbCtx → Option M0StateRes
  | sort_, stk, hp, na, uh, (.mbctx (.mbenv (.thy st tt kt ht) m p) nb hyps hl) => do let c := (tblGetFn st sort_); let okCap := (natLtFn nb (MM0Nat.b1 (MM0Nat.b1 (MM0Nat.b1 (MM0Nat.b0 (MM0Nat.b1 (MM0Nat.b1 MM0Nat.z))))))); (mmbDoDummyG? c okCap sort_ (M0MbState.mbs (M0MbCtx.mbctx (M0MbEnv.mbenv (M0Thy.thy st tt kt ht) m p) nb hyps hl) na stk hp uh))

def mmbDoHypGFn : MBool → M0MbExpr → M0MbState → M0StateRes
  | .f, _, _ => (M0StateRes.err M0ErrKind.notProvable)
  | .t, e, (.mbs (.mbctx env nb hyps hl) na rest hp uh) => let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.proof e (Deps.mk IdSet.nil IdSet.nil)))); (M0StateRes.ok (M0MbState.mbs (M0MbCtx.mbctx env nb (M0MbExprList.cons e hyps) hl) na rest hp2 uh))

def mmbDoHypFn : M0SlotList → M0Table → MM0Nat → M0Table → M0MbCtx → M0StateRes
  | _, _, _, _, (.mbctx (.mbenv _ .defK _) _ _ _) => (M0StateRes.err M0ErrKind.defOpcode)
  | .nil, _, _, _, (.mbctx (.mbenv _ .thmK _) _ _ _) => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.proof _ _) _), _, _, _, (.mbctx (.mbenv _ .thmK _) _ _ _) => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.conv _ _) _), _, _, _, (.mbctx (.mbenv _ .thmK _) _ _ _) => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.coconv _ _) _), _, _, _, (.mbctx (.mbenv _ .thmK _) _ _ _) => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.expr e) rest), hp, na, uh, (.mbctx (.mbenv (.thy st tt kt ht) .thmK p) nb hyps hl) => let es := (mbSortFn e); let c := (tblGetFn st es); let okProv := (mmbSortProvableFn c); let r := (mmbDoHypGFn okProv e (M0MbState.mbs (M0MbCtx.mbctx (M0MbEnv.mbenv (M0Thy.thy st tt kt ht) M0Mode.thmK p) nb hyps hl) na rest hp uh)); r

def mmbDoSorryGFn : MBool → M0MbExpr → M0MbState → M0StateRes
  | .f, _, _ => (M0StateRes.err M0ErrKind.notProvable)
  | .t, e, (.mbs (.mbctx env nb hyps (.mbh nh hrs)) na rest hp uh) => let hSet := (nsSingle nh); let nh2 := (natIncFn nh); (M0StateRes.ok (M0MbState.mbs (M0MbCtx.mbctx env nb hyps (M0MbHoles.mbh nh2 (M0HoleRecList.cons (M0HoleRec.hrec nh e hyps) hrs))) na (M0SlotList.cons (M0MbSlot.proof e (Deps.mk IdSet.nil hSet)) rest) hp uh))

def mmbDoSorryFn : M0SlotList → M0Table → MM0Nat → M0Table → M0MbCtx → M0StateRes
  | _, _, _, _, (.mbctx (.mbenv _ _ .strict) _ _ _) => (M0StateRes.err M0ErrKind.sorryK)
  | _, _, _, _, (.mbctx (.mbenv _ .defK .holes) _ _ _) => (M0StateRes.err M0ErrKind.sorryK)
  | .nil, _, _, _, (.mbctx (.mbenv _ .thmK .holes) _ _ _) => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.proof _ _) _), _, _, _, (.mbctx (.mbenv _ .thmK .holes) _ _ _) => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.conv _ _) _), _, _, _, (.mbctx (.mbenv _ .thmK .holes) _ _ _) => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.coconv _ _) _), _, _, _, (.mbctx (.mbenv _ .thmK .holes) _ _ _) => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.expr e) rest), hp, na, uh, (.mbctx (.mbenv (.thy st tt kt ht) .thmK .holes) nb hyps hl) => let es := (mbSortFn e); let c := (tblGetFn st es); let okProv := (mmbSortProvableFn c); let r := (mmbDoSorryGFn okProv e (M0MbState.mbs (M0MbCtx.mbctx (M0MbEnv.mbenv (M0Thy.thy st tt kt ht) M0Mode.thmK M0Policy.holes) nb hyps hl) na rest hp uh)); r

def mmbDoUnfoldUFn : M0UnifyRes → M0MbExpr → M0MbExpr → M0SlotList → M0MbState → M0StateRes
  | (.err err), _, _, _, _ => (M0StateRes.err err)
  | (.ok uh3 _), e, e2, rest, (.mbs ctx na _ hp _) => (M0StateRes.ok (M0MbState.mbs ctx na (M0SlotList.cons (M0MbSlot.coconv e e2) rest) hp uh3))

def mmbDoUnfoldTeFn : M0Cell → M0MbExprList → M0MbExpr → M0MbExpr → M0SlotList → M0MbState → M0StateRes
  | (.term (.entry _ .f _ _ _ _)), _, _, _, _, _ => (M0StateRes.err M0ErrKind.notDef)
  | (.term .absent), _, _, _, _, _ => (M0StateRes.err M0ErrKind.notDef)
  | (.term (.sem _ _ _ _ _)), _, _, _, _, _ => (M0StateRes.err M0ErrKind.notDef)
  | (.term (.entry nargs .t _ _ ucs _)), args, e, e2, rest, (.mbs (.mbctx env nb hyps hl) na stk0 hp uh) => let uh2 := (mmbCopyArgsUheapFn args uh MM0Nat.z); let ur := (mmbRunUnifyFn ucs (M0MbExprList.cons e M0MbExprList.nil) uh2 nargs (M0UEnv.uenv M0UMode.defK rest hyps (Deps.mk IdSet.nil IdSet.nil))); let r := (mmbDoUnfoldUFn ur e e2 rest (M0MbState.mbs (M0MbCtx.mbctx env nb hyps hl) na stk0 hp uh2)); r
  | .none, _, _, _, _, _ => (M0StateRes.err M0ErrKind.notDef)
  | (.slot _), _, _, _, _, _ => (M0StateRes.err M0ErrKind.notDef)
  | (.uheap _), _, _, _, _, _ => (M0StateRes.err M0ErrKind.notDef)
  | (.sortK _), _, _, _, _, _ => (M0StateRes.err M0ErrKind.notDef)
  | (.thmK _), _, _, _, _, _ => (M0StateRes.err M0ErrKind.notDef)

def mmbDoUnfoldAppFn : M0MbExpr → M0MbExpr → M0MbExpr → M0SlotList → M0MbState → M0StateRes
  | _, (.var _ _ _ _ _), _, _, _ => (M0StateRes.err M0ErrKind.notDef)
  | e, (.app _ tid _ _ args), e2, rest, (.mbs ctx na stk0 hp uh) => let tt := (mmbCtxTtFn ctx); let c := (tblGetFn tt tid); let r := (mmbDoUnfoldTeFn c args e e2 rest (M0MbState.mbs ctx na stk0 hp uh)); r

def mmbDoUnfoldFn : M0SlotList → M0Table → MM0Nat → M0Table → M0MbCtx → M0StateRes
  | (.cons (.expr e) (.cons (.coconv e1 e2) rest)), hp, na, uh, ctx => let r := (mmbDoUnfoldAppFn e e1 e2 rest (M0MbState.mbs ctx na rest hp uh)); r
  | .nil, _, _, _, _ => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.proof _ _) _), _, _, _, _ => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.conv _ _) _), _, _, _, _ => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.coconv _ _) _), _, _, _, _ => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.expr _) .nil), _, _, _, _ => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.expr _) (.cons (.expr _) _)), _, _, _, _ => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.expr _) (.cons (.proof _ _) _)), _, _, _, _ => (M0StateRes.err M0ErrKind.badStackSlot)
  | (.cons (.expr _) (.cons (.conv _ _) _)), _, _, _, _ => (M0StateRes.err M0ErrKind.badStackSlot)

def mmbFinishFileGFn : MBool → MBool → MBool → M0BoolRes
  | .t, .t, .t => M0BoolRes.ok
  | .f, _, _ => (M0BoolRes.err M0ErrKind.missingSorts)
  | .t, .f, _ => (M0BoolRes.err M0ErrKind.missingTerms)
  | .t, .t, .f => (M0BoolRes.err M0ErrKind.missingThms)

def mmbFinishFileFn : M0Thy → MM0Nat → MM0Nat → MM0Nat → M0BoolRes
  | (.thy st tt kt _), numSorts, numTerms, numThms => let ns := (tblNextFn st); let nt := (tblNextFn tt); let nk := (tblNextFn kt); let okS := (natEqFn ns numSorts); let okT := (natEqFn nt numTerms); let okK := (natEqFn nk numThms); let r := (mmbFinishFileGFn okS okT okK); r

def mmbPopExprsGo? : MM0Nat → M0SlotList → M0MbExprList → Option M0PopRes
  | .z, stk, acc => some ((M0PopRes.ok acc stk))
  | (.b0 _), .nil, _ => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b1 _), .nil, _ => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 _), (.cons (.proof _ _) _), _ => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b1 _), (.cons (.proof _ _) _), _ => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 _), (.cons (.conv _ _) _), _ => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b1 _), (.cons (.conv _ _) _), _ => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 _), (.cons (.coconv _ _) _), _ => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b1 _), (.cons (.coconv _ _) _), _ => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 n), (.cons (.expr e) rest), acc => do let n2 ← (natPred? (MM0Nat.b0 n)); (mmbPopExprsGo? n2 rest (M0MbExprList.cons e acc))
  | (.b1 n), (.cons (.expr e) rest), acc => do let n2 ← (natPred? (MM0Nat.b1 n)); (mmbPopExprsGo? n2 rest (M0MbExprList.cons e acc))

def mmbPopExprs? : MM0Nat → M0SlotList → Option M0PopRes
  | .z, stk => some ((M0PopRes.ok M0MbExprList.nil stk))
  | (.b1 .z), (.cons (.expr e0) rest) => some ((M0PopRes.ok (M0MbExprList.cons e0 M0MbExprList.nil) rest))
  | (.b1 .z), .nil => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b1 .z), (.cons (.proof _ _) _) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b1 .z), (.cons (.conv _ _) _) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b1 .z), (.cons (.coconv _ _) _) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.cons (.expr e1) (.cons (.expr e0) rest)) => some ((M0PopRes.ok (M0MbExprList.cons e0 (M0MbExprList.cons e1 M0MbExprList.nil)) rest))
  | (.b0 (.b1 .z)), .nil => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.cons (.proof _ _) _) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.cons (.conv _ _) _) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.cons (.coconv _ _) _) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.cons (.expr _) .nil) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.cons (.expr _) (.cons (.proof _ _) _)) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.cons (.expr _) (.cons (.conv _ _) _)) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.cons (.expr _) (.cons (.coconv _ _) _)) => some ((M0PopRes.err M0ErrKind.badStackSlot))
  | (.b0 .z), stk => some ((M0PopRes.ok M0MbExprList.nil stk))
  | (.b0 (.b0 k)), stk => (mmbPopExprsGo? (MM0Nat.b0 (MM0Nat.b0 k)) stk M0MbExprList.nil)
  | (.b0 (.b1 (.b0 k))), stk => (mmbPopExprsGo? (MM0Nat.b0 (MM0Nat.b1 (MM0Nat.b0 k))) stk M0MbExprList.nil)
  | (.b0 (.b1 (.b1 k))), stk => (mmbPopExprsGo? (MM0Nat.b0 (MM0Nat.b1 (MM0Nat.b1 k))) stk M0MbExprList.nil)
  | (.b1 (.b0 k)), stk => (mmbPopExprsGo? (MM0Nat.b1 (MM0Nat.b0 k)) stk M0MbExprList.nil)
  | (.b1 (.b1 k)), stk => (mmbPopExprsGo? (MM0Nat.b1 (MM0Nat.b1 k)) stk M0MbExprList.nil)

def mmbTeNargsFn : M0TermEntry → MM0Nat
  | .absent => MM0Nat.z
  | (.entry nargs _ _ _ _ _) => nargs
  | (.sem args _ _ _ _) => let n := (sbsLenFn args); n

def mmbTermBld3Fn : M0DepRes → MM0Nat → M0MbExprList → M0SlotList → MM0Nat → M0MbTy → M0BuildRes
  | (.err e), _, _, _, _, _ => (M0BuildRes.err e)
  | (.ok deps), tid, args, stk, na, (.mt _ retSort _) => let na2 := (natIncFn na); (M0BuildRes.ok (M0MbExpr.app na tid retSort deps args) stk na2)

def mmbThmTermDepsGo2Step (recP : M0MbExprList → DepSet → Option M0DepRes) : M0DepRes → M0MbExprList → DepSet → Option M0DepRes
  | (.err e), _, _ => some ((M0DepRes.err e))
  | (.ok ad), aRest, accum => do let acc2 := (dsOrFn accum ad); (recP aRest acc2)

def mmbThmTermDepsGo? : M0MbExprList → M0MbTyList → DepSet → Option M0DepRes
  | .nil, .nil, accum => some ((M0DepRes.ok accum))
  | (.cons a aRest), (.cons (.mt tb ts _) tRest), accum => do let dr := (mmbChkArgDepFn a tb ts); (mmbThmTermDepsGo2Step (fun _a0 _a1 => mmbThmTermDepsGo? _a0 tRest _a1) dr aRest accum)
  | _, _, _ => none

def mmbThmTermDepsGo2? (_x0 : M0DepRes) (_x1 : M0MbExprList) (_x2 : M0MbTyList) (_x3 : DepSet) : Option M0DepRes :=
  mmbThmTermDepsGo2Step (fun _a0 _a1 => mmbThmTermDepsGo? _a0 _x2 _a1) _x0 _x1 _x3

def mmbThmTermDeps1? : M0DepRes → M0MbExprList → M0MbTyList → Option M0DepRes
  | (.err e), _, _ => some ((M0DepRes.err e))
  | (.ok ad), .nil, .nil => some ((M0DepRes.ok ad))
  | (.ok ad), (.cons a2 aRest), (.cons (.mt tb2 ts2 _) tRest) => do let dr2 := (mmbChkArgDepFn a2 tb2 ts2); (mmbThmTermDepsGo2? dr2 aRest tRest ad)
  | _, _, _ => none

def mmbThmTermDeps? : M0MbExprList → M0MbTyList → Option M0DepRes
  | .nil, .nil => some ((M0DepRes.ok DepSet.z))
  | (.cons a aRest), (.cons (.mt tb ts _) tRest) => do let dr := (mmbChkArgDepFn a tb ts); (mmbThmTermDeps1? dr aRest tRest)
  | _, _ => none

def mmbTermDeps? : M0Mode → M0MbExprList → M0MbTyList → M0MbTy → Option M0DepRes
  | .thmK, args, argTys, _ => (mmbThmTermDeps? args argTys)
  | .defK, args, argTys, (.mt _ _ retDeps) => (mmbDefDeps? args argTys M0BoundDepList.nil MM0Nat.z DepSet.z retDeps)

def mmbTermBld2? : M0PopRes → MM0Nat → MM0Nat → M0Mode → M0TermEntry → Option M0BuildRes
  | (.err e), _, _, _, _ => some ((M0BuildRes.err e))
  | (.ok args stk2), tid, na, m, (.entry _ _ retTy argTys _ _) => do let dr ← (mmbTermDeps? m args argTys retTy); let r := (mmbTermBld3Fn dr tid args stk2 na retTy); some (r)
  | (.ok _ _), _, _, _, .absent => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.ok _ _), _, _, _, (.sem _ _ _ _ _) => some ((M0BuildRes.err M0ErrKind.termOob))

def mmbTermThm1Fn : M0DepRes → MM0Nat → M0MbExpr → M0SlotList → MM0Nat → MM0Nat → M0BuildRes
  | (.err e), _, _, _, _, _ => (M0BuildRes.err e)
  | (.ok deps), tid, e0, stk, na, retSort => let na2 := (natIncFn na); (M0BuildRes.ok (M0MbExpr.app na tid retSort deps (M0MbExprList.cons e0 M0MbExprList.nil)) stk na2)

def mmbTermThm2Fn : M0DepRes → MM0Nat → M0MbExprList → M0SlotList → MM0Nat → MM0Nat → M0BuildRes
  | (.err e), _, _, _, _, _ => (M0BuildRes.err e)
  | (.ok deps), tid, args, stk, na, retSort => let na2 := (natIncFn na); (M0BuildRes.ok (M0MbExpr.app na tid retSort deps args) stk na2)

def mmbTermBuildThm? : MM0Nat → M0TermEntry → MM0Nat → M0SlotList → MM0Nat → Option M0BuildRes
  | .z, (.entry _ _ (.mt _ retSort _) _ _ _), tid, stk, na => do let na2 := (natIncFn na); some ((M0BuildRes.ok (M0MbExpr.app na tid retSort DepSet.z M0MbExprList.nil) stk na2))
  | .z, .absent, _, _, _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | .z, (.sem _ _ _ _ _), _, _, _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.b1 .z), (.entry _ _ (.mt _ retSort _) (.cons (.mt tb0 ts0 _) _) _ _), tid, (.cons (.expr e0) sRest), na => do let dr := (mmbChkArgDepFn e0 tb0 ts0); let r := (mmbTermThm1Fn dr tid e0 sRest na retSort); some (r)
  | (.b1 .z), .absent, _, (.cons (.expr _) _), _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.b1 .z), (.sem _ _ _ _ _), _, (.cons (.expr _) _), _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.b1 .z), _, _, .nil, _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b1 .z), _, _, (.cons (.proof _ _) _), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b1 .z), _, _, (.cons (.conv _ _) _), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b1 .z), _, _, (.cons (.coconv _ _) _), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), (.entry _ _ (.mt _ retSort _) (.cons (.mt tb0 ts0 _) (.cons (.mt tb1 ts1 _) _)) _ _), tid, (.cons (.expr e1) (.cons (.expr e0) sRest)), na => do let dr := (mmbChk2argDepsFn e0 tb0 ts0 e1 tb1 ts1); let r := (mmbTermThm2Fn dr tid (M0MbExprList.cons e0 (M0MbExprList.cons e1 M0MbExprList.nil)) sRest na retSort); some (r)
  | (.b0 (.b1 .z)), .absent, _, (.cons (.expr _) (.cons (.expr _) _)), _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.b0 (.b1 .z)), (.sem _ _ _ _ _), _, (.cons (.expr _) (.cons (.expr _) _)), _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.b0 (.b1 .z)), _, _, .nil, _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), _, _, (.cons (.proof _ _) _), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), _, _, (.cons (.conv _ _) _), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), _, _, (.cons (.coconv _ _) _), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), _, _, (.cons (.expr _) .nil), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), _, _, (.cons (.expr _) (.cons (.proof _ _) _)), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), _, _, (.cons (.expr _) (.cons (.conv _ _) _)), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 (.b1 .z)), _, _, (.cons (.expr _) (.cons (.coconv _ _) _)), _ => some ((M0BuildRes.err M0ErrKind.badStackSlot))
  | (.b0 .z), te, tid, stk, na => do let pr ← (mmbPopExprs? MM0Nat.z stk); (mmbTermBld2? pr tid na M0Mode.thmK te)
  | (.b0 (.b0 k)), te, tid, stk, na => do let pr ← (mmbPopExprsGo? (MM0Nat.b0 (MM0Nat.b0 k)) stk M0MbExprList.nil); (mmbTermBld2? pr tid na M0Mode.thmK te)
  | (.b0 (.b1 (.b0 k))), te, tid, stk, na => do let pr ← (mmbPopExprsGo? (MM0Nat.b0 (MM0Nat.b1 (MM0Nat.b0 k))) stk M0MbExprList.nil); (mmbTermBld2? pr tid na M0Mode.thmK te)
  | (.b0 (.b1 (.b1 k))), te, tid, stk, na => do let pr ← (mmbPopExprsGo? (MM0Nat.b0 (MM0Nat.b1 (MM0Nat.b1 k))) stk M0MbExprList.nil); (mmbTermBld2? pr tid na M0Mode.thmK te)
  | (.b1 (.b0 k)), te, tid, stk, na => do let pr ← (mmbPopExprsGo? (MM0Nat.b1 (MM0Nat.b0 k)) stk M0MbExprList.nil); (mmbTermBld2? pr tid na M0Mode.thmK te)
  | (.b1 (.b1 k)), te, tid, stk, na => do let pr ← (mmbPopExprsGo? (MM0Nat.b1 (MM0Nat.b1 k)) stk M0MbExprList.nil); (mmbTermBld2? pr tid na M0Mode.thmK te)
  | _, _, _, _, _ => none

def mmbTermBuildM? : M0Mode → M0TermEntry → MM0Nat → M0SlotList → MM0Nat → Option M0BuildRes
  | .thmK, te, tid, stk, na => do let nargs := (mmbTeNargsFn te); (mmbTermBuildThm? nargs te tid stk na)
  | .defK, te, tid, stk, na => do let nargs := (mmbTeNargsFn te); let pr ← (mmbPopExprs? nargs stk); (mmbTermBld2? pr tid na M0Mode.defK te)

def mmbTermBuild? : M0Cell → MM0Nat → M0SlotList → MM0Nat → M0MbCtx → Option M0BuildRes
  | (.term te), tid, stk, na, ctx => do let m := (mmbCtxModeFn ctx); (mmbTermBuildM? m te tid stk na)
  | .none, _, _, _, _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.slot _), _, _, _, _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.uheap _), _, _, _, _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.sortK _), _, _, _, _ => some ((M0BuildRes.err M0ErrKind.termOob))
  | (.thmK _), _, _, _, _ => some ((M0BuildRes.err M0ErrKind.termOob))

def mmbTermStepNsFn : M0BuildRes → M0Table → M0Table → M0MbCtx → M0StepOut
  | (.err e), _, _, _ => (M0StepOut.err e)
  | (.ok e stk2 na2), hp, uh, ctx => (M0StepOut.ok (M0SlotList.cons (M0MbSlot.expr e) stk2) hp (M0PEnv.penv na2 uh ctx))

def mmbTermStepSvFn : M0BuildRes → M0Table → M0Table → M0MbCtx → M0StepOut
  | (.err e), _, _, _ => (M0StepOut.err e)
  | (.ok e stk2 na2), hp, uh, ctx => let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.expr e))); (M0StepOut.ok (M0SlotList.cons (M0MbSlot.expr e) stk2) hp2 (M0PEnv.penv na2 uh ctx))

def mmbKeNargsFn : M0ThmEntry → M0OptNat
  | .absent => M0OptNat.none
  | (.entry nargs _ _ _ _ _) => (M0OptNat.ok nargs)
  | (.sem args _ _ _ _ _) => let n := (sbsLenFn args); (M0OptNat.ok n)

def mmbThmRun4Fn : M0UnifyRes → M0MbExpr → M0ThmRunRes
  | (.err e), _ => (M0ThmRunRes.err e)
  | (.ok uh3 ue3), goal => (M0ThmRunRes.ok goal uh3 ue3)

def mmbThmRun3Fn : M0ThmArgsRes → M0MbExpr → M0SlotList → M0MbExprList → M0UCmdList → Deps → M0ThmRunRes
  | (.err e), _, _, _, _, _ => (M0ThmRunRes.err e)
  | (.ok uh2 uhp2), goal, stk, hyps, ucs, d => let ur := (mmbRunUnifyFn ucs (M0MbExprList.cons goal M0MbExprList.nil) uh2 uhp2 (M0UEnv.uenv M0UMode.thmK stk hyps d)); let r := (mmbThmRun4Fn ur goal); r

def mmbThmRun2? : M0PopRes → M0MbExpr → M0Table → M0MbExprList → M0ThmEntry → Option M0ThmRunRes
  | (.err e), _, _, _, _ => some ((M0ThmRunRes.err e))
  | (.ok _ _), _, _, _, .absent => some ((M0ThmRunRes.err M0ErrKind.thmOob))
  | (.ok _ _), _, _, _, (.sem _ _ _ _ _ _) => some ((M0ThmRunRes.err M0ErrKind.thmOob))
  | (.ok args stk2), goal, uh, hyps, (.entry _ argTys ucs _ d _) => do let tar ← (mmbCheckThmArgs? args argTys uh); let r := (mmbThmRun3Fn tar goal stk2 hyps ucs d); some (r)

def mmbThmRun1b? : M0OptNat → M0ThmEntry → M0SlotList → M0Table → M0MbExprList → Option M0ThmRunRes
  | .none, _, _, _, _ => some ((M0ThmRunRes.err M0ErrKind.thmOob))
  | (.ok _), _, .nil, _, _ => some ((M0ThmRunRes.err M0ErrKind.badStackSlot))
  | (.ok _), _, (.cons (.proof _ _) _), _, _ => some ((M0ThmRunRes.err M0ErrKind.badStackSlot))
  | (.ok _), _, (.cons (.conv _ _) _), _, _ => some ((M0ThmRunRes.err M0ErrKind.badStackSlot))
  | (.ok _), _, (.cons (.coconv _ _) _), _, _ => some ((M0ThmRunRes.err M0ErrKind.badStackSlot))
  | (.ok nargs), ke, (.cons (.expr goal) rest), uh, hyps => do let pr ← (mmbPopExprs? nargs rest); (mmbThmRun2? pr goal uh hyps ke)

def mmbThmRun1? : M0Cell → M0SlotList → M0Table → M0MbExprList → Option M0ThmRunRes
  | (.thmK ke), stk, uh, hyps => do let on := (mmbKeNargsFn ke); (mmbThmRun1b? on ke stk uh hyps)
  | .none, _, _, _ => some ((M0ThmRunRes.err M0ErrKind.thmOob))
  | (.slot _), _, _, _ => some ((M0ThmRunRes.err M0ErrKind.thmOob))
  | (.uheap _), _, _, _ => some ((M0ThmRunRes.err M0ErrKind.thmOob))
  | (.sortK _), _, _, _ => some ((M0ThmRunRes.err M0ErrKind.thmOob))
  | (.term _), _, _, _ => some ((M0ThmRunRes.err M0ErrKind.thmOob))

def mmbThmRun? : MM0Nat → M0SlotList → M0Table → M0MbCtx → Option M0ThmRunRes
  | _, _, _, (.mbctx (.mbenv _ .defK _) _ _ _) => some ((M0ThmRunRes.err M0ErrKind.defOpcode))
  | tid, stk, uh, (.mbctx (.mbenv (.thy _ _ kt _) .thmK _) _ hyps _) => do let c := (tblGetFn kt tid); (mmbThmRun1? c stk uh hyps)

def mmbThmStepNsFn : M0ThmRunRes → M0Table → MM0Nat → M0MbCtx → M0StepOut
  | (.err e), _, _, _ => (M0StepOut.err e)
  | (.ok goal uh2 (.uenv _ stk2 _ d)), hp, na, ctx => (M0StepOut.ok (M0SlotList.cons (M0MbSlot.proof goal d) stk2) hp (M0PEnv.penv na uh2 ctx))

def mmbThmStepSvFn : M0ThmRunRes → M0Table → MM0Nat → M0MbCtx → M0StepOut
  | (.err e), _, _, _ => (M0StepOut.err e)
  | (.ok goal uh2 (.uenv _ stk2 _ d)), hp, na, ctx => let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.proof goal d))); (M0StepOut.ok (M0SlotList.cons (M0MbSlot.proof goal d) stk2) hp2 (M0PEnv.penv na uh2 ctx))

def mmbGoColdStep (recP : M0SlotList → M0Table → M0PEnv → Option M0StateRes) : M0StateRes → Option M0StateRes
  | (.err e) => some ((M0StateRes.err e))
  | (.ok (.mbs ctx na stk hp uh)) => (recP stk hp (M0PEnv.penv na uh ctx))

def mmbGoConvrefStep (recP : M0SlotList → M0Table → M0PEnv → Option M0StateRes) : MBool → M0SlotList → M0Table → M0PEnv → Option M0StateRes
  | .t, sRest, hp, env => (recP sRest hp env)
  | .f, _, _, _ => some ((M0StateRes.err M0ErrKind.convRef))

def mmbGoRefStep (recP : M0SlotList → M0Table → M0PEnv → Option M0StateRes) : M0Cell → M0SlotList → M0Table → M0PEnv → Option M0StateRes
  | .none, _, _, _ => some ((M0StateRes.err M0ErrKind.badRef))
  | (.uheap _), _, _, _ => some ((M0StateRes.err M0ErrKind.badRef))
  | (.sortK _), _, _, _ => some ((M0StateRes.err M0ErrKind.badRef))
  | (.term _), _, _, _ => some ((M0StateRes.err M0ErrKind.badRef))
  | (.thmK _), _, _, _ => some ((M0StateRes.err M0ErrKind.badRef))
  | (.slot (.expr e)), stk, hp, env => (recP (M0SlotList.cons (M0MbSlot.expr e) stk) hp env)
  | (.slot (.proof e d)), stk, hp, env => (recP (M0SlotList.cons (M0MbSlot.proof e d) stk) hp env)
  | (.slot (.coconv _ _)), _, _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.slot (.conv c1 c2)), (.cons (.coconv e1 e2) sRest), hp, env => do let eq1 := (mbSameFn c1 e1); let eq2 := (mbSameFn c2 e2); let ok := (boolAndFn eq1 eq2); (mmbGoConvrefStep recP ok sRest hp env)
  | (.slot (.conv _ _)), .nil, _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.slot (.conv _ _)), (.cons (.expr _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.slot (.conv _ _)), (.cons (.proof _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.slot (.conv _ _)), (.cons (.conv _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))

def mmbGoReflStep (recP : M0SlotList → M0Table → M0PEnv → Option M0StateRes) : MBool → M0SlotList → M0Table → M0PEnv → Option M0StateRes
  | .t, sRest, hp, env => (recP sRest hp env)
  | .f, _, _, _ => some ((M0StateRes.err M0ErrKind.refl))

def mmbGoSoStep (recP : M0SlotList → M0Table → M0PEnv → Option M0StateRes) : M0StepOut → Option M0StateRes
  | (.err e) => some ((M0StateRes.err e))
  | (.ok stk2 hp2 env2) => (recP stk2 hp2 env2)

def mmbGoStkStep (recP : M0SlotList → M0Table → M0PEnv → Option M0StateRes) : M0RefRes → M0Table → M0PEnv → Option M0StateRes
  | (.err e), _, _ => some ((M0StateRes.err e))
  | (.ok stk2), hp, env => (recP stk2 hp env)

def mmbStepProofsGo? : M0PCmdList → M0SlotList → M0Table → M0PEnv → Option M0StateRes
  | .nil, stk, hp, (.penv na uh ctx) => some ((M0StateRes.ok (M0MbState.mbs ctx na stk hp uh)))
  | (.cons (.ref idx) rest), stk, hp, env => do let c := (tblGetFn hp idx); (mmbGoRefStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) c stk hp env)
  | (.cons (.term tid) rest), stk, hp, (.penv na uh ctx) => do let tt := (mmbCtxTtFn ctx); let c := (tblGetFn tt tid); let br ← (mmbTermBuild? c tid stk na ctx); let so := (mmbTermStepNsFn br hp uh ctx); (mmbGoSoStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) so)
  | (.cons (.termSave tid) rest), stk, hp, (.penv na uh ctx) => do let tt := (mmbCtxTtFn ctx); let c := (tblGetFn tt tid); let br ← (mmbTermBuild? c tid stk na ctx); let so := (mmbTermStepSvFn br hp uh ctx); (mmbGoSoStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) so)
  | (.cons (.thmK tid) rest), stk, hp, (.penv na uh ctx) => do let tr ← (mmbThmRun? tid stk uh ctx); let so := (mmbThmStepNsFn tr hp na ctx); (mmbGoSoStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) so)
  | (.cons (.thmSave tid) rest), stk, hp, (.penv na uh ctx) => do let tr ← (mmbThmRun? tid stk uh ctx); let so := (mmbThmStepSvFn tr hp na ctx); (mmbGoSoStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) so)
  | (.cons .refl rest), (.cons (.coconv e1 e2) sRest), hp, env => do let eq := (mbSameFn e1 e2); (mmbGoReflStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) eq sRest hp env)
  | (.cons .refl _), .nil, _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .refl _), (.cons (.expr _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .refl _), (.cons (.proof _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .refl _), (.cons (.conv _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .cong rest), stk, hp, env => do let rr ← (mmbCongStep? stk); (mmbGoStkStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) rr hp env)
  | (.cons .conv rest), (.cons (.proof e2 d) (.cons (.expr e1) sRest)), hp, env => (mmbStepProofsGo? rest (M0SlotList.cons (M0MbSlot.coconv e1 e2) (M0SlotList.cons (M0MbSlot.proof e1 d) sRest)) hp env)
  | (.cons .conv _), .nil, _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .conv _), (.cons (.expr _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .conv _), (.cons (.conv _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .conv _), (.cons (.coconv _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .conv _), (.cons (.proof _ _) .nil), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .conv _), (.cons (.proof _ _) (.cons (.proof _ _) _)), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .conv _), (.cons (.proof _ _) (.cons (.conv _ _) _)), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .conv _), (.cons (.proof _ _) (.cons (.coconv _ _) _)), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .symm rest), (.cons (.coconv e1 e2) sRest), hp, env => (mmbStepProofsGo? rest (M0SlotList.cons (M0MbSlot.coconv e2 e1) sRest) hp env)
  | (.cons .symm _), .nil, _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .symm _), (.cons (.expr _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .symm _), (.cons (.proof _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .symm _), (.cons (.conv _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .convCut rest), (.cons (.coconv e1 e2) sRest), hp, env => (mmbStepProofsGo? rest (M0SlotList.cons (M0MbSlot.coconv e1 e2) (M0SlotList.cons (M0MbSlot.conv e1 e2) sRest)) hp env)
  | (.cons .convCut _), .nil, _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .convCut _), (.cons (.expr _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .convCut _), (.cons (.proof _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .convCut _), (.cons (.conv _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .convSave rest), (.cons (.conv e1 e2) sRest), hp, env => do let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.conv e1 e2))); (mmbStepProofsGo? rest sRest hp2 env)
  | (.cons .convSave _), .nil, _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .convSave _), (.cons (.expr _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .convSave _), (.cons (.proof _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .convSave _), (.cons (.coconv _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .save _), .nil, _, _ => some ((M0StateRes.err M0ErrKind.badStackSlot))
  | (.cons .save _), (.cons (.coconv _ _) _), _, _ => some ((M0StateRes.err M0ErrKind.saveOblig))
  | (.cons .save rest), (.cons (.expr e) sRest), hp, env => do let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.expr e))); (mmbStepProofsGo? rest (M0SlotList.cons (M0MbSlot.expr e) sRest) hp2 env)
  | (.cons .save rest), (.cons (.proof e d) sRest), hp, env => do let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.proof e d))); (mmbStepProofsGo? rest (M0SlotList.cons (M0MbSlot.proof e d) sRest) hp2 env)
  | (.cons .save rest), (.cons (.conv l r0) sRest), hp, env => do let hp2 := (tblPutFn hp (M0Cell.slot (M0MbSlot.conv l r0))); (mmbStepProofsGo? rest (M0SlotList.cons (M0MbSlot.conv l r0) sRest) hp2 env)
  | (.cons (.dummy sort_) rest), stk, hp, (.penv na uh ctx) => do let sr ← (mmbDoDummy? sort_ stk hp na uh ctx); (mmbGoColdStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) sr)
  | (.cons .hyp rest), stk, hp, (.penv na uh ctx) => do let sr := (mmbDoHypFn stk hp na uh ctx); (mmbGoColdStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) sr)
  | (.cons .unfold rest), stk, hp, (.penv na uh ctx) => do let sr := (mmbDoUnfoldFn stk hp na uh ctx); (mmbGoColdStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) sr)
  | (.cons .sorryK rest), stk, hp, (.penv na uh ctx) => do let sr := (mmbDoSorryFn stk hp na uh ctx); (mmbGoColdStep (fun _a0 _a1 _a2 => mmbStepProofsGo? rest _a0 _a1 _a2) sr)
  | (.cons .bad _), _, _, _ => some ((M0StateRes.err M0ErrKind.badOpcode))
  | (.cons .err _), _, _, _ => some ((M0StateRes.err M0ErrKind.truncStream))

def mmbGoCold? (_x0 : M0StateRes) (_x1 : M0PCmdList) : Option M0StateRes :=
  mmbGoColdStep (fun _a0 _a1 _a2 => mmbStepProofsGo? _x1 _a0 _a1 _a2) _x0

def mmbGoConvref? (_x0 : MBool) (_x1 : M0PCmdList) (_x2 : M0SlotList) (_x3 : M0Table) (_x4 : M0PEnv) : Option M0StateRes :=
  mmbGoConvrefStep (fun _a0 _a1 _a2 => mmbStepProofsGo? _x1 _a0 _a1 _a2) _x0 _x2 _x3 _x4

def mmbGoRef? (_x0 : M0Cell) (_x1 : M0PCmdList) (_x2 : M0SlotList) (_x3 : M0Table) (_x4 : M0PEnv) : Option M0StateRes :=
  mmbGoRefStep (fun _a0 _a1 _a2 => mmbStepProofsGo? _x1 _a0 _a1 _a2) _x0 _x2 _x3 _x4

def mmbGoRefl? (_x0 : MBool) (_x1 : M0PCmdList) (_x2 : M0SlotList) (_x3 : M0Table) (_x4 : M0PEnv) : Option M0StateRes :=
  mmbGoReflStep (fun _a0 _a1 _a2 => mmbStepProofsGo? _x1 _a0 _a1 _a2) _x0 _x2 _x3 _x4

def mmbGoSo? (_x0 : M0StepOut) (_x1 : M0PCmdList) : Option M0StateRes :=
  mmbGoSoStep (fun _a0 _a1 _a2 => mmbStepProofsGo? _x1 _a0 _a1 _a2) _x0

def mmbGoStk? (_x0 : M0RefRes) (_x1 : M0PCmdList) (_x2 : M0Table) (_x3 : M0PEnv) : Option M0StateRes :=
  mmbGoStkStep (fun _a0 _a1 _a2 => mmbStepProofsGo? _x1 _a0 _a1 _a2) _x0 _x2 _x3

def mmbStepProofs? : M0StateRes → M0PCmdList → Option M0StateRes
  | (.err e), _ => some ((M0StateRes.err e))
  | (.ok (.mbs ctx na stk hp uh)), cmds => (mmbStepProofsGo? cmds stk hp (M0PEnv.penv na uh ctx))

def mmbStmtSortGFn : MBool → MBool → M0Thy → M0SortMods → M0ThyRes
  | .t, .t, (.thy st tt kt ht), mods => let st2 := (tblPutFn st (M0Cell.sortK mods)); (M0ThyRes.ok (M0Thy.thy st2 tt kt ht))
  | .f, _, _, _ => (M0ThyRes.err M0ErrKind.nextStmt)
  | .t, .f, _, _ => (M0ThyRes.err M0ErrKind.sortOvf)

def mmbStmtSortFn : M0Thy → MM0Nat → MM0Nat → MM0Nat → M0SortMods → M0ThyRes
  | (.thy st tt kt ht), numSorts, sz, data, mods => let ns := (tblNextFn st); let okSz := (natEqFn data sz); let okCap := (natLtFn ns numSorts); let r := (mmbStmtSortGFn okSz okCap (M0Thy.thy st tt kt ht) mods); r

def mmbStmtTermPrimGFn : M0StateRes → MBool → MBool → M0MbTyList → M0MbTy → M0ThyRes
  | (.err e), _, _, _, _ => (M0ThyRes.err e)
  | (.ok _), .f, _, _, _ => (M0ThyRes.err M0ErrKind.nextStmt)
  | (.ok _), .t, .t, _, _ => (M0ThyRes.err M0ErrKind.localTerm)
  | (.ok (.mbs (.mbctx (.mbenv (.thy st tt kt ht) _ _) _ _ _) _ _ _ _)), .t, .f, argTys, retTy => let nargs := (mtsLenFn argTys); let tt2 := (tblPutFn tt (M0Cell.term (M0TermEntry.entry nargs MBool.f retTy argTys M0UCmdList.nil MBool.f))); (M0ThyRes.ok (M0Thy.thy st tt2 kt ht))

def mmbStmtTermPrim? : M0Thy → MM0Nat → MM0Nat → MBool → MM0Nat → M0MbTyList → M0MbTy → Option M0ThyRes
  | t, bodyOff, nextOff, isLocal, retSort, argTys, retTy => do let sr ← (mmbDefBegin? t M0Policy.strict retSort argTys retTy); let okOff := (natEqFn bodyOff nextOff); let r := (mmbStmtTermPrimGFn sr okOff isLocal argTys retTy); some (r)

def mmbTermPrecheckCapFn : MBool → M0Table → MM0Nat → M0BoolRes
  | .f, _, _ => (M0BoolRes.err M0ErrKind.termOvf)
  | .t, st, retSort => let c := (tblGetFn st retSort); let r := (mmbTermPrecheckSortFn c); r

def mmbTermPrecheckFn : M0Thy → MM0Nat → MM0Nat → M0BoolRes
  | (.thy st tt _ _), numTerms, retSort => let nt := (tblNextFn tt); let okCap := (natLtFn nt numTerms); let r := (mmbTermPrecheckCapFn okCap st retSort); r

def mmbThmBegin? : M0Thy → M0Policy → M0MbTyList → MM0Nat → Option M0StateRes
  | (.thy st tt kt ht), pol, argTys, nh => do let hp0 := tblEmptyFn; (mmbLoadArgs? st argTys MM0Nat.z MM0Nat.z MM0Nat.z hp0 (M0MbEnv.mbenv (M0Thy.thy st tt kt ht) M0Mode.thmK pol) nh)

def mmbThmFinishUFn : M0UnifyRes → M0Thy → MM0Nat → M0MbTyList → M0UCmdList → MBool → MBool → Deps → M0HoleRecList → M0ThyRes
  | (.err e), _, _, _, _, _, _, _, _ => (M0ThyRes.err e)
  | (.ok _ _), (.thy st tt kt ht), nargs, argTys, ucmds, .t, isLocal, _, hrs => let nk := (tblNextFn kt); let axSet := (nsSingle nk); let kt2 := (tblPutFn kt (M0Cell.thmK (M0ThmEntry.entry nargs argTys ucmds M0KnownAuth.axiomK (Deps.mk axSet IdSet.nil) isLocal))); (M0ThyRes.okHoles (M0Thy.thy st tt kt2 ht) hrs)
  | (.ok _ _), (.thy st tt kt ht), nargs, argTys, ucmds, .f, isLocal, d, hrs => let kt2 := (tblPutFn kt (M0Cell.thmK (M0ThmEntry.entry nargs argTys ucmds M0KnownAuth.thmK d isLocal))); (M0ThyRes.okHoles (M0Thy.thy st tt kt2 ht) hrs)

def mmbThmFinishValFn : MBool → M0MbExpr → Deps → M0MbState → MBool → MBool → M0MbTyList → M0UCmdList → M0ThyRes
  | .f, _, _, _, _, _, _, _ => (M0ThyRes.err M0ErrKind.notProvable)
  | .t, val, d, (.mbs (.mbctx (.mbenv t _ _) _ hyps (.mbh _ hrs)) _ stk hp uh), isAxiom, isLocal, argTys, ucmds => let nargs := (mtsLenFn argTys); let uh2 := (mmbCopyHeapUheapFn hp uh MM0Nat.z nargs); let ur := (mmbRunUnifyFn ucmds (M0MbExprList.cons val M0MbExprList.nil) uh2 nargs (M0UEnv.uenv M0UMode.thmEnd stk hyps d)); let res := (mmbThmFinishUFn ur t nargs argTys ucmds isAxiom isLocal d hrs); res

def mmbThmFinishOffFn : MBool → M0MbState → MBool → MBool → MBool → M0MbTyList → M0UCmdList → M0ThyRes
  | .f, _, _, _, _, _, _ => (M0ThyRes.err M0ErrKind.nextStmt)
  | .t, (.mbs _ _ .nil _ _), _, _, _, _, _ => (M0ThyRes.err M0ErrKind.stackNotOne)
  | .t, (.mbs _ _ (.cons _ (.cons _ _)) _ _), _, _, _, _, _ => (M0ThyRes.err M0ErrKind.stackNotOne)
  | .t, (.mbs ctx na (.cons (.proof val d) .nil) hp uh), .t, isAxiom, isLocal, argTys, ucmds => let st := (mmbCtxStFn ctx); let vs := (mbSortFn val); let c := (tblGetFn st vs); let okProv := (mmbSortProvableFn c); let res := (mmbThmFinishValFn okProv val d (M0MbState.mbs ctx na M0SlotList.nil hp uh) isAxiom isLocal argTys ucmds); res
  | .t, (.mbs _ _ (.cons (.expr _) .nil) _ _), .t, _, _, _, _ => (M0ThyRes.err M0ErrKind.badStackSlot)
  | .t, (.mbs ctx na (.cons (.expr val) .nil) hp uh), .f, isAxiom, isLocal, argTys, ucmds => let st := (mmbCtxStFn ctx); let vs := (mbSortFn val); let c := (tblGetFn st vs); let okProv := (mmbSortProvableFn c); let res := (mmbThmFinishValFn okProv val (Deps.mk IdSet.nil IdSet.nil) (M0MbState.mbs ctx na M0SlotList.nil hp uh) isAxiom isLocal argTys ucmds); res
  | .t, (.mbs _ _ (.cons (.proof _ _) .nil) _ _), .f, _, _, _, _ => (M0ThyRes.err M0ErrKind.badStackSlot)
  | .t, (.mbs _ _ (.cons (.conv _ _) .nil) _ _), _, _, _, _, _ => (M0ThyRes.err M0ErrKind.badStackSlot)
  | .t, (.mbs _ _ (.cons (.coconv _ _) .nil) _ _), _, _, _, _, _ => (M0ThyRes.err M0ErrKind.badStackSlot)

def mmbThmFinishFn : M0MbState → MM0Nat → MM0Nat → MBool → MBool → MBool → M0MbTyList → M0UCmdList → M0ThyRes
  | s, endOff, nextOff, isThm, isAxiom, isLocal, argTys, ucmds => let okOff := (natEqFn endOff nextOff); let r := (mmbThmFinishOffFn okOff s isThm isAxiom isLocal argTys ucmds); r

def mmbThmPrecheckCapFn : MBool → M0BoolRes
  | .t => M0BoolRes.ok
  | .f => (M0BoolRes.err M0ErrKind.thmOvf)

def mmbThmPrecheckFn : M0Thy → MM0Nat → M0BoolRes
  | (.thy _ _ kt _), numThms => let nk := (tblNextFn kt); let okCap := (natLtFn nk numThms); let r := (mmbThmPrecheckCapFn okCap); r

end Mettapedia.Languages.MM0.RuleModuleSourceMmbDefs
