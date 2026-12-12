module

public import Mettapedia.Languages.MM0.RuleModuleSourceDataDefs

/-!
# Source-Bound Phase B Semantic Route Specifications for `MM0Kernel.module`

Defines exact functional specifications for all 157 functional Phase B semantic judgments
(`sem.tt-snap*`, `sem.check-*`, `sem.infer*`, `sem.fv*`, `sem.subst*`, `sem.dv-*`,
`sem.cfd*`, `sem.conv-*`, `sem.proof-check*`, `sem.admit-{sort,term,def,axiom}`) and exact
`DepsResolve`-indexed relational specifications for the 10 `sem.admit-thm*` judgments.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceSemDefs

open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes
open Mettapedia.Languages.MM0.RuleModuleSourceDataDefs

def semAdmitAxiom3Fn : M0BoolRes → M0Thy → M0SemBinderList → M0ExprList → M0Expr → MBool → M0ThyRes
  | (.err e), _, _, _, _, _ => (M0ThyRes.err e)
  | .ok, (.thy st tt kt ht), args, hyps, concl, isLocal => let nk := (tblNextFn kt); let axSet := (nsSingle nk); let kt2 := (tblPutFn kt (M0Cell.thmK (M0ThmEntry.sem args hyps concl M0KnownAuth.axiomK (Deps.mk axSet IdSet.nil) isLocal))); (M0ThyRes.ok (M0Thy.thy st tt kt2 ht))

def semCheckStmtM2Fn : MBool → M0BoolRes
  | .f => (M0BoolRes.err M0ErrKind.notProvable)
  | .t => M0BoolRes.ok

def semCheckStmtM1Fn : M0Table → M0SemTyped → M0BoolRes
  | _, (.err err) => (M0BoolRes.err err)
  | st, (.ok s _ _) => let c := (tblGetFn st s); let okP := (mmbSortProvableFn c); let r := (semCheckStmtM2Fn okP); r

def semCheckVarOb? : M0OptBinder → MM0Nat → Option M0SemTyped
  | .none, _ => some ((M0SemTyped.err M0ErrKind.semUnknownVar))
  | (.some (.bound s)), idx => do let v ← (dsSingle? idx); some ((M0SemTyped.ok s MBool.t v))
  | (.some (.reg s deps)), _ => some ((M0SemTyped.ok s MBool.f deps))

def semCheckVar? : M0SemBinderList → MM0Nat → Option M0SemTyped
  | ctx, idx => do let ob ← (sbsNth? ctx idx); (semCheckVarOb? ob idx)

def semFitsBinderFn : M0SemBinder → M0SemArgInfo → MBool
  | (.bound ts), (.sai (.var _) s .t _) => let eq := (natEqFn s ts); eq
  | (.bound _), (.sai (.var _) _ .f _) => MBool.f
  | (.bound _), (.sai (.app _ _) _ _ _) => MBool.f
  | (.reg ts _), (.sai _ s _ _) => let eq := (natEqFn s ts); eq

def semInferRetFn : M0SemDepRes → MM0Nat → M0SemTyped
  | (.err e), _ => (M0SemTyped.err e)
  | (.ok vars), retSort => (M0SemTyped.ok retSort MBool.f vars)

def semInferArgsStep (recL : M0SemBinderList → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : MBool → M0SemBinderList → MM0Nat → M0SemTermTrie → M0SemBinderList → Option M0SemTyped
  | .f, _, _, _, _ => some ((M0SemTyped.err M0ErrKind.semArity))
  | .t, formals, retSort, stt, ctx => do let dr ← (recL formals stt ctx DepSet.z); let r := (semInferRetFn dr retSort); some (r)

def semInferArgsFitStep (recL : M0SemBinderList → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : MBool → DepSet → M0SemBinderList → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes
  | .f, _, _, _, _, _ => some ((M0SemDepRes.err M0ErrKind.typeMismatch))
  | .t, vars, fRest, stt, ctx, acc => do let acc2 := (dsOrFn acc vars); (recL fRest stt ctx acc2)

def semInferArgsOneStep (recL : M0SemBinderList → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : M0SemTyped → M0SemBinder → M0Expr → M0SemBinderList → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes
  | (.err e), _, _, _, _, _, _ => some ((M0SemDepRes.err e))
  | (.ok s bnd vars), b, a, fRest, stt, ctx, acc => do let okFit := (semFitsBinderFn b (M0SemArgInfo.sai a s bnd vars)); (semInferArgsFitStep recL okFit vars fRest stt ctx acc)

def semInferTeStep (recL : M0SemBinderList → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : M0TermEntry → M0SemTermTrie → M0SemBinderList → M0ExprList → Option M0SemTyped
  | .absent, _, _, _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))
  | (.entry _ _ _ _ _ _), _, _, _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))
  | (.sem formals retSort _ _ _), stt, ctx, args => do let okLen := (esLenEqSbsFn formals args); (semInferArgsStep recL okLen formals retSort stt ctx)

mutual
def semInferM? : M0SemTermTrie → M0SemBinderList → M0Expr → Option M0SemTyped
  | _, ctx, (.var idx) => (semCheckVar? ctx idx)
  | stt, ctx, (.app tid args) => do let te := (sttGetFn stt tid); (semInferTeStep (fun _a0 _a1 _a2 _a3 => semInferArgsGo? _a0 args _a1 _a2 _a3) te stt ctx args)

def semInferArgsGo? : M0SemBinderList → M0ExprList → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes
  | .nil, .nil, _, _, acc => some ((M0SemDepRes.ok acc))
  | (.cons b fRest), (.cons a aRest), stt, ctx, acc => do let tr ← (semInferM? stt ctx a); (semInferArgsOneStep (fun _a0 _a1 _a2 _a3 => semInferArgsGo? _a0 aRest _a1 _a2 _a3) tr b a fRest stt ctx acc)
  | _, _, _, _, _ => none

end

def semInferArgs? (_x0 : MBool) (_x1 : M0SemBinderList) (_x2 : MM0Nat) (_x3 : M0SemTermTrie) (_x4 : M0SemBinderList) (_x5 : M0ExprList) : Option M0SemTyped :=
  semInferArgsStep (fun _a0 _a1 _a2 _a3 => semInferArgsGo? _a0 _x5 _a1 _a2 _a3) _x0 _x1 _x2 _x3 _x4

def semInferArgsFit? (_x0 : MBool) (_x1 : DepSet) (_x2 : M0SemBinderList) (_x3 : M0ExprList) (_x4 : M0SemTermTrie) (_x5 : M0SemBinderList) (_x6 : DepSet) : Option M0SemDepRes :=
  semInferArgsFitStep (fun _a0 _a1 _a2 _a3 => semInferArgsGo? _a0 _x3 _a1 _a2 _a3) _x0 _x1 _x2 _x4 _x5 _x6

def semInferArgsOne? (_x0 : M0SemTyped) (_x1 : M0SemBinder) (_x2 : M0Expr) (_x3 : M0SemBinderList) (_x4 : M0ExprList) (_x5 : M0SemTermTrie) (_x6 : M0SemBinderList) (_x7 : DepSet) : Option M0SemDepRes :=
  semInferArgsOneStep (fun _a0 _a1 _a2 _a3 => semInferArgsGo? _a0 _x4 _a1 _a2 _a3) _x0 _x1 _x2 _x3 _x5 _x6 _x7

def semInferTe? (_x0 : M0TermEntry) (_x1 : M0SemTermTrie) (_x2 : M0SemBinderList) (_x3 : M0ExprList) : Option M0SemTyped :=
  semInferTeStep (fun _a0 _a1 _a2 _a3 => semInferArgsGo? _a0 _x3 _a1 _a2 _a3) _x0 _x1 _x2 _x3

def semCheckStmtM? : M0Table → M0SemTermTrie → M0SemBinderList → M0Expr → Option M0BoolRes
  | st, stt, ctx, e => do let tr ← (semInferM? stt ctx e); let r := (semCheckStmtM1Fn st tr); some (r)

def semAdmitAxiom2? : M0BoolRes → M0SemTermTrie → M0Thy → M0SemBinderList → M0ExprList → M0Expr → MBool → Option M0ThyRes
  | (.err e), _, _, _, _, _, _ => some ((M0ThyRes.err e))
  | .ok, stt, (.thy st tt kt ht), args, hyps, concl, isLocal => do let br ← (semCheckStmtM? st stt args concl); let r := (semAdmitAxiom3Fn br (M0Thy.thy st tt kt ht) args hyps concl isLocal); some (r)

def semCheckStmtsM1Step (recP : M0Table → M0SemTermTrie → M0SemBinderList → Option M0BoolRes) : M0BoolRes → M0Table → M0SemTermTrie → M0SemBinderList → Option M0BoolRes
  | (.err err), _, _, _ => some ((M0BoolRes.err err))
  | .ok, st, stt, ctx => (recP st stt ctx)

def semCheckStmtsM? : M0Table → M0SemTermTrie → M0SemBinderList → M0ExprList → Option M0BoolRes
  | _, _, _, .nil => some (M0BoolRes.ok)
  | st, stt, ctx, (.cons h rest) => do let br ← (semCheckStmtM? st stt ctx h); (semCheckStmtsM1Step (fun _a0 _a1 _a2 => semCheckStmtsM? _a0 _a1 _a2 rest) br st stt ctx)

def semCheckStmtsM1? (_x0 : M0BoolRes) (_x1 : M0Table) (_x2 : M0SemTermTrie) (_x3 : M0SemBinderList) (_x4 : M0ExprList) : Option M0BoolRes :=
  semCheckStmtsM1Step (fun _a0 _a1 _a2 => semCheckStmtsM? _a0 _a1 _a2 _x4) _x0 _x1 _x2 _x3

def semTtSnapGoFn (tt : M0Table) (i n : MM0Nat) (acc : M0SemTermTrie) : M0SemTermTrie :=
  match hlt : natLtFn i n with
  | .f => acc
  | .t =>
    have : natRank n - natRank (natIncFn i) < natRank n - natRank i := by
      have h1 := (natLtFn_eq_t_iff_rank i n).mp hlt
      have h2 := natRank_natIncFn_gt i
      omega
    match tblGetFn tt i with
    | .term te => semTtSnapGoFn tt (natIncFn i) n (sttPutFn acc i te)
    | .none | .slot _ | .uheap _ | .sortK _ | .thmK _ => semTtSnapGoFn tt (natIncFn i) n acc
termination_by natRank n - natRank i

def semTtSnapCFn : M0Cell → M0Table → MM0Nat → MM0Nat → M0SemTermTrie → M0SemTermTrie
  | .term te, tt, i, n, acc => semTtSnapGoFn tt (natIncFn i) n (sttPutFn acc i te)
  | .none, tt, i, n, acc => semTtSnapGoFn tt (natIncFn i) n acc
  | .slot _, tt, i, n, acc => semTtSnapGoFn tt (natIncFn i) n acc
  | .uheap _, tt, i, n, acc => semTtSnapGoFn tt (natIncFn i) n acc
  | .sortK _, tt, i, n, acc => semTtSnapGoFn tt (natIncFn i) n acc
  | .thmK _, tt, i, n, acc => semTtSnapGoFn tt (natIncFn i) n acc

def semTtSnapGFn : MBool → M0Table → MM0Nat → MM0Nat → M0SemTermTrie → M0SemTermTrie
  | .f, _, _, _, acc => acc
  | .t, tt, i, n, acc => semTtSnapCFn (tblGetFn tt i) tt i n acc

theorem semTtSnapGoFn_eq (tt : M0Table) (i n : MM0Nat) (acc : M0SemTermTrie) :
    semTtSnapGoFn tt i n acc = semTtSnapGFn (natLtFn i n) tt i n acc := by
  rw [semTtSnapGoFn]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; simp only [h, semTtSnapGFn]
    cases tblGetFn tt i <;> rfl

def semTtSnapFn : M0Table → M0SemTermTrie
  | tt => let n := (tblNextFn tt); let r := (semTtSnapGoFn tt MM0Nat.z n M0SemTermTrie.nil); r

def semAdmitAxiom1? : M0BoolRes → M0Thy → M0SemBinderList → M0ExprList → M0Expr → MBool → Option M0ThyRes
  | (.err e), _, _, _, _, _ => some ((M0ThyRes.err e))
  | .ok, (.thy st tt kt ht), args, hyps, concl, isLocal => do let stt := (semTtSnapFn tt); let br ← (semCheckStmtsM? st stt args hyps); (semAdmitAxiom2? br stt (M0Thy.thy st tt kt ht) args hyps concl isLocal)

def semChkBndCFn : M0Cell → M0BoolRes
  | (.sortK (.sm _ .f _ _)) => M0BoolRes.ok
  | (.sortK (.sm _ .t _ _)) => (M0BoolRes.err M0ErrKind.boundStrict)
  | .none => (M0BoolRes.err M0ErrKind.badBinderSort)
  | (.slot _) => (M0BoolRes.err M0ErrKind.badBinderSort)
  | (.uheap _) => (M0BoolRes.err M0ErrKind.badBinderSort)
  | (.term _) => (M0BoolRes.err M0ErrKind.badBinderSort)
  | (.thmK _) => (M0BoolRes.err M0ErrKind.badBinderSort)

def semChkRegGFn : MBool → MBool → M0BoolRes
  | .f, _ => (M0BoolRes.err M0ErrKind.badBinderSort)
  | .t, .f => (M0BoolRes.err M0ErrKind.badBinderDeps)
  | .t, .t => M0BoolRes.ok

def semCheckBinderFn : M0Table → DepSet → M0SemBinder → M0BoolRes
  | st, _, (.bound s) => let c := (tblGetFn st s); let r := (semChkBndCFn c); r
  | st, bm, (.reg s deps) => let c := (tblGetFn st s); let okS := (mmbSortExistsFn c); let okD := (dsSubsetFn deps bm); let r := (semChkRegGFn okS okD); r

def semCheckCtxBStep (recP : M0Table → DepSet → MM0Nat → Option M0BoolRes) : M0BoolRes → M0Table → DepSet → MM0Nat → Option M0BoolRes
  | (.err e), _, _, _ => some ((M0BoolRes.err e))
  | .ok, st, bm, pos => do let bit ← (dsSingle? pos); let bm2 := (dsOrFn bm bit); let pos2 := (natIncFn pos); (recP st bm2 pos2)

def semCheckCtxRStep (recP : M0Table → DepSet → MM0Nat → Option M0BoolRes) : M0BoolRes → M0Table → DepSet → MM0Nat → Option M0BoolRes
  | (.err e), _, _, _ => some ((M0BoolRes.err e))
  | .ok, st, bm, pos => do let pos2 := (natIncFn pos); (recP st bm pos2)

def semCheckCtxGo? : M0Table → DepSet → MM0Nat → M0SemBinderList → Option M0BoolRes
  | _, _, _, .nil => some (M0BoolRes.ok)
  | st, bm, pos, (.cons (.bound s) rest) => do let br := (semCheckBinderFn st bm (M0SemBinder.bound s)); (semCheckCtxBStep (fun _a0 _a1 _a2 => semCheckCtxGo? _a0 _a1 _a2 rest) br st bm pos)
  | st, bm, pos, (.cons (.reg s deps) rest) => do let br := (semCheckBinderFn st bm (M0SemBinder.reg s deps)); (semCheckCtxRStep (fun _a0 _a1 _a2 => semCheckCtxGo? _a0 _a1 _a2 rest) br st bm pos)

def semCheckCtxB? (_x0 : M0BoolRes) (_x1 : M0Table) (_x2 : DepSet) (_x3 : MM0Nat) (_x4 : M0SemBinderList) : Option M0BoolRes :=
  semCheckCtxBStep (fun _a0 _a1 _a2 => semCheckCtxGo? _a0 _a1 _a2 _x4) _x0 _x1 _x2 _x3

def semCheckCtxR? (_x0 : M0BoolRes) (_x1 : M0Table) (_x2 : DepSet) (_x3 : MM0Nat) (_x4 : M0SemBinderList) : Option M0BoolRes :=
  semCheckCtxRStep (fun _a0 _a1 _a2 => semCheckCtxGo? _a0 _a1 _a2 _x4) _x0 _x1 _x2 _x3

def semCheckCtx? : M0Table → M0SemBinderList → Option M0BoolRes
  | st, ctx => (semCheckCtxGo? st DepSet.z MM0Nat.z ctx)

def semAdmitAxiom? : M0Thy → M0SemBinderList → M0ExprList → M0Expr → MBool → Option M0ThyRes
  | (.thy st tt kt ht), args, hyps, concl, isLocal => do let br ← (semCheckCtx? st args); (semAdmitAxiom1? br (M0Thy.thy st tt kt ht) args hyps concl isLocal)

def semAdmitAxiomCheckedGFn : M0BoolRes → M0Thy → M0SemBinderList → M0ExprList → M0Expr → MBool → M0ThyRes
  | (.err e), _, _, _, _, _ => (M0ThyRes.err e)
  | .ok, (.thy st tt kt ht), args, hyps, concl, isLocal => let nk := (tblNextFn kt); let axSet := (nsSingle nk); let kt2 := (tblPutFn kt (M0Cell.thmK (M0ThmEntry.sem args hyps concl M0KnownAuth.axiomK (Deps.mk axSet IdSet.nil) isLocal))); (M0ThyRes.ok (M0Thy.thy st tt kt2 ht))

def semAdmitAxiomChecked? : M0Thy → M0SemBinderList → M0ExprList → M0Expr → MBool → Option M0ThyRes
  | (.thy st tt kt ht), args, hyps, concl, isLocal => do let br ← (semCheckCtx? st args); let r := (semAdmitAxiomCheckedGFn br (M0Thy.thy st tt kt ht) args hyps concl isLocal); some (r)

def semAdmitDef6Fn : MBool → M0Thy → M0SemBinderList → MM0Nat → DepSet → M0NatList → M0Expr → MBool → M0ThyRes
  | .f, _, _, _, _, _, _, _ => (M0ThyRes.err M0ErrKind.unaccountedDeps)
  | .t, (.thy st tt kt ht), args, retSort, retDeps, dummies, body, isLocal => let tt2 := (tblPutFn tt (M0Cell.term (M0TermEntry.sem args retSort retDeps (M0DefBody.some dummies body) isLocal))); (M0ThyRes.ok (M0Thy.thy st tt2 kt ht))

def semAdmitDef5Fn : M0SemDepRes → M0Thy → M0SemBinderList → MM0Nat → DepSet → M0NatList → M0Expr → MBool → M0ThyRes
  | (.err e), _, _, _, _, _, _, _ => (M0ThyRes.err e)
  | (.ok fv), t, args, retSort, retDeps, dummies, body, isLocal => let okFv := (dsSubsetFn fv retDeps); let r := (semAdmitDef6Fn okFv t args retSort retDeps dummies body isLocal); r

def semFvSelImgsGStep (recP : DepSet → Option DepSet) : MBool → MM0Nat → DepSet → Option DepSet
  | .t, _, deps => (recP deps)
  | .f, img, deps => do let ibit ← (dsSingle? img); let tail ← (recP deps); let r := (dsOrFn ibit tail); some (r)

def semFvSelImgs? : DepSet → M0SemBImgList → Option DepSet
  | _, .nil => some (DepSet.z)
  | deps, (.cons (.sbi pos img) rest) => do let pbit ← (dsSingle? pos); let miss := (dsDisjointFn deps pbit); (semFvSelImgsGStep (fun _a0 => semFvSelImgs? _a0 rest) miss img deps)

def semFvSelImgsG? (_x0 : MBool) (_x1 : MM0Nat) (_x2 : DepSet) (_x3 : M0SemBImgList) : Option DepSet :=
  semFvSelImgsGStep (fun _a0 => semFvSelImgs? _a0 _x3) _x0 _x1 _x2

def semFvFinishFn : M0SemDepRes → DepSet → M0SemDepRes
  | (.err e), _ => (M0SemDepRes.err e)
  | (.ok contrib), retImgs => let out := (dsOrFn contrib retImgs); (M0SemDepRes.ok out)

def semFvBimgsConsFn : MM0Nat → MM0Nat → M0SemBImgsRes → M0SemBImgsRes
  | _, _, (.err e) => (M0SemBImgsRes.err e)
  | pos, img, (.ok imgs bmask) => (M0SemBImgsRes.ok (M0SemBImgList.cons (M0SemBImg.sbi pos img) imgs) bmask)

def semFvBimgsBnd2Step (recP : M0ExprList → M0SemTermTrie → M0SemBinderList → MM0Nat → DepSet → Option M0SemBImgsRes) : MBool → MM0Nat → MM0Nat → M0ExprList → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemBImgsRes
  | .f, _, _, _, _, _, _ => some ((M0SemBImgsRes.err M0ErrKind.typeMismatch))
  | .t, pos, img, aRest, stt, ctx, bmask => do let pbit ← (dsSingle? pos); let bmask2 := (dsOrFn bmask pbit); let pos2 := (natIncFn pos); let r1 ← (recP aRest stt ctx pos2 bmask2); let r := (semFvBimgsConsFn pos img r1); some (r)

def semFvBimgsBndStep (recP : M0ExprList → M0SemTermTrie → M0SemBinderList → MM0Nat → DepSet → Option M0SemBImgsRes) : M0OptBinder → MM0Nat → MM0Nat → M0ExprList → M0SemTermTrie → M0SemBinderList → MM0Nat → DepSet → Option M0SemBImgsRes
  | .none, _, _, _, _, _, _, _ => some ((M0SemBImgsRes.err M0ErrKind.semUnknownVar))
  | (.some (.reg _ _)), _, _, _, _, _, _, _ => some ((M0SemBImgsRes.err M0ErrKind.typeMismatch))
  | (.some (.bound s)), ts, img, aRest, stt, ctx, pos, bmask => do let okS := (natEqFn s ts); (semFvBimgsBnd2Step recP okS pos img aRest stt ctx bmask)

def semFvBimgsReg2Step (recP : M0ExprList → M0SemTermTrie → M0SemBinderList → MM0Nat → DepSet → Option M0SemBImgsRes) : MBool → M0ExprList → M0SemTermTrie → M0SemBinderList → MM0Nat → DepSet → Option M0SemBImgsRes
  | .f, _, _, _, _, _ => some ((M0SemBImgsRes.err M0ErrKind.typeMismatch))
  | .t, aRest, stt, ctx, pos, bmask => do let pos2 := (natIncFn pos); (recP aRest stt ctx pos2 bmask)

def semFvBimgsRegStep (recP : M0ExprList → M0SemTermTrie → M0SemBinderList → MM0Nat → DepSet → Option M0SemBImgsRes) : M0SemTyped → MM0Nat → M0ExprList → M0SemTermTrie → M0SemBinderList → MM0Nat → DepSet → Option M0SemBImgsRes
  | (.err e), _, _, _, _, _, _ => some ((M0SemBImgsRes.err e))
  | (.ok s _ _), ts, aRest, stt, ctx, pos, bmask => do let okS := (natEqFn s ts); (semFvBimgsReg2Step recP okS aRest stt ctx pos bmask)

def semFvBimgs? : M0SemBinderList → M0ExprList → M0SemTermTrie → M0SemBinderList → MM0Nat → DepSet → Option M0SemBImgsRes
  | .nil, .nil, _, _, _, bmask => some ((M0SemBImgsRes.ok M0SemBImgList.nil bmask))
  | (.cons (.bound _) _), (.cons (.app _ _) _), _, _, _, _ => some ((M0SemBImgsRes.err M0ErrKind.typeMismatch))
  | (.cons (.bound ts) fRest), (.cons (.var img) aRest), stt, ctx, pos, bmask => do let ob ← (sbsNth? ctx img); (semFvBimgsBndStep (fun _a0 _a1 _a2 _a3 _a4 => semFvBimgs? fRest _a0 _a1 _a2 _a3 _a4) ob ts img aRest stt ctx pos bmask)
  | (.cons (.reg ts _) fRest), (.cons a aRest), stt, ctx, pos, bmask => do let tr ← (semInferM? stt ctx a); (semFvBimgsRegStep (fun _a0 _a1 _a2 _a3 _a4 => semFvBimgs? fRest _a0 _a1 _a2 _a3 _a4) tr ts aRest stt ctx pos bmask)
  | _, _, _, _, _, _ => none

def semFvBimgsBnd2? (_x0 : MBool) (_x1 : MM0Nat) (_x2 : MM0Nat) (_x3 : M0SemBinderList) (_x4 : M0ExprList) (_x5 : M0SemTermTrie) (_x6 : M0SemBinderList) (_x7 : DepSet) : Option M0SemBImgsRes :=
  semFvBimgsBnd2Step (fun _a0 _a1 _a2 _a3 _a4 => semFvBimgs? _x3 _a0 _a1 _a2 _a3 _a4) _x0 _x1 _x2 _x4 _x5 _x6 _x7

def semFvBimgsBnd? (_x0 : M0OptBinder) (_x1 : MM0Nat) (_x2 : MM0Nat) (_x3 : M0SemBinderList) (_x4 : M0ExprList) (_x5 : M0SemTermTrie) (_x6 : M0SemBinderList) (_x7 : MM0Nat) (_x8 : DepSet) : Option M0SemBImgsRes :=
  semFvBimgsBndStep (fun _a0 _a1 _a2 _a3 _a4 => semFvBimgs? _x3 _a0 _a1 _a2 _a3 _a4) _x0 _x1 _x2 _x4 _x5 _x6 _x7 _x8

def semFvBimgsReg2? (_x0 : MBool) (_x1 : M0SemBinderList) (_x2 : M0ExprList) (_x3 : M0SemTermTrie) (_x4 : M0SemBinderList) (_x5 : MM0Nat) (_x6 : DepSet) : Option M0SemBImgsRes :=
  semFvBimgsReg2Step (fun _a0 _a1 _a2 _a3 _a4 => semFvBimgs? _x1 _a0 _a1 _a2 _a3 _a4) _x0 _x2 _x3 _x4 _x5 _x6

def semFvBimgsReg? (_x0 : M0SemTyped) (_x1 : MM0Nat) (_x2 : M0SemBinderList) (_x3 : M0ExprList) (_x4 : M0SemTermTrie) (_x5 : M0SemBinderList) (_x6 : MM0Nat) (_x7 : DepSet) : Option M0SemBImgsRes :=
  semFvBimgsRegStep (fun _a0 _a1 _a2 _a3 _a4 => semFvBimgs? _x2 _a0 _a1 _a2 _a3 _a4) _x0 _x1 _x3 _x4 _x5 _x6 _x7

def semFvVar? : M0OptBinder → MM0Nat → Option M0SemDepRes
  | .none, _ => some ((M0SemDepRes.err M0ErrKind.semUnknownVar))
  | (.some (.bound _)), idx => do let d ← (dsSingle? idx); some ((M0SemDepRes.ok d))
  | (.some (.reg _ deps)), _ => some ((M0SemDepRes.ok deps))

def semFvAfterRetStep (recL : M0SemBinderList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : MBool → M0SemBinderList → M0SemBImgList → DepSet → DepSet → M0SemTermTrie → M0SemBinderList → Option M0SemDepRes
  | .f, _, _, _, _, _, _ => some ((M0SemDepRes.err M0ErrKind.badBinderDeps))
  | .t, formals, bimgs, bmask, retDeps, stt, ctx => do let dr ← (recL formals bimgs bmask stt ctx DepSet.z); let retImgs ← (semFvSelImgs? retDeps bimgs); let r := (semFvFinishFn dr retImgs); some (r)

def semFvAfterBimgsStep (recL : M0SemBinderList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : M0SemBImgsRes → M0SemBinderList → DepSet → M0SemTermTrie → M0SemBinderList → Option M0SemDepRes
  | (.err e), _, _, _, _ => some ((M0SemDepRes.err e))
  | (.ok bimgs bmask), formals, retDeps, stt, ctx => do let okRet := (dsSubsetFn retDeps bmask); (semFvAfterRetStep recL okRet formals bimgs bmask retDeps stt ctx)

def semFvAppStep (recL : M0SemBinderList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : MBool → M0SemBinderList → DepSet → M0SemTermTrie → M0SemBinderList → M0ExprList → Option M0SemDepRes
  | .f, _, _, _, _, _ => some ((M0SemDepRes.err M0ErrKind.semArity))
  | .t, formals, retDeps, stt, ctx, args => do let bir ← (semFvBimgs? formals args stt ctx MM0Nat.z DepSet.z); (semFvAfterBimgsStep recL bir formals retDeps stt ctx)

def semFvContribsFvStep (recL : M0SemBinderList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : M0SemDepRes → DepSet → M0SemBinderList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes
  | (.err e), _, _, _, _, _, _, _ => some ((M0SemDepRes.err e))
  | (.ok fv), td, fRest, bimgs, bmask, stt, ctx, acc => do let bMask ← (semFvSelImgs? td bimgs); let sub := (dsAndnotFn fv bMask); let acc2 := (dsOrFn acc sub); (recL fRest bimgs bmask stt ctx acc2)

def semFvContribsRegStep (recE : M0SemTermTrie → M0SemBinderList → Option M0SemDepRes) (recL : M0SemBinderList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : MBool → DepSet → M0SemBinderList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes
  | .f, _, _, _, _, _, _, _ => some ((M0SemDepRes.err M0ErrKind.badBinderDeps))
  | .t, td, fRest, bimgs, bmask, stt, ctx, acc => do let dr ← (recE stt ctx); (semFvContribsFvStep recL dr td fRest bimgs bmask stt ctx acc)

def semFvTeStep (recL : M0SemBinderList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes) : M0TermEntry → M0SemTermTrie → M0SemBinderList → M0ExprList → Option M0SemDepRes
  | .absent, _, _, _ => some ((M0SemDepRes.err M0ErrKind.semUnknownTerm))
  | (.entry _ _ _ _ _ _), _, _, _ => some ((M0SemDepRes.err M0ErrKind.semUnknownTerm))
  | (.sem formals _ retDeps _ _), stt, ctx, args => do let okLen := (esLenEqSbsFn formals args); (semFvAppStep recL okLen formals retDeps stt ctx args)

mutual
def semFvM? : M0SemTermTrie → M0SemBinderList → M0Expr → Option M0SemDepRes
  | _, ctx, (.var idx) => do let ob ← (sbsNth? ctx idx); (semFvVar? ob idx)
  | stt, ctx, (.app tid args) => do let te := (sttGetFn stt tid); (semFvTeStep (fun _a0 _a1 _a2 _a3 _a4 _a5 => semFvContribs? _a0 args _a1 _a2 _a3 _a4 _a5) te stt ctx args)

def semFvContribs? : M0SemBinderList → M0ExprList → M0SemBImgList → DepSet → M0SemTermTrie → M0SemBinderList → DepSet → Option M0SemDepRes
  | .nil, .nil, _, _, _, _, acc => some ((M0SemDepRes.ok acc))
  | (.cons (.bound _) fRest), (.cons _ aRest), bimgs, bmask, stt, ctx, acc => (semFvContribs? fRest aRest bimgs bmask stt ctx acc)
  | (.cons (.reg _ td) fRest), (.cons a aRest), bimgs, bmask, stt, ctx, acc => do let okTd := (dsSubsetFn td bmask); (semFvContribsRegStep (fun _a0 _a1 => semFvM? _a0 _a1 a) (fun _a0 _a1 _a2 _a3 _a4 _a5 => semFvContribs? _a0 aRest _a1 _a2 _a3 _a4 _a5) okTd td fRest bimgs bmask stt ctx acc)
  | _, _, _, _, _, _, _ => none

end

def semFvAfterRet? (_x0 : MBool) (_x1 : M0SemBinderList) (_x2 : M0ExprList) (_x3 : M0SemBImgList) (_x4 : DepSet) (_x5 : DepSet) (_x6 : M0SemTermTrie) (_x7 : M0SemBinderList) : Option M0SemDepRes :=
  semFvAfterRetStep (fun _a0 _a1 _a2 _a3 _a4 _a5 => semFvContribs? _a0 _x2 _a1 _a2 _a3 _a4 _a5) _x0 _x1 _x3 _x4 _x5 _x6 _x7

def semFvAfterBimgs? (_x0 : M0SemBImgsRes) (_x1 : M0SemBinderList) (_x2 : M0ExprList) (_x3 : DepSet) (_x4 : M0SemTermTrie) (_x5 : M0SemBinderList) : Option M0SemDepRes :=
  semFvAfterBimgsStep (fun _a0 _a1 _a2 _a3 _a4 _a5 => semFvContribs? _a0 _x2 _a1 _a2 _a3 _a4 _a5) _x0 _x1 _x3 _x4 _x5

def semFvApp? (_x0 : MBool) (_x1 : M0SemBinderList) (_x2 : DepSet) (_x3 : M0SemTermTrie) (_x4 : M0SemBinderList) (_x5 : M0ExprList) : Option M0SemDepRes :=
  semFvAppStep (fun _a0 _a1 _a2 _a3 _a4 _a5 => semFvContribs? _a0 _x5 _a1 _a2 _a3 _a4 _a5) _x0 _x1 _x2 _x3 _x4 _x5

def semFvContribsFv? (_x0 : M0SemDepRes) (_x1 : DepSet) (_x2 : M0SemBinderList) (_x3 : M0ExprList) (_x4 : M0SemBImgList) (_x5 : DepSet) (_x6 : M0SemTermTrie) (_x7 : M0SemBinderList) (_x8 : DepSet) : Option M0SemDepRes :=
  semFvContribsFvStep (fun _a0 _a1 _a2 _a3 _a4 _a5 => semFvContribs? _a0 _x3 _a1 _a2 _a3 _a4 _a5) _x0 _x1 _x2 _x4 _x5 _x6 _x7 _x8

def semFvContribsReg? (_x0 : MBool) (_x1 : DepSet) (_x2 : M0Expr) (_x3 : M0SemBinderList) (_x4 : M0ExprList) (_x5 : M0SemBImgList) (_x6 : DepSet) (_x7 : M0SemTermTrie) (_x8 : M0SemBinderList) (_x9 : DepSet) : Option M0SemDepRes :=
  semFvContribsRegStep (fun _a0 _a1 => semFvM? _a0 _a1 _x2) (fun _a0 _a1 _a2 _a3 _a4 _a5 => semFvContribs? _a0 _x4 _a1 _a2 _a3 _a4 _a5) _x0 _x1 _x3 _x5 _x6 _x7 _x8 _x9

def semFvTe? (_x0 : M0TermEntry) (_x1 : M0SemTermTrie) (_x2 : M0SemBinderList) (_x3 : M0ExprList) : Option M0SemDepRes :=
  semFvTeStep (fun _a0 _a1 _a2 _a3 _a4 _a5 => semFvContribs? _a0 _x3 _a1 _a2 _a3 _a4 _a5) _x0 _x1 _x2 _x3

def semAdmitDef4? : MBool → M0SemTermTrie → M0SemBinderList → M0Thy → M0SemBinderList → MM0Nat → DepSet → M0NatList → M0Expr → MBool → Option M0ThyRes
  | .f, _, _, _, _, _, _, _, _, _ => some ((M0ThyRes.err M0ErrKind.typeMismatch))
  | .t, stt, fullCtx, t, args, retSort, retDeps, dummies, body, isLocal => do let fvr ← (semFvM? stt fullCtx body); let r := (semAdmitDef5Fn fvr t args retSort retDeps dummies body isLocal); some (r)

def semAdmitDef3? : M0SemTyped → M0SemTermTrie → M0SemBinderList → M0Thy → M0SemBinderList → MM0Nat → DepSet → M0NatList → M0Expr → MBool → Option M0ThyRes
  | (.err e), _, _, _, _, _, _, _, _, _ => some ((M0ThyRes.err e))
  | (.ok bsort _ _), stt, fullCtx, t, args, retSort, retDeps, dummies, body, isLocal => do let okS := (natEqFn bsort retSort); (semAdmitDef4? okS stt fullCtx t args retSort retDeps dummies body isLocal)

def semAdmitDef2? : M0BoolRes → M0Thy → M0SemBinderList → MM0Nat → DepSet → M0NatList → M0Expr → MBool → Option M0ThyRes
  | (.err e), _, _, _, _, _, _, _ => some ((M0ThyRes.err e))
  | .ok, (.thy st tt kt ht), args, retSort, retDeps, dummies, body, isLocal => do let dBinders := (sbsOfDummiesFn dummies); let fullCtx := (sbsAppendFn args dBinders); let stt := (semTtSnapFn tt); let tr ← (semInferM? stt fullCtx body); (semAdmitDef3? tr stt fullCtx (M0Thy.thy st tt kt ht) args retSort retDeps dummies body isLocal)

def semChkDumCFn : M0Cell → M0BoolRes
  | (.sortK (.sm _ .f _ .f)) => M0BoolRes.ok
  | (.sortK (.sm _ .t _ _)) => (M0BoolRes.err M0ErrKind.dummyStrict)
  | (.sortK (.sm _ .f _ .t)) => (M0BoolRes.err M0ErrKind.dummyFree)
  | .none => (M0BoolRes.err M0ErrKind.badDummySort)
  | (.slot _) => (M0BoolRes.err M0ErrKind.badDummySort)
  | (.uheap _) => (M0BoolRes.err M0ErrKind.badDummySort)
  | (.term _) => (M0BoolRes.err M0ErrKind.badDummySort)
  | (.thmK _) => (M0BoolRes.err M0ErrKind.badDummySort)

def semCheckDummyFn : M0Table → MM0Nat → M0BoolRes
  | st, s => let c := (tblGetFn st s); let r := (semChkDumCFn c); r

def semCheckDummiesGStep (recP : M0Table → M0BoolRes) : M0BoolRes → M0Table → M0BoolRes
  | (.err e), _ => (M0BoolRes.err e)
  | .ok, st => let r := (recP st); r

def semCheckDummiesFn : M0Table → M0NatList → M0BoolRes
  | _, .nil => M0BoolRes.ok
  | st, (.cons s rest) => let br := (semCheckDummyFn st s); let r := (semCheckDummiesGStep (fun _a0 => semCheckDummiesFn _a0 rest) br st); r

def semCheckDummiesGFn (_x0 : M0BoolRes) (_x1 : M0Table) (_x2 : M0NatList) : M0BoolRes :=
  semCheckDummiesGStep (fun _a0 => semCheckDummiesFn _a0 _x2) _x0 _x1

def semAdmitDef1? : M0BoolRes → M0Thy → M0SemBinderList → MM0Nat → DepSet → M0NatList → M0Expr → MBool → Option M0ThyRes
  | (.err e), _, _, _, _, _, _, _ => some ((M0ThyRes.err e))
  | .ok, (.thy st tt kt ht), args, retSort, retDeps, dummies, body, isLocal => do let br := (semCheckDummiesFn st dummies); (semAdmitDef2? br (M0Thy.thy st tt kt ht) args retSort retDeps dummies body isLocal)

def semCheckTermHdr2Fn : M0BoolRes → MBool → M0BoolRes
  | (.err e), _ => (M0BoolRes.err e)
  | .ok, .f => (M0BoolRes.err M0ErrKind.badBinderDeps)
  | .ok, .t => M0BoolRes.ok

def semCheckTermHdr1? : M0BoolRes → M0Table → M0SemBinderList → MM0Nat → DepSet → Option M0BoolRes
  | (.err e), _, _, _, _ => some ((M0BoolRes.err e))
  | .ok, st, args, retSort, retDeps => do let c := (tblGetFn st retSort); let brS := (mmbTermPrecheckSortFn c); let bm ← (sbsBoundMask? args MM0Nat.z); let okRd := (dsSubsetFn retDeps bm); let r := (semCheckTermHdr2Fn brS okRd); some (r)

def semCheckTermHdr? : M0Table → M0SemBinderList → MM0Nat → DepSet → Option M0BoolRes
  | st, args, retSort, retDeps => do let br ← (semCheckCtx? st args); (semCheckTermHdr1? br st args retSort retDeps)

def semAdmitDef? : M0Thy → M0SemBinderList → MM0Nat → DepSet → M0NatList → M0Expr → MBool → Option M0ThyRes
  | (.thy st tt kt ht), args, retSort, retDeps, dummies, body, isLocal => do let br ← (semCheckTermHdr? st args retSort retDeps); (semAdmitDef1? br (M0Thy.thy st tt kt ht) args retSort retDeps dummies body isLocal)

def semAdmitSortFn : M0Thy → M0SortMods → M0ThyRes
  | (.thy st tt kt ht), mods => let st2 := (tblPutFn st (M0Cell.sortK mods)); (M0ThyRes.ok (M0Thy.thy st2 tt kt ht))

def semAdmitTermGFn : M0BoolRes → M0Thy → M0SemBinderList → MM0Nat → DepSet → MBool → M0ThyRes
  | (.err e), _, _, _, _, _ => (M0ThyRes.err e)
  | .ok, (.thy st tt kt ht), args, retSort, retDeps, isLocal => let tt2 := (tblPutFn tt (M0Cell.term (M0TermEntry.sem args retSort retDeps M0DefBody.none isLocal))); (M0ThyRes.ok (M0Thy.thy st tt2 kt ht))

def semAdmitTerm? : M0Thy → M0SemBinderList → MM0Nat → DepSet → MBool → Option M0ThyRes
  | (.thy st tt kt ht), args, retSort, retDeps, isLocal => do let br ← (semCheckTermHdr? st args retSort retDeps); let r := (semAdmitTermGFn br (M0Thy.thy st tt kt ht) args retSort retDeps isLocal); some (r)

def semAppStepRFn : M0SemArgsDepRes → MM0Nat → M0SemTyped
  | (.err e), _ => (M0SemTyped.err e)
  | (.ok vars _), retSort => (M0SemTyped.ok retSort MBool.f vars)

def semCheckArgsInfoConsFn : M0Expr → M0SemArgsDepRes → M0SemArgsDepRes
  | _, (.err err) => (M0SemArgsDepRes.err err)
  | e, (.ok vars es) => (M0SemArgsDepRes.ok vars (M0ExprList.cons e es))

def semCheckArgsInfoStepStep (recP : M0SemArgInfoList → DepSet → Option M0SemArgsDepRes) : MBool → M0Expr → DepSet → M0SemArgInfoList → DepSet → Option M0SemArgsDepRes
  | .f, _, _, _, _ => some ((M0SemArgsDepRes.err M0ErrKind.typeMismatch))
  | .t, e, vars, iRest, acc => do let acc2 := (dsOrFn acc vars); let r1 ← (recP iRest acc2); let r := (semCheckArgsInfoConsFn e r1); some (r)

def semCheckArgsInfoGo? : M0SemBinderList → M0SemArgInfoList → DepSet → Option M0SemArgsDepRes
  | .nil, .nil, acc => some ((M0SemArgsDepRes.ok acc M0ExprList.nil))
  | (.cons b fRest), (.cons (.sai e s bnd vars) iRest), acc => do let okFit := (semFitsBinderFn b (M0SemArgInfo.sai e s bnd vars)); (semCheckArgsInfoStepStep (fun _a0 _a1 => semCheckArgsInfoGo? fRest _a0 _a1) okFit e vars iRest acc)
  | _, _, _ => none

def semCheckArgsInfoStep? (_x0 : MBool) (_x1 : M0Expr) (_x2 : DepSet) (_x3 : M0SemBinderList) (_x4 : M0SemArgInfoList) (_x5 : DepSet) : Option M0SemArgsDepRes :=
  semCheckArgsInfoStepStep (fun _a0 _a1 => semCheckArgsInfoGo? _x3 _a0 _a1) _x0 _x1 _x2 _x4 _x5

def semCheckArgsInfoG? : MBool → M0SemBinderList → M0SemArgInfoList → Option M0SemArgsDepRes
  | .f, _, _ => some ((M0SemArgsDepRes.err M0ErrKind.semArity))
  | .t, formals, infos => (semCheckArgsInfoGo? formals infos DepSet.z)

def semCheckArgsInfo? : M0SemBinderList → M0SemArgInfoList → Option M0SemArgsDepRes
  | formals, infos => do let okLen := (saisLenEqSbsFn formals infos); (semCheckArgsInfoG? okLen formals infos)

def semAppStepC? : M0Cell → M0SemArgInfoList → Option M0SemTyped
  | (.term (.sem formals retSort _ _ _)), infos => do let sadr ← (semCheckArgsInfo? formals infos); let r := (semAppStepRFn sadr retSort); some (r)
  | (.term .absent), _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))
  | (.term (.entry _ _ _ _ _ _)), _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))
  | .none, _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))
  | (.slot _), _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))
  | (.uheap _), _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))
  | (.sortK _), _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))
  | (.thmK _), _ => some ((M0SemTyped.err M0ErrKind.semUnknownTerm))

def semAppStep? : M0Table → MM0Nat → M0SemArgInfoList → Option M0SemTyped
  | tt, tid, infos => do let c := (tblGetFn tt tid); (semAppStepC? c infos)

def semCfdChkStep (recP : M0SemBinderList → M0NatList → DepSet → Option M0BoolRes) : MBool → MBool → DepSet → M0SemBinderList → M0NatList → DepSet → Option M0BoolRes
  | .f, _, _, _, _, _ => some ((M0BoolRes.err M0ErrKind.semUnfoldSort))
  | .t, .f, _, _, _, _ => some ((M0BoolRes.err M0ErrKind.semUnfoldFresh))
  | .t, .t, pbit, ctx, iRest, usedVars => do let used2 := (dsOrFn usedVars pbit); (recP ctx iRest used2)

def semCfdObStep (recP : M0SemBinderList → M0NatList → DepSet → Option M0BoolRes) : M0OptBinder → MM0Nat → MM0Nat → M0SemBinderList → M0NatList → DepSet → Option M0BoolRes
  | .none, _, _, _, _, _ => some ((M0BoolRes.err M0ErrKind.semUnfoldSort))
  | (.some (.reg _ _)), _, _, _, _, _ => some ((M0BoolRes.err M0ErrKind.semUnfoldSort))
  | (.some (.bound s)), dsort, p, ctx, iRest, usedVars => do let okS := (natEqFn s dsort); let pbit ← (dsSingle? p); let okF := (dsDisjointFn usedVars pbit); (semCfdChkStep recP okS okF pbit ctx iRest usedVars)

def semCfdGo? : M0SemBinderList → M0NatList → M0NatList → DepSet → Option M0BoolRes
  | _, .nil, .nil, _ => some (M0BoolRes.ok)
  | ctx, (.cons dsort dRest), (.cons p iRest), usedVars => do let ob ← (sbsNth? ctx p); (semCfdObStep (fun _a0 _a1 _a2 => semCfdGo? _a0 dRest _a1 _a2) ob dsort p ctx iRest usedVars)
  | _, _, _, _ => none

def semCfdChk? (_x0 : MBool) (_x1 : MBool) (_x2 : DepSet) (_x3 : M0SemBinderList) (_x4 : M0NatList) (_x5 : M0NatList) (_x6 : DepSet) : Option M0BoolRes :=
  semCfdChkStep (fun _a0 _a1 _a2 => semCfdGo? _a0 _x4 _a1 _a2) _x0 _x1 _x2 _x3 _x5 _x6

def semCfdOb? (_x0 : M0OptBinder) (_x1 : MM0Nat) (_x2 : MM0Nat) (_x3 : M0SemBinderList) (_x4 : M0NatList) (_x5 : M0NatList) (_x6 : DepSet) : Option M0BoolRes :=
  semCfdObStep (fun _a0 _a1 _a2 => semCfdGo? _a0 _x4 _a1 _a2) _x0 _x1 _x2 _x3 _x5 _x6

def semCfdLen? : MBool → M0SemBinderList → M0NatList → M0NatList → DepSet → Option M0BoolRes
  | .f, _, _, _, _ => some ((M0BoolRes.err M0ErrKind.semUnfoldDummies))
  | .t, ctx, dummies, imgs, usedVars => (semCfdGo? ctx dummies imgs usedVars)

def semCheckAdmissibleInfosGFn : MBool → DepSet → M0ExprList → M0SemArgsDepRes
  | .f, _, _ => (M0SemArgsDepRes.err M0ErrKind.dv)
  | .t, vars, es => (M0SemArgsDepRes.ok vars es)

def semDvPairBndFn : MBool → DepSet → DepSet → MBool
  | .t, _, _ => MBool.t
  | .f, tbBit, vars => let r := (dsDisjointFn tbBit vars); r

def semDvPairRegFn : MBool → DepSet → DepSet → MBool
  | .f, _, _ => MBool.t
  | .t, tbBit, vars => let r := (dsDisjointFn tbBit vars); r

def semDvPair? : MM0Nat → DepSet → M0SemEntry → Option MBool
  | fbPos, tbBit, (.sae (.bound _) (.sai _ _ _ vars) pos) => do let same := (natEqFn pos fbPos); let r := (semDvPairBndFn same tbBit vars); some (r)
  | fbPos, tbBit, (.sae (.reg _ deps) (.sai _ _ _ vars) _) => do let fbBit ← (dsSingle? fbPos); let miss := (dsDisjointFn deps fbBit); let r := (semDvPairRegFn miss tbBit vars); some (r)

def semDvRow? : MM0Nat → DepSet → M0SemEntryList → Option MBool
  | _, _, .nil => some (MBool.t)
  | fbPos, tbBit, (.cons h rest) => do let ok1 ← (semDvPair? fbPos tbBit h); let ok2 ← (semDvRow? fbPos tbBit rest); let r := (boolAndFn ok1 ok2); some (r)

def semDvAll? : M0SemEntryList → M0SemEntryList → Option MBool
  | .nil, _ => some (MBool.t)
  | (.cons (.sae (.reg _ _) _ _) rest), all => (semDvAll? rest all)
  | (.cons (.sae (.bound _) (.sai (.var x) _ _ _) pos) rest), all => do let xBit ← (dsSingle? x); let ok1 ← (semDvRow? pos xBit all); let ok2 ← (semDvAll? rest all); let r := (boolAndFn ok1 ok2); some (r)
  | (.cons (.sae (.bound _) (.sai (.app _ _) _ _ _) _) _), _ => some (MBool.f)

def semZipEntries? : M0SemBinderList → M0SemArgInfoList → MM0Nat → Option M0SemEntryList
  | .nil, .nil, _ => some (M0SemEntryList.nil)
  | (.cons b fRest), (.cons info iRest), pos => do let pos2 := (natIncFn pos); let tail ← (semZipEntries? fRest iRest pos2); some ((M0SemEntryList.cons (M0SemEntry.sae b info pos) tail))
  | _, _, _ => none

def semCheckAdmissibleInfosDv? : M0SemArgsDepRes → M0SemBinderList → M0SemArgInfoList → Option M0SemArgsDepRes
  | (.err e), _, _ => some ((M0SemArgsDepRes.err e))
  | (.ok vars es), formals, infos => do let entries ← (semZipEntries? formals infos MM0Nat.z); let okDv ← (semDvAll? entries entries); let r := (semCheckAdmissibleInfosGFn okDv vars es); some (r)

def semCheckAdmissibleInfos? : M0SemBinderList → M0SemArgInfoList → Option M0SemArgsDepRes
  | formals, infos => do let sadr ← (semCheckArgsInfo? formals infos); (semCheckAdmissibleInfosDv? sadr formals infos)

def semCheckClaimGFn : MBool → M0Expr → Deps → M0SemRowRes
  | .f, _, _ => (M0SemRowRes.err M0ErrKind.semClaimMismatch)
  | .t, concl, d => (M0SemRowRes.ok concl d)

def semCheckClaimFn : M0Expr → M0OptExpr → Deps → M0SemRowRes
  | concl, .none, d => (M0SemRowRes.ok concl d)
  | concl, (.some cl), d => let eq := (exprEqFn cl concl); let r := (semCheckClaimGFn eq concl d); r

def semCheckFreshDummies? : M0SemBinderList → M0NatList → M0NatList → DepSet → Option M0BoolRes
  | ctx, dummies, imgs, usedVars => do let okLen := (nlLenEqFn dummies imgs); (semCfdLen? okLen ctx dummies imgs usedVars)

def semCheckStmtInfoGFn : MBool → MBool → M0BoolRes
  | .f, _ => (M0BoolRes.err M0ErrKind.notProvable)
  | .t, .f => (M0BoolRes.err M0ErrKind.semStmtDummy)
  | .t, .t => M0BoolRes.ok

def semCheckStmtInfo? : M0Table → MM0Nat → MM0Nat → DepSet → Option M0BoolRes
  | st, nordinary, sort_, vars => do let c := (tblGetFn st sort_); let okP := (mmbSortProvableFn c); let okD ← (dsBelow? vars nordinary); let r := (semCheckStmtInfoGFn okP okD); some (r)

def semConvCheckArgs4Fn : M0Expr → M0Expr → M0SemCongRes → M0SemCongRes
  | _, _, (.err e) => (M0SemCongRes.err e)
  | l, r0, (.ok ls rs) => (M0SemCongRes.ok (M0ExprList.cons l ls) (M0ExprList.cons r0 rs))

def semConvCheckCong2Fn : M0SemCongRes → MM0Nat → MM0Nat → M0SemConvRes
  | (.err e), _, _ => (M0SemConvRes.err e)
  | (.ok ls rs), tid, retSort => (M0SemConvRes.ok (M0Expr.app tid ls) (M0Expr.app tid rs) retSort)

def semConvCheckReflFn : M0Expr → M0SemTyped → M0SemConvRes
  | _, (.err err) => (M0SemConvRes.err err)
  | e, (.ok s _ _) => (M0SemConvRes.ok e e s)

def semConvCheckSymmFn : M0SemConvRes → M0SemConvRes
  | (.err e) => (M0SemConvRes.err e)
  | (.ok l r s) => (M0SemConvRes.ok r l s)

def semConvTransGFn : MBool → M0Expr → M0Expr → MM0Nat → M0SemConvRes
  | .f, _, _, _ => (M0SemConvRes.err M0ErrKind.semTrans)
  | .t, l1, r2, s1 => (M0SemConvRes.ok l1 r2 s1)

def semConvTransStepFn : M0Expr → M0Expr → MM0Nat → M0Expr → M0Expr → MM0Nat → M0SemConvRes
  | l1, r1, s1, l2, r2, s2 => let eqE := (exprEqFn r1 l2); let eqS := (natEqFn s1 s2); let ok := (boolAndFn eqE eqS); let r := (semConvTransGFn ok l1 r2 s1); r

def semConvCheckT2Fn : M0Expr → M0Expr → MM0Nat → M0SemConvRes → M0SemConvRes
  | _, _, _, (.err e) => (M0SemConvRes.err e)
  | l1, r1, s1, (.ok l2 r2 s2) => let r := (semConvTransStepFn l1 r1 s1 l2 r2 s2); r

def semConvCheckUnf4Fn : MBool → M0Expr → M0Expr → MM0Nat → M0SemConvRes
  | .f, _, _, _ => (M0SemConvRes.err M0ErrKind.typeMismatch)
  | .t, l, rhs, s => (M0SemConvRes.ok l rhs s)

def semConvCheckUnf3Fn : M0Expr → M0Expr → MM0Nat → M0SemTyped → M0SemConvRes
  | _, _, _, (.err e) => (M0SemConvRes.err e)
  | l, rhs, s, (.ok rs _ _) => let ok := (natEqFn rs s); let r := (semConvCheckUnf4Fn ok l rhs s); r

def semConvCheckUnf2? : M0SemConvRes → M0SemTermTrie → M0SemBinderList → Option M0SemConvRes
  | (.err e), _, _ => some ((M0SemConvRes.err e))
  | (.ok l rhs s), stt, ctx => do let tr ← (semInferM? stt ctx rhs); let r := (semConvCheckUnf3Fn l rhs s tr); some (r)

def semConvUnfold3Fn : M0SemExprRes → MM0Nat → MM0Nat → M0ExprList → M0SemConvRes
  | (.err e), _, _, _ => (M0SemConvRes.err e)
  | (.ok rhs), tid, retSort, es => (M0SemConvRes.ok (M0Expr.app tid es) rhs retSort)

def semSubstAppFn : MM0Nat → M0SemExprsRes → M0SemExprRes
  | _, (.err e) => (M0SemExprRes.err e)
  | tid, (.ok args2) => (M0SemExprRes.ok (M0Expr.app tid args2))

def semSubstList2Fn : M0Expr → M0SemExprsRes → M0SemExprsRes
  | _, (.err e) => (M0SemExprsRes.err e)
  | h2, (.ok t2) => (M0SemExprsRes.ok (M0ExprList.cons h2 t2))

def semSubstVarFn : M0OptExpr → M0SemExprRes
  | .none => (M0SemExprRes.err M0ErrKind.semUnknownVar)
  | (.some e) => (M0SemExprRes.ok e)

def semSubstList1Step (recL : M0ExprList → Option M0SemExprsRes) : M0SemExprRes → M0ExprList → Option M0SemExprsRes
  | (.err e), _ => some ((M0SemExprsRes.err e))
  | (.ok h2), vals => do let sr ← (recL vals); let r := (semSubstList2Fn h2 sr); some (r)

mutual
def semSubst? : M0ExprList → M0Expr → Option M0SemExprRes
  | vals, (.var idx) => do let oe ← (esNth? vals idx); let r := (semSubstVarFn oe); some (r)
  | vals, (.app tid args) => do let sr ← (semSubstList? vals args); let r := (semSubstAppFn tid sr); some (r)

def semSubstList? : M0ExprList → M0ExprList → Option M0SemExprsRes
  | _, .nil => some ((M0SemExprsRes.ok M0ExprList.nil))
  | vals, (.cons h rest) => do let r1 ← (semSubst? vals h); (semSubstList1Step (fun _a0 => semSubstList? _a0 rest) r1 vals)

end

def semSubstList1? (_x0 : M0SemExprRes) (_x1 : M0ExprList) (_x2 : M0ExprList) : Option M0SemExprsRes :=
  semSubstList1Step (fun _a0 => semSubstList? _a0 _x2) _x0 _x1

def semConvUnfold2? : M0BoolRes → MM0Nat → MM0Nat → M0ExprList → M0Expr → M0NatList → Option M0SemConvRes
  | (.err e), _, _, _, _, _ => some ((M0SemConvRes.err e))
  | .ok, tid, retSort, es, body, imgs => do let imgEs := (nlMapVarFn imgs); let vals := (esAppendFn es imgEs); let ser ← (semSubst? vals body); let r := (semConvUnfold3Fn ser tid retSort es); some (r)

def semConvUnfold1? : M0SemArgsDepRes → M0SemBinderList → MM0Nat → MM0Nat → M0NatList → M0Expr → M0NatList → Option M0SemConvRes
  | (.err e), _, _, _, _, _, _ => some ((M0SemConvRes.err e))
  | (.ok vars es), ctx, tid, retSort, dummies, body, imgs => do let br ← (semCheckFreshDummies? ctx dummies imgs vars); (semConvUnfold2? br tid retSort es body imgs)

def semConvUnfoldTe? : M0TermEntry → M0SemBinderList → MM0Nat → M0SemArgInfoList → M0NatList → Option M0SemConvRes
  | .absent, _, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.entry _ _ _ _ _ _), _, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.sem _ _ _ .none _), _, _, _, _ => some ((M0SemConvRes.err M0ErrKind.notDef))
  | (.sem formals retSort _ (.some dummies body) _), ctx, tid, argInfos, imgs => do let sadr ← (semCheckArgsInfo? formals argInfos); (semConvUnfold1? sadr ctx tid retSort dummies body imgs)

def semConvCheckUnf1? : M0SemInfosRes → M0TermEntry → M0SemTermTrie → M0SemBinderList → MM0Nat → M0NatList → Option M0SemConvRes
  | (.err e), _, _, _, _, _ => some ((M0SemConvRes.err e))
  | (.ok infos), te, stt, ctx, tid, imgs => do let cr ← (semConvUnfoldTe? te ctx tid infos imgs); (semConvCheckUnf2? cr stt ctx)

def semInferList2Fn : M0SemArgInfo → M0SemInfosRes → M0SemInfosRes
  | _, (.err err) => (M0SemInfosRes.err err)
  | info, (.ok infos) => (M0SemInfosRes.ok (M0SemArgInfoList.cons info infos))

def semInferList1Step (recP : M0SemTermTrie → M0SemBinderList → Option M0SemInfosRes) : M0SemTyped → M0Expr → M0SemTermTrie → M0SemBinderList → Option M0SemInfosRes
  | (.err err), _, _, _ => some ((M0SemInfosRes.err err))
  | (.ok s bnd vars), e, stt, ctx => do let ir ← (recP stt ctx); let r := (semInferList2Fn (M0SemArgInfo.sai e s bnd vars) ir); some (r)

def semInferListM? : M0SemTermTrie → M0SemBinderList → M0ExprList → Option M0SemInfosRes
  | _, _, .nil => some ((M0SemInfosRes.ok M0SemArgInfoList.nil))
  | stt, ctx, (.cons e rest) => do let tr ← (semInferM? stt ctx e); (semInferList1Step (fun _a0 _a1 => semInferListM? _a0 _a1 rest) tr e stt ctx)

def semInferList1? (_x0 : M0SemTyped) (_x1 : M0Expr) (_x2 : M0ExprList) (_x3 : M0SemTermTrie) (_x4 : M0SemBinderList) : Option M0SemInfosRes :=
  semInferList1Step (fun _a0 _a1 => semInferListM? _a0 _a1 _x2) _x0 _x1 _x3 _x4

def semConvCheckArgs3Step (recL : M0SemTermTrie → M0SemBinderList → M0SemBinderList → Option M0SemCongRes) : MBool → M0Expr → M0Expr → M0SemBinderList → M0SemTermTrie → M0SemBinderList → Option M0SemCongRes
  | .f, _, _, _, _, _ => some ((M0SemCongRes.err M0ErrKind.typeMismatch))
  | .t, l, r0, fRest, stt, ctx => do let cgr ← (recL stt ctx fRest); let res := (semConvCheckArgs4Fn l r0 cgr); some (res)

def semConvCheckArgs2Step (recL : M0SemTermTrie → M0SemBinderList → M0SemBinderList → Option M0SemCongRes) : M0Expr → M0Expr → MM0Nat → M0SemTyped → M0SemTyped → M0SemBinder → M0SemBinderList → M0SemTermTrie → M0SemBinderList → Option M0SemCongRes
  | _, _, _, (.err e), _, _, _, _, _ => some ((M0SemCongRes.err e))
  | _, _, _, (.ok _ _ _), (.err e), _, _, _, _ => some ((M0SemCongRes.err e))
  | l, r0, s, (.ok sl bl vl), (.ok sr br vr), b, fRest, stt, ctx => do let okS := (natEqFn s sl); let okL := (semFitsBinderFn b (M0SemArgInfo.sai l sl bl vl)); let okR := (semFitsBinderFn b (M0SemArgInfo.sai r0 sr br vr)); let okSL := (boolAndFn okS okL); let ok := (boolAndFn okSL okR); (semConvCheckArgs3Step recL ok l r0 fRest stt ctx)

def semConvCheckArgs1Step (recL : M0SemTermTrie → M0SemBinderList → M0SemBinderList → Option M0SemCongRes) : M0SemConvRes → M0SemBinder → M0SemBinderList → M0SemTermTrie → M0SemBinderList → Option M0SemCongRes
  | (.err e), _, _, _, _ => some ((M0SemCongRes.err e))
  | (.ok l r0 s), b, fRest, stt, ctx => do let tl ← (semInferM? stt ctx l); let tr ← (semInferM? stt ctx r0); (semConvCheckArgs2Step recL l r0 s tl tr b fRest stt ctx)

def semConvCheckCongStep (recL : M0SemTermTrie → M0SemBinderList → M0SemBinderList → Option M0SemCongRes) : M0TermEntry → MM0Nat → M0SemTermTrie → M0SemBinderList → Option M0SemConvRes
  | .absent, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.entry _ _ _ _ _ _), _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.sem formals retSort _ _ _), tid, stt, ctx => do let cgr ← (recL stt ctx formals); let r := (semConvCheckCong2Fn cgr tid retSort); some (r)

def semConvCheckT1Step (recE : M0SemTermTrie → M0SemBinderList → Option M0SemConvRes) : M0SemConvRes → M0SemTermTrie → M0SemBinderList → Option M0SemConvRes
  | (.err e), _, _ => some ((M0SemConvRes.err e))
  | (.ok l1 r1 s1), stt, ctx => do let cr2 ← (recE stt ctx); let r := (semConvCheckT2Fn l1 r1 s1 cr2); some (r)

mutual
def semConvCheckM? : M0SemTermTrie → M0SemBinderList → M0Conv → Option M0SemConvRes
  | stt, ctx, (.refl e) => do let tr ← (semInferM? stt ctx e); let r := (semConvCheckReflFn e tr); some (r)
  | stt, ctx, (.symm c) => do let cr ← (semConvCheckM? stt ctx c); let r := (semConvCheckSymmFn cr); some (r)
  | stt, ctx, (.trans c1 c2) => do let cr1 ← (semConvCheckM? stt ctx c1); (semConvCheckT1Step (fun _a0 _a1 => semConvCheckM? _a0 _a1 c2) cr1 stt ctx)
  | stt, ctx, (.cong tid cs) => do let te := (sttGetFn stt tid); (semConvCheckCongStep (fun _a0 _a1 _a2 => semConvCheckArgsM? _a0 _a1 cs _a2) te tid stt ctx)
  | stt, ctx, (.unfold tid args imgs) => do let te := (sttGetFn stt tid); let ir ← (semInferListM? stt ctx args); (semConvCheckUnf1? ir te stt ctx tid imgs)

def semConvCheckArgsM? : M0SemTermTrie → M0SemBinderList → M0ConvList → M0SemBinderList → Option M0SemCongRes
  | _, _, .nil, .nil => some ((M0SemCongRes.ok M0ExprList.nil M0ExprList.nil))
  | _, _, .nil, (.cons _ _) => some ((M0SemCongRes.err M0ErrKind.semArity))
  | _, _, (.cons _ _), .nil => some ((M0SemCongRes.err M0ErrKind.semArity))
  | stt, ctx, (.cons c cRest), (.cons b fRest) => do let cr ← (semConvCheckM? stt ctx c); (semConvCheckArgs1Step (fun _a0 _a1 _a2 => semConvCheckArgsM? _a0 _a1 cRest _a2) cr b fRest stt ctx)

end

def semConvCheckArgs3? (_x0 : MBool) (_x1 : M0Expr) (_x2 : M0Expr) (_x3 : M0ConvList) (_x4 : M0SemBinderList) (_x5 : M0SemTermTrie) (_x6 : M0SemBinderList) : Option M0SemCongRes :=
  semConvCheckArgs3Step (fun _a0 _a1 _a2 => semConvCheckArgsM? _a0 _a1 _x3 _a2) _x0 _x1 _x2 _x4 _x5 _x6

def semConvCheckArgs2? (_x0 : M0Expr) (_x1 : M0Expr) (_x2 : MM0Nat) (_x3 : M0SemTyped) (_x4 : M0SemTyped) (_x5 : M0SemBinder) (_x6 : M0ConvList) (_x7 : M0SemBinderList) (_x8 : M0SemTermTrie) (_x9 : M0SemBinderList) : Option M0SemCongRes :=
  semConvCheckArgs2Step (fun _a0 _a1 _a2 => semConvCheckArgsM? _a0 _a1 _x6 _a2) _x0 _x1 _x2 _x3 _x4 _x5 _x7 _x8 _x9

def semConvCheckArgs1? (_x0 : M0SemConvRes) (_x1 : M0SemBinder) (_x2 : M0ConvList) (_x3 : M0SemBinderList) (_x4 : M0SemTermTrie) (_x5 : M0SemBinderList) : Option M0SemCongRes :=
  semConvCheckArgs1Step (fun _a0 _a1 _a2 => semConvCheckArgsM? _a0 _a1 _x2 _a2) _x0 _x1 _x3 _x4 _x5

def semConvCheckCong? (_x0 : M0TermEntry) (_x1 : MM0Nat) (_x2 : M0SemTermTrie) (_x3 : M0SemBinderList) (_x4 : M0ConvList) : Option M0SemConvRes :=
  semConvCheckCongStep (fun _a0 _a1 _a2 => semConvCheckArgsM? _a0 _a1 _x4 _a2) _x0 _x1 _x2 _x3

def semConvCheckT1? (_x0 : M0SemConvRes) (_x1 : M0SemTermTrie) (_x2 : M0SemBinderList) (_x3 : M0Conv) : Option M0SemConvRes :=
  semConvCheckT1Step (fun _a0 _a1 => semConvCheckM? _a0 _a1 _x3) _x0 _x1 _x2

def semConvCheck? : M0Thy → M0SemBinderList → M0Conv → Option M0SemConvRes
  | (.thy _ tt _ _), ctx, c => do let stt := (semTtSnapFn tt); (semConvCheckM? stt ctx c)

def semConvCongStepRFn : M0SemArgsDepRes → MM0Nat → M0ExprList → MM0Nat → M0SemConvRes
  | (.err e), _, _, _ => (M0SemConvRes.err e)
  | (.ok _ rs), tid, ls, retSort => (M0SemConvRes.ok (M0Expr.app tid ls) (M0Expr.app tid rs) retSort)

def semConvCongStepL? : M0SemArgsDepRes → M0SemBinderList → MM0Nat → MM0Nat → M0SemArgInfoList → Option M0SemConvRes
  | (.err e), _, _, _, _ => some ((M0SemConvRes.err e))
  | (.ok _ ls), formals, retSort, tid, rightInfos => do let sr ← (semCheckArgsInfo? formals rightInfos); let r := (semConvCongStepRFn sr tid ls retSort); some (r)

def semConvCongStepC? : M0Cell → MM0Nat → M0SemArgInfoList → M0SemArgInfoList → Option M0SemConvRes
  | (.term (.sem formals retSort _ _ _)), tid, leftInfos, rightInfos => do let sl ← (semCheckArgsInfo? formals leftInfos); (semConvCongStepL? sl formals retSort tid rightInfos)
  | (.term .absent), _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.term (.entry _ _ _ _ _ _)), _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | .none, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.slot _), _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.uheap _), _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.sortK _), _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.thmK _), _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))

def semConvCongStep? : M0Table → MM0Nat → M0SemArgInfoList → M0SemArgInfoList → Option M0SemConvRes
  | tt, tid, leftInfos, rightInfos => do let c := (tblGetFn tt tid); (semConvCongStepC? c tid leftInfos rightInfos)

def semConvReflStepFn : M0Expr → MM0Nat → M0SemConvRes
  | e, s => (M0SemConvRes.ok e e s)

def semConvSymmStepFn : M0Expr → M0Expr → MM0Nat → M0SemConvRes
  | l, r, s => (M0SemConvRes.ok r l s)

def semConvUnfoldStepC? : M0Cell → M0SemBinderList → MM0Nat → M0SemArgInfoList → M0NatList → Option M0SemConvRes
  | (.term te), ctx, tid, argInfos, imgs => (semConvUnfoldTe? te ctx tid argInfos imgs)
  | .none, _, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.slot _), _, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.uheap _), _, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.sortK _), _, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))
  | (.thmK _), _, _, _, _ => some ((M0SemConvRes.err M0ErrKind.semUnknownTerm))

def semConvUnfoldStep? : M0Table → M0SemBinderList → MM0Nat → M0SemArgInfoList → M0NatList → Option M0SemConvRes
  | tt, ctx, tid, argInfos, imgs => do let c := (tblGetFn tt tid); (semConvUnfoldStepC? c ctx tid argInfos imgs)

def semFv? : M0Thy → M0SemBinderList → M0Expr → Option M0SemDepRes
  | (.thy _ tt _ _), ctx, e => do let stt := (semTtSnapFn tt); (semFvM? stt ctx e)

def semInfer? : M0Thy → M0SemBinderList → M0Expr → Option M0SemTyped
  | (.thy _ tt _ _), ctx, e => do let stt := (semTtSnapFn tt); (semInferM? stt ctx e)

def semMatchHyps2Step (recP : M0ExprList → M0ExprList → Option M0BoolRes) : MBool → M0ExprList → M0ExprList → Option M0BoolRes
  | .f, _, _ => some ((M0BoolRes.err M0ErrKind.semParentMismatch))
  | .t, argEs, pRest => (recP argEs pRest)

def semMatchHyps1Step (recP : M0ExprList → M0ExprList → Option M0BoolRes) : M0SemExprRes → M0Expr → M0ExprList → M0ExprList → Option M0BoolRes
  | (.err e), _, _, _ => some ((M0BoolRes.err e))
  | (.ok want), p, argEs, pRest => do let eq := (exprEqFn p want); (semMatchHyps2Step recP eq argEs pRest)

def semMatchHyps? : M0ExprList → M0ExprList → M0ExprList → Option M0BoolRes
  | _, .nil, .nil => some (M0BoolRes.ok)
  | argEs, (.cons h tRest), (.cons p pRest) => do let ser ← (semSubst? argEs h); (semMatchHyps1Step (fun _a0 _a1 => semMatchHyps? _a0 tRest _a1) ser p argEs pRest)
  | _, _, _ => none

def semMatchHyps2? (_x0 : MBool) (_x1 : M0ExprList) (_x2 : M0ExprList) (_x3 : M0ExprList) : Option M0BoolRes :=
  semMatchHyps2Step (fun _a0 _a1 => semMatchHyps? _a0 _x2 _a1) _x0 _x1 _x3

def semMatchHyps1? (_x0 : M0SemExprRes) (_x1 : M0Expr) (_x2 : M0ExprList) (_x3 : M0ExprList) (_x4 : M0ExprList) : Option M0BoolRes :=
  semMatchHyps1Step (fun _a0 _a1 => semMatchHyps? _a0 _x3 _a1) _x0 _x1 _x2 _x4

def semRowConvStepGFn : MBool → M0Expr → Deps → M0OptExpr → M0SemRowRes
  | .f, _, _, _ => (M0SemRowRes.err M0ErrKind.semConvParent)
  | .t, right, parentDeps, optClaim => let r := (semCheckClaimFn right optClaim parentDeps); r

def semRowConvStepFn : M0Expr → M0Expr → M0Expr → Deps → M0OptExpr → M0SemRowRes
  | left, right, parentConcl, parentDeps, optClaim => let eq := (exprEqFn parentConcl left); let r := (semRowConvStepGFn eq right parentDeps optClaim); r

def semProofCheckConv2Fn : M0Expr → M0Expr → M0SemRowRes → M0SemRowRes
  | _, _, (.err e) => (M0SemRowRes.err e)
  | l, rhs, (.ok pc pd) => let r := (semRowConvStepFn l rhs pc pd M0OptExpr.none); r

def semProofCheckList2Fn : M0Expr → Deps → M0SemPwsRes → M0SemPwsRes
  | _, _, (.err e) => (M0SemPwsRes.err e)
  | c, d, (.ok cs ds) => let d2 := (depsUnionFn d ds); (M0SemPwsRes.ok (M0ExprList.cons c cs) d2)

def semRowThmStep4Fn : M0SemExprRes → Deps → M0OptExpr → M0SemRowRes
  | (.err e), _, _ => (M0SemRowRes.err e)
  | (.ok concl), totalDeps, optClaim => let r := (semCheckClaimFn concl optClaim totalDeps); r

def semRowThmStep3? : M0BoolRes → M0ExprList → M0Expr → Deps → M0OptExpr → Option M0SemRowRes
  | (.err e), _, _, _, _ => some ((M0SemRowRes.err e))
  | .ok, argEs, thmConcl, totalDeps, optClaim => do let ser ← (semSubst? argEs thmConcl); let r := (semRowThmStep4Fn ser totalDeps optClaim); some (r)

def semRowThmStep2? : MBool → M0ExprList → M0ExprList → M0Expr → Deps → M0ExprList → Deps → M0OptExpr → Option M0SemRowRes
  | .f, _, _, _, _, _, _, _ => some ((M0SemRowRes.err M0ErrKind.semArity))
  | .t, argEs, thmHyps, thmConcl, thmDeps, parentConcls, parentDeps, optClaim => do let br ← (semMatchHyps? argEs thmHyps parentConcls); let totalDeps := (depsUnionFn thmDeps parentDeps); (semRowThmStep3? br argEs thmConcl totalDeps optClaim)

def semRowThmStep1? : M0SemArgsDepRes → M0ExprList → M0Expr → Deps → M0ExprList → Deps → M0OptExpr → Option M0SemRowRes
  | (.err e), _, _, _, _, _, _ => some ((M0SemRowRes.err e))
  | (.ok _ argEs), thmHyps, thmConcl, thmDeps, parentConcls, parentDeps, optClaim => do let okLen := (esLenEqFn thmHyps parentConcls); (semRowThmStep2? okLen argEs thmHyps thmConcl thmDeps parentConcls parentDeps optClaim)

def semRowThmStepC? : M0Cell → M0SemArgInfoList → M0ExprList → Deps → M0OptExpr → Option M0SemRowRes
  | (.thmK (.sem formals thmHyps thmConcl _ thmDeps _)), argInfos, parentConcls, parentDeps, optClaim => do let sadr ← (semCheckAdmissibleInfos? formals argInfos); (semRowThmStep1? sadr thmHyps thmConcl thmDeps parentConcls parentDeps optClaim)
  | (.thmK .absent), _, _, _, _ => some ((M0SemRowRes.err M0ErrKind.semUnknownThm))
  | (.thmK (.entry _ _ _ _ _ _)), _, _, _, _ => some ((M0SemRowRes.err M0ErrKind.semUnknownThm))
  | .none, _, _, _, _ => some ((M0SemRowRes.err M0ErrKind.semUnknownThm))
  | (.slot _), _, _, _, _ => some ((M0SemRowRes.err M0ErrKind.semUnknownThm))
  | (.uheap _), _, _, _, _ => some ((M0SemRowRes.err M0ErrKind.semUnknownThm))
  | (.sortK _), _, _, _, _ => some ((M0SemRowRes.err M0ErrKind.semUnknownThm))
  | (.term _), _, _, _, _ => some ((M0SemRowRes.err M0ErrKind.semUnknownThm))

def semRowThmStep? : M0Table → MM0Nat → M0SemArgInfoList → M0ExprList → Deps → M0OptExpr → Option M0SemRowRes
  | kt, tid, argInfos, parentConcls, parentDeps, optClaim => do let c := (tblGetFn kt tid); (semRowThmStepC? c argInfos parentConcls parentDeps optClaim)

def semProofCheckThm2? : M0SemPwsRes → M0Table → MM0Nat → M0SemArgInfoList → Option M0SemRowRes
  | (.err e), _, _, _ => some ((M0SemRowRes.err e))
  | (.ok pcs pds), kt, tid, infos => (semRowThmStep? kt tid infos pcs pds M0OptExpr.none)

def semRowHypOeFn : M0OptExpr → M0OptExpr → M0SemRowRes
  | .none, _ => (M0SemRowRes.err M0ErrKind.semBadHyp)
  | (.some h), optClaim => let r := (semCheckClaimFn h optClaim (Deps.mk IdSet.nil IdSet.nil)); r

def semRowHyp? : M0ExprList → MM0Nat → M0OptExpr → Option M0SemRowRes
  | hyps, hypIdx, optClaim => do let oe ← (esNth? hyps hypIdx); let r := (semRowHypOeFn oe optClaim); some (r)

def semProofCheckList1Step (recL : M0SemTermTrie → M0Table → M0SemBinderList → M0ExprList → Option M0SemPwsRes) : M0SemRowRes → M0SemTermTrie → M0Table → M0SemBinderList → M0ExprList → Option M0SemPwsRes
  | (.err e), _, _, _, _ => some ((M0SemPwsRes.err e))
  | (.ok c d), stt, kt, ctx, hyps => do let pr ← (recL stt kt ctx hyps); let r := (semProofCheckList2Fn c d pr); some (r)

def semProofCheckConv1Step (recE : M0SemTermTrie → M0Table → M0SemBinderList → M0ExprList → Option M0SemRowRes) : M0SemConvRes → M0SemTermTrie → M0Table → M0SemBinderList → M0ExprList → Option M0SemRowRes
  | (.err e), _, _, _, _ => some ((M0SemRowRes.err e))
  | (.ok l rhs _), stt, kt, ctx, hyps => do let kr ← (recE stt kt ctx hyps); let r := (semProofCheckConv2Fn l rhs kr); some (r)

def semProofCheckThm1Step (recL : M0SemTermTrie → M0Table → M0SemBinderList → M0ExprList → Option M0SemPwsRes) : M0SemInfosRes → M0SemTermTrie → M0Table → M0SemBinderList → M0ExprList → MM0Nat → Option M0SemRowRes
  | (.err e), _, _, _, _, _ => some ((M0SemRowRes.err e))
  | (.ok infos), stt, kt, ctx, hyps, tid => do let pr ← (recL stt kt ctx hyps); (semProofCheckThm2? pr kt tid infos)

mutual
def semProofCheckM? : M0SemTermTrie → M0Table → M0SemBinderList → M0ExprList → M0ProofW → Option M0SemRowRes
  | _, _, _, hyps, (.hyp idx) => (semRowHyp? hyps idx M0OptExpr.none)
  | stt, kt, ctx, hyps, (.conv c kid) => do let cr ← (semConvCheckM? stt ctx c); (semProofCheckConv1Step (fun _a0 _a1 _a2 _a3 => semProofCheckM? _a0 _a1 _a2 _a3 kid) cr stt kt ctx hyps)
  | stt, kt, ctx, hyps, (.thmK tid args kids) => do let ir ← (semInferListM? stt ctx args); (semProofCheckThm1Step (fun _a0 _a1 _a2 _a3 => semProofCheckListM? _a0 _a1 _a2 _a3 kids) ir stt kt ctx hyps tid)

def semProofCheckListM? : M0SemTermTrie → M0Table → M0SemBinderList → M0ExprList → M0ProofWList → Option M0SemPwsRes
  | _, _, _, _, .nil => some ((M0SemPwsRes.ok M0ExprList.nil (Deps.mk IdSet.nil IdSet.nil)))
  | stt, kt, ctx, hyps, (.cons h rest) => do let rr ← (semProofCheckM? stt kt ctx hyps h); (semProofCheckList1Step (fun _a0 _a1 _a2 _a3 => semProofCheckListM? _a0 _a1 _a2 _a3 rest) rr stt kt ctx hyps)

end

def semProofCheckList1? (_x0 : M0SemRowRes) (_x1 : M0SemTermTrie) (_x2 : M0Table) (_x3 : M0SemBinderList) (_x4 : M0ExprList) (_x5 : M0ProofWList) : Option M0SemPwsRes :=
  semProofCheckList1Step (fun _a0 _a1 _a2 _a3 => semProofCheckListM? _a0 _a1 _a2 _a3 _x5) _x0 _x1 _x2 _x3 _x4

def semProofCheckConv1? (_x0 : M0SemConvRes) (_x1 : M0SemTermTrie) (_x2 : M0Table) (_x3 : M0SemBinderList) (_x4 : M0ExprList) (_x5 : M0ProofW) : Option M0SemRowRes :=
  semProofCheckConv1Step (fun _a0 _a1 _a2 _a3 => semProofCheckM? _a0 _a1 _a2 _a3 _x5) _x0 _x1 _x2 _x3 _x4

def semProofCheckThm1? (_x0 : M0SemInfosRes) (_x1 : M0SemTermTrie) (_x2 : M0Table) (_x3 : M0SemBinderList) (_x4 : M0ExprList) (_x5 : MM0Nat) (_x6 : M0ProofWList) : Option M0SemRowRes :=
  semProofCheckThm1Step (fun _a0 _a1 _a2 _a3 => semProofCheckListM? _a0 _a1 _a2 _a3 _x6) _x0 _x1 _x2 _x3 _x4 _x5

def semProofCheck? : M0Thy → M0SemBinderList → M0ExprList → M0ProofW → Option M0SemRowRes
  | (.thy _ tt kt _), ctx, hyps, pw => do let stt := (semTtSnapFn tt); (semProofCheckM? stt kt ctx hyps pw)

/-! ## Section 2: `DepsResolve`-Indexed Semantic Theorem Admission (`sem.admit-thm*`) -/

inductive SemAdmitThm6 :
    MBool → Deps → M0Thy → M0SemBinderList → M0ExprList → M0Expr → MBool → M0ThyRes → Prop where
  | f (pDeps : Deps) (t : M0Thy) (args : M0SemBinderList) (hyps : M0ExprList)
      (concl : M0Expr) (isLocal : MBool) :
      SemAdmitThm6 .f pDeps t args hyps concl isLocal (.err .semRootMismatch)
  | t {pDeps rDeps : Deps} {st tt kt : M0Table} {ht : M0HoleTrie}
      {args : M0SemBinderList} {hyps : M0ExprList} {concl : M0Expr} {isLocal : MBool} :
      DepsResolve ht pDeps rDeps →
      SemAdmitThm6 .t pDeps (.thy st tt kt ht) args hyps concl isLocal
        (.ok (.thy st tt (tblPutFn kt (.thmK (.sem args hyps concl .thmK rDeps isLocal))) ht))

def SemAdmitThm5 :
    M0SemRowRes → M0Thy → M0SemBinderList → M0ExprList → M0Expr → MBool → M0ThyRes → Prop
  | .err e, _, _, _, _, _, r => r = .err e
  | .ok pConcl pDeps, t, args, hyps, concl, isLocal, r =>
      SemAdmitThm6 (exprEqFn pConcl concl) pDeps t args hyps concl isLocal r

def SemAdmitThm4 :
    M0BoolRes → M0SemTermTrie → M0Thy → M0SemBinderList → M0ExprList → M0Expr →
    M0NatList → M0ProofW → MBool → M0ThyRes → Prop
  | .err e, _, _, _, _, _, _, _, _, r => r = .err e
  | .ok, stt, .thy st tt kt ht, args, hyps, concl, dummies, proof, isLocal, r =>
      ∃ rr, semProofCheckM? stt kt (sbsAppendFn args (sbsOfDummiesFn dummies)) hyps proof = some rr ∧
        SemAdmitThm5 rr (.thy st tt kt ht) args hyps concl isLocal r

def SemAdmitThm3 :
    M0BoolRes → M0SemTermTrie → M0Thy → M0SemBinderList → M0ExprList → M0Expr →
    M0NatList → M0ProofW → MBool → M0ThyRes → Prop
  | .err e, _, _, _, _, _, _, _, _, r => r = .err e
  | .ok, stt, .thy st tt kt ht, args, hyps, concl, dummies, proof, isLocal, r =>
      SemAdmitThm4 (semCheckDummiesFn st dummies) stt (.thy st tt kt ht)
        args hyps concl dummies proof isLocal r

def SemAdmitThm2 :
    M0BoolRes → M0SemTermTrie → M0Thy → M0SemBinderList → M0ExprList → M0Expr →
    M0NatList → M0ProofW → MBool → M0ThyRes → Prop
  | .err e, _, _, _, _, _, _, _, _, r => r = .err e
  | .ok, stt, .thy st tt kt ht, args, hyps, concl, dummies, proof, isLocal, r =>
      ∃ br, semCheckStmtM? st stt args concl = some br ∧
        SemAdmitThm3 br stt (.thy st tt kt ht) args hyps concl dummies proof isLocal r

def SemAdmitThm1 :
    M0BoolRes → M0Thy → M0SemBinderList → M0ExprList → M0Expr →
    M0NatList → M0ProofW → MBool → M0ThyRes → Prop
  | .err e, _, _, _, _, _, _, _, r => r = .err e
  | .ok, .thy st tt kt ht, args, hyps, concl, dummies, proof, isLocal, r =>
      let stt := semTtSnapFn tt
      ∃ br, semCheckStmtsM? st stt args hyps = some br ∧
        SemAdmitThm2 br stt (.thy st tt kt ht) args hyps concl dummies proof isLocal r

def SemAdmitThm :
    M0Thy → M0SemBinderList → M0ExprList → M0Expr →
    M0NatList → M0ProofW → MBool → M0ThyRes → Prop
  | .thy st tt kt ht, args, hyps, concl, dummies, proof, isLocal, r =>
      ∃ br, semCheckCtx? st args = some br ∧
        SemAdmitThm1 br (.thy st tt kt ht) args hyps concl dummies proof isLocal r

def SemAdmitThmChecked2 :
    M0BoolRes → M0Thy → M0SemBinderList → M0ExprList → M0Expr →
    M0Expr → Deps → MBool → M0ThyRes → Prop
  | .err e, _, _, _, _, _, _, _, r => r = .err e
  | .ok, t, args, hyps, concl, rootConcl, rootDeps, isLocal, r =>
      SemAdmitThm6 (exprEqFn rootConcl concl) rootDeps t args hyps concl isLocal r

def SemAdmitThmChecked1 :
    M0BoolRes → M0Thy → M0SemBinderList → M0ExprList → M0Expr →
    M0NatList → M0Expr → Deps → MBool → M0ThyRes → Prop
  | .err e, _, _, _, _, _, _, _, _, r => r = .err e
  | .ok, .thy st tt kt ht, args, hyps, concl, dummies, rootConcl, rootDeps, isLocal, r =>
      SemAdmitThmChecked2 (semCheckDummiesFn st dummies) (.thy st tt kt ht)
        args hyps concl rootConcl rootDeps isLocal r

def SemAdmitThmChecked :
    M0Thy → M0SemBinderList → M0ExprList → M0Expr →
    M0NatList → M0Expr → Deps → MBool → M0ThyRes → Prop
  | .thy st tt kt ht, args, hyps, concl, dummies, rootConcl, rootDeps, isLocal, r =>
      ∃ br, semCheckCtx? st args = some br ∧
        SemAdmitThmChecked1 br (.thy st tt kt ht) args hyps concl dummies rootConcl rootDeps isLocal r

end Mettapedia.Languages.MM0.RuleModuleSourceSemDefs
