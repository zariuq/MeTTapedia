module

public import Mettapedia.Languages.Megalodon.KernelSemanticSoundness
public import Mettapedia.Languages.Megalodon.IndexedReachabilityGuard

/-!
# Search-Guarded Megalodon Kernel Soundness, Unindexed `tm.reaches.ds`, and Concrete `PrimsClosed`

This module closes the two remaining proof obligations around `KernelSemanticSoundness`:

1. **Search-guarded reachability (`SearchFullAdmitStep`, `SearchFullReachableThy`)**:
   - Reuses `IndexedReachabilityGuard.Checks` and `IndexedReachabilityGuard.negative_excludes_reach`
     directly as the realization guard of `ADMIT-DEF-REALIZE-IDX` (`tm.reaches.tt(tt, n, b) ~> bool.f`),
     lifting `kernel_semantic_soundness`, `kernel_semantic_soundness_idx`,
     `kernel_semantic_soundness_known`, `kernel_not_provable_falsity`, and
     `kernel_not_provable_falsity_idx` so no abstract `¬ DefReachesTm` premise remains.
2. **Unindexed reachability search (`tm.reaches.ds`, `ChecksDS`)**:
   - Models `Decls`, `ds.term` (`MegalodonKernel.module` lines 813–822), and the unindexed
     visited-set reachability search `tm.reaches.ds` (`MegalodonKernel.module` lines 576–595),
     proving `checksDS_false_excludes_reach : ChecksDS ds target body .f → ¬ DefReachesTmDS ds target body`
     and equivalence with indexed `DefReachesTm` whenever `tt` and `ds` agree on term lookups.
3. **`PrimsClosed` for all actual Megalodon profile primitive tables**:
   - Proves `PrimsClosed` for every upstream profile table in `mg_profiles.c` / `mg_profile_prims.inc`:
     `hoasPrims` (0 prims), `mizarPrims` (2 prims, max index 3), `hfPrims` (5 prims, max index 5),
     `egalPrims` (default profile, 6 prims, max index 6), and `setmmPrims` (all 1,291 primitives
     at indices 0..1290 via their 39 exact type shapes).
   - Proves a general parser-level closure theorem `buildProfileTp_closed` mirroring
     `mg_profile_parse_type` (`mg_profiles.c` lines 88–137), including polymorphic `TPVAR i`
     entries (`i < levels` mapped to de Bruijn index `levels - i - 1` under `levels` outer `.all`s).
   - Instantiates closed semantic soundness and consistency corollaries for each profile with
     zero remaining `PrimsClosed` assumption.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims

open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.KernelModel
open Mettapedia.Languages.Megalodon.KernelSemanticSoundness
open Mettapedia.Languages.Megalodon.IndexedReachabilityGuard

universe w

/-! ## Section 1: Search-Guarded Indexed Admission (`tm.reaches.tt`) -/

/-- Exact indexed admission step using the kernel's actual `tm.reaches.tt` search judgment
(`IndexedReachabilityGuard.Checks T.te.tt n b .f`) in `ADMIT-DEF-REALIZE-IDX`. -/
inductive SearchFullAdmitStep : FullIdxThy → FullIdxThy → Prop
  | selectParamNew {T : FullIdxThy} {n : Name} {a : Tp} :
      TpPoly .z a .t →
      stGetFn T.sp n = .absent →
      SearchFullAdmitStep T { T with sp := stPutFn T.sp n (.param a) }
  | selectParamSame {T : FullIdxThy} {n : Name} {a : Tp} :
      TpPoly .z a .t →
      stGetFn T.sp n = .param a →
      SearchFullAdmitStep T T
  | selectKnownNew {T : FullIdxThy} {n : Name} {p : Tm} :
      stGetFn T.sk n = .absent →
      SearchFullAdmitStep T { T with sk := stPutFn T.sk n (.known p) }
  | selectKnownSame {T : FullIdxThy} {n : Name} {p : Tm} :
      stGetFn T.sk n = .known p →
      SearchFullAdmitStep T T
  | admitParam {T : FullIdxThy} {n : Name} {a : Tp} :
      FullFreshTerm T n →
      TpPoly .z a .t →
      stGetFn T.sp n = .param a →
      SearchFullAdmitStep T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.param a) T.nseq }
          nseq := .s T.nseq }
  | admitDef {T : FullIdxThy} {n : Name} {a : Tp} {b : Tm} :
      FullFreshTerm T n →
      TpPoly .z a .t →
      tmProt b = true →
      TmNf b b →
      TmInferEnv T.te .z .nil b a →
      SearchFullAdmitStep T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.defn a b) T.nseq }
          nseq := .s T.nseq }
  | admitDefRealizeSearch {T : FullIdxThy} {n : Name} {a : Tp} {b : Tm} :
      ¬ FullFreshTerm T n →
      ttGetFn T.te.tt n = .param a →
      TpPoly .z a .t →
      tmProt b = true →
      TmNf b b →
      TmInferEnv T.te .z .nil b a →
      IndexedReachabilityGuard.Checks T.te.tt n b .f →
      SearchFullAdmitStep T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.defn a b) T.nseq }
          nseq := .s T.nseq }
  | admitAxiom {T : FullIdxThy} {n : Name} {p : Tm} :
      FullFreshKnown T n →
      tmProt p = true →
      TmIsPropEnv T.te .z .nil p →
      stGetFn T.sk n = .known p →
      SearchFullAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutMetaFn T.kt n (.known p) .axiom_ ⟨nsSingleFn n, .nil⟩ }
  | admitHole {T : FullIdxThy} {n : Name} {p : Tm} :
      FullFreshKnown T n →
      tmProt p = true →
      TmIsPropEnv T.te .z .nil p →
      SearchFullAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutMetaFn T.kt n (.known p) .hole ⟨.nil, nsSingleFn n⟩ }
  | fillHole {T : FullIdxThy} {n : Name} {p : Tm} {e : Pf} {d0 d1 : Deps} {axs hs : NameSet} :
      ktGetMetaFn T.kt n = .entry p .hole d0 →
      ThmCheckLazy T.te T.kt.erase p e →
      PfDeps T.kt e d1 →
      DepsResolve T.kt d1 ⟨axs, hs⟩ →
      nsHasFn hs n = false →
      SearchFullAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutMetaFn T.kt n (.known p) .thm ⟨axs, hs⟩ }
  | admitThm {T : FullIdxThy} {n : Name} {p : Tm} {e : Pf} {d1 d2 : Deps} :
      FullFreshKnown T n →
      ThmCheckLazy T.te T.kt.erase p e →
      PfDeps T.kt e d1 →
      DepsResolve T.kt d1 d2 →
      SearchFullAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutMetaFn T.kt n (.known p) .thm d2 }

/-- Multi-step reachability under the actual search-guarded admission rules. -/
inductive SearchFullReachableThy (ps : Prims) (rs : Names) : FullIdxThy → Prop
  | empty : SearchFullReachableThy ps rs (FullIdxThy.empty ps rs)
  | step {T₁ T₂ : FullIdxThy} :
      SearchFullReachableThy ps rs T₁ → SearchFullAdmitStep T₁ T₂ → SearchFullReachableThy ps rs T₂

/-- Every search-guarded admission step satisfies `FullAdmitStep`, discharging `¬ DefReachesTm`
via `IndexedReachabilityGuard.negative_excludes_reach`. -/
theorem SearchFullAdmitStep.toFullAdmitStep {T₁ T₂ : FullIdxThy}
    (hstep : SearchFullAdmitStep T₁ T₂) : FullAdmitStep T₁ T₂ := by
  cases hstep with
  | selectParamNew h1 h2 => exact .selectParamNew h1 h2
  | selectParamSame h1 h2 => exact .selectParamSame h1 h2
  | selectKnownNew h1 => exact .selectKnownNew h1
  | selectKnownSame h1 => exact .selectKnownSame h1
  | admitParam h1 h2 h3 => exact .admitParam h1 h2 h3
  | admitDef h1 h2 h3 h4 h5 => exact .admitDef h1 h2 h3 h4 h5
  | admitDefRealizeSearch h1 h2 h3 h4 h5 h6 hcheck =>
    exact .admitDefRealizeAcyclic h1 h2 h3 h4 h5 h6
      (IndexedReachabilityGuard.negative_excludes_reach hcheck)
  | admitAxiom h1 h2 h3 h4 => exact .admitAxiom h1 h2 h3 h4
  | admitHole h1 h2 h3 => exact .admitHole h1 h2 h3
  | fillHole h1 h2 h3 h4 h5 => exact .fillHole h1 h2 h3 h4 h5
  | admitThm h1 h2 h3 h4 => exact .admitThm h1 h2 h3 h4

theorem SearchFullReachableThy.toFullReachableThy {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hreach : SearchFullReachableThy ps rs T) : FullReachableThy ps rs T := by
  induction hreach with
  | empty => exact .empty
  | step _ hstep ih => exact .step ih hstep.toFullAdmitStep

/-- **Search-Guarded Semantic Soundness (`ThmCheckLazy`)**: every proposition accepted by
`ThmCheckLazy` in a theory reached via the actual `tm.reaches.tt` search guard holds in every
constructed standard HOL model where admitted axioms and open holes hold. -/
theorem search_kernel_semantic_soundness {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : SearchFullReachableThy ps rs T)
    (I : EnvInterpretation.{w} T.te)
    {p : Tm} {e : Pf} (hlazy : ThmCheckLazy T.te T.kt.erase p e) :
    let hinv := fullReachableThy_invariants hps hreach.toFullReachableThy
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      PropHolds T.te hinv.1 M p hlazy.1 hlazy.2.2.1 :=
  kernel_semantic_soundness hps hreach.toFullReachableThy I hlazy

/-- **Search-Guarded Semantic Soundness (`ThmCheckIdx`)**. -/
theorem search_kernel_semantic_soundness_idx {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : SearchFullReachableThy ps rs T)
    (I : EnvInterpretation.{w} T.te)
    {p : Tm} {e : Pf} (hidx : ThmCheckIdx T.te T.kt.erase p e) :
    let hinv := fullReachableThy_invariants hps hreach.toFullReachableThy
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      PropHolds T.te hinv.1 M p hidx.1 hidx.2.2.1 :=
  kernel_semantic_soundness_idx hps hreach.toFullReachableThy I hidx

/-- **Search-Guarded Semantic Soundness of All Known Entries in `T.kt`**. -/
theorem search_kernel_semantic_soundness_known {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : SearchFullReachableThy ps rs T)
    (I : EnvInterpretation.{w} T.te) :
    let hinv := fullReachableThy_invariants hps hreach.toFullReachableThy
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      ∀ n, KnownEntryHolds T.te hinv.1 M T.kt n :=
  kernel_semantic_soundness_known hps hreach.toFullReachableThy I

/-- **Search-Guarded Consistency (`ThmCheckLazy`)**: with no admitted axioms and no open holes,
no proof of `False = ∀ p : prop, p` is accepted. -/
theorem search_kernel_not_provable_falsity {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : SearchFullReachableThy ps rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e :=
  kernel_not_provable_falsity hps hreach.toFullReachableThy hnone

/-- **Search-Guarded Consistency (`ThmCheckIdx`)**. -/
theorem search_kernel_not_provable_falsity_idx {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : SearchFullReachableThy ps rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckIdx T.te T.kt.erase falseStmt e :=
  kernel_not_provable_falsity_idx hps hreach.toFullReachableThy hnone

/-! ## Section 2: Unindexed Reachability Search Soundness (`tm.reaches.ds`) -/

/-- Declarations in the unindexed declaration list (`Decl`, `MegalodonKernel.module`). -/
inductive Decl
  | param (n : Name) (a : Tp)
  | defn (n : Name) (a : Tp) (b : Tm)
  | real (n : Name) (a : Tp) (b : Tm)
  | axiom_ (n : Name) (p : Tm)
  | hole (n : Name) (p : Tm)
  | thm (n : Name) (p : Tm)
  deriving DecidableEq, Repr

/-- Unindexed declaration list (`Decls`, newest declaration first). -/
inductive Decls
  | nil
  | cons (d : Decl) (rest : Decls)
  deriving DecidableEq, Repr

/-- Functional mirror of `ds.term` (`MegalodonKernel.module` lines 813–822). -/
def dsTermFn : Decls → Name → TermEntry
  | .nil, _ => .absent
  | .cons (.param m a) rest, n => if n = m then .param a else dsTermFn rest n
  | .cons (.defn m a b) rest, n => if n = m then .defn a b else dsTermFn rest n
  | .cons (.real m a b) rest, n => if n = m then .defn a b else dsTermFn rest n
  | .cons (.axiom_ _ _) rest, n => dsTermFn rest n
  | .cons (.hole _ _) rest, n => dsTermFn rest n
  | .cons (.thm _ _) rest, n => dsTermFn rest n

/-- Inductive transcription of `ds.term` (`TERM-NIL`..`TERM-SKIP-THM`, lines 813–822). -/
inductive DsTerm : Decls → Name → TermEntry → Prop
  | nil {n : Name} : DsTerm .nil n .absent
  | paramHit {m n : Name} {a : Tp} {rest : Decls} :
      NameEq n m .t → DsTerm (.cons (.param m a) rest) n (.param a)
  | paramNext {m n : Name} {a : Tp} {rest : Decls} {r : TermEntry} :
      NameEq n m .f → DsTerm rest n r → DsTerm (.cons (.param m a) rest) n r
  | defHit {m n : Name} {a : Tp} {b : Tm} {rest : Decls} :
      NameEq n m .t → DsTerm (.cons (.defn m a b) rest) n (.defn a b)
  | defNext {m n : Name} {a : Tp} {b : Tm} {rest : Decls} {r : TermEntry} :
      NameEq n m .f → DsTerm rest n r → DsTerm (.cons (.defn m a b) rest) n r
  | realHit {m n : Name} {a : Tp} {b : Tm} {rest : Decls} :
      NameEq n m .t → DsTerm (.cons (.real m a b) rest) n (.defn a b)
  | realNext {m n : Name} {a : Tp} {b : Tm} {rest : Decls} {r : TermEntry} :
      NameEq n m .f → DsTerm rest n r → DsTerm (.cons (.real m a b) rest) n r
  | skipAxiom {m n : Name} {p : Tm} {rest : Decls} {r : TermEntry} :
      DsTerm rest n r → DsTerm (.cons (.axiom_ m p) rest) n r
  | skipHole {m n : Name} {p : Tm} {rest : Decls} {r : TermEntry} :
      DsTerm rest n r → DsTerm (.cons (.hole m p) rest) n r
  | skipThm {m n : Name} {p : Tm} {rest : Decls} {r : TermEntry} :
      DsTerm rest n r → DsTerm (.cons (.thm m p) rest) n r

theorem dsTerm_sound {ds : Decls} {n : Name} {e : TermEntry} (h : DsTerm ds n e) :
    dsTermFn ds n = e := by
  induction h with
  | nil => rfl
  | @paramHit m n a rest heq =>
    have hnm : n = m := by
      have := nameEq_iff.mp heq
      by_cases h : n = m
      · exact h
      · simp [h] at this
    simp [dsTermFn, hnm]
  | @paramNext m n a rest r hne _ ih =>
    have hnm : n ≠ m := by
      intro h; subst h
      have := nameEq_iff.mp hne; simp at this
    simp [dsTermFn, hnm, ih]
  | @defHit m n a b rest heq =>
    have hnm : n = m := by
      have := nameEq_iff.mp heq
      by_cases h : n = m
      · exact h
      · simp [h] at this
    simp [dsTermFn, hnm]
  | @defNext m n a b rest r hne _ ih =>
    have hnm : n ≠ m := by
      intro h; subst h
      have := nameEq_iff.mp hne; simp at this
    simp [dsTermFn, hnm, ih]
  | @realHit m n a b rest heq =>
    have hnm : n = m := by
      have := nameEq_iff.mp heq
      by_cases h : n = m
      · exact h
      · simp [h] at this
    simp [dsTermFn, hnm]
  | @realNext m n a b rest r hne _ ih =>
    have hnm : n ≠ m := by
      intro h; subst h
      have := nameEq_iff.mp hne; simp at this
    simp [dsTermFn, hnm, ih]
  | skipAxiom _ ih | skipHole _ ih | skipThm _ ih =>
    simpa [dsTermFn] using ih

/-- One-step definition dependency in unindexed `Decls`: `n`'s active definition mentions `m`. -/
def DefDependsDS (ds : Decls) (m n : Name) : Prop :=
  ∃ a b, dsTermFn ds n = .defn a b ∧ tmMentions m b = true

/-- Transitive reachability of `target` from a name mentioned in `body` through `ds`. -/
def DefReachesTmDS (ds : Decls) (target : Name) (body : Tm) : Prop :=
  ∃ m, tmMentions m body = true ∧ Relation.ReflTransGen (DefDependsDS ds) target m

/-- Exact transcription of `tm.reaches.ds.go`, `.bin`, `.nm`, `.seen`, `.ent`
(`MegalodonKernel.module` lines 577–595). -/
inductive EvalDS (ds : Decls) (target : Name) :
    IndexedReachabilityGuard.Query → IndexedReachabilityGuard.Result → Prop
  | db {s : NameSet} {i : UNat} : EvalDS ds target (.go s (.db i)) (.miss s)
  | prim {s : NameSet} {i : UNat} : EvalDS ds target (.go s (.prim i)) (.miss s)
  | named {s : NameSet} {m : Name} {eq : MBool} {r : IndexedReachabilityGuard.Result} :
      NameEq target m eq → EvalDS ds target (.named s m eq) r →
      EvalDS ds target (.go s (.named m)) r
  | app {s : NameSet} {f x : Tm} {r₁ r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s f) r₁ → EvalDS ds target (.bin r₁ x) r →
      EvalDS ds target (.go s (.app f x)) r
  | lam {s : NameSet} {a : Tp} {b : Tm} {r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s b) r → EvalDS ds target (.go s (.lam a b)) r
  | imp {s : NameSet} {p q : Tm} {r₁ r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s p) r₁ → EvalDS ds target (.bin r₁ q) r →
      EvalDS ds target (.go s (.imp p q)) r
  | all {s : NameSet} {a : Tp} {b : Tm} {r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s b) r → EvalDS ds target (.go s (.all a b)) r
  | typeApp {s : NameSet} {f : Tm} {a : Tp} {r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s f) r → EvalDS ds target (.go s (.typeApp f a)) r
  | typeLam {s : NameSet} {b : Tm} {r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s b) r → EvalDS ds target (.go s (.typeLam b)) r
  | typeAll {s : NameSet} {b : Tm} {r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s b) r → EvalDS ds target (.go s (.typeAll b)) r
  | binHit {x : Tm} : EvalDS ds target (.bin .hit x) .hit
  | binMiss {s : NameSet} {x : Tm} {r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s x) r → EvalDS ds target (.bin (.miss s) x) r
  | equal {s : NameSet} {m : Name} : EvalDS ds target (.named s m .t) .hit
  | unequal {s : NameSet} {m : Name} {vis : MBool} {r : IndexedReachabilityGuard.Result} :
      IndexedReachabilityGuard.Has s m vis → EvalDS ds target (.seen s m vis) r →
      EvalDS ds target (.named s m .f) r
  | visited {s : NameSet} {m : Name} : EvalDS ds target (.seen s m .t) (.miss s)
  | enter {s ms s₁ : NameSet} {m : Name} {e : TermEntry} {r : IndexedReachabilityGuard.Result} :
      IndexedReachabilityGuard.Single m ms →
      IndexedReachabilityGuard.Union s ms s₁ →
      DsTerm ds m e →
      EvalDS ds target (.entry s₁ e) r →
      EvalDS ds target (.seen s m .f) r
  | absent {s : NameSet} : EvalDS ds target (.entry s .absent) (.miss s)
  | param {s : NameSet} {a : Tp} : EvalDS ds target (.entry s (.param a)) (.miss s)
  | defn {s : NameSet} {a : Tp} {b : Tm} {r : IndexedReachabilityGuard.Result} :
      EvalDS ds target (.go s b) r → EvalDS ds target (.entry s (.defn a b)) r

/-- Exact transcription of `tm.reaches.ds` (`TM-REACHES-DS`, line 576). -/
inductive ChecksDS (ds : Decls) (target : Name) (body : Tm) : MBool → Prop
  | root {r : IndexedReachabilityGuard.Result} {v : MBool} :
      EvalDS ds target (.go .nil body) r →
      IndexedReachabilityGuard.ReachBool r v →
      ChecksDS ds target body v

private def flagDS (b : Bool) : MBool := if b then .t else .f

private theorem has_val {s : NameSet} {n : Name} {v : MBool}
    (h : IndexedReachabilityGuard.Has s n v) : v = flagDS (nsHasFn s n) := by
  induction h with
  | nil => rfl
  | @here b _ _ => cases b <;> rfl
  | left _ ih | right _ ih => simpa only [nsHasFn] using ih

private theorem single_val {n : Name} {s : NameSet}
    (h : IndexedReachabilityGuard.Single n s) : s = nsSingleFn n := by
  induction h with
  | nil => rfl
  | left _ ih | right _ ih => simp [nsSingleFn, ih]

private theorem nsUnionFn_self (s : NameSet) : nsUnionFn s s = s := by
  induction s with
  | nil => rfl
  | node v l r hl hr => cases v <;> simp [nsUnionFn, hl, hr]

private theorem union_val {a b s : NameSet}
    (h : IndexedReachabilityGuard.Union a b s) : s = nsUnionFn a b := by
  induction h with
  | @same a b eq =>
    by_cases hab : a = b
    · subst hab; exact (nsUnionFn_self a).symm
    · simpa [hab] using nsEq_iff.mp eq
  | leftNil _ => rfl
  | rightNil _ => rfl
  | @node v l r w _ _ u _ _ _ bits _ _ hl hr =>
    cases v <;> cases w <;> cases bits <;> simp [nsUnionFn, hl, hr]

private def MemDS (s : NameSet) (n : Name) : Prop := nsHasFn s n = true
private def CovDS (s : NameSet) (body : Tm) : Prop := ∀ n, tmMentions n body = true → MemDS s n

private structure DeltaDS (ds : Decls) (target : Name) (before after : NameSet) : Prop where
  grows : ∀ n, MemDS before n → MemDS after n
  fresh : ∀ n, MemDS after n → ¬ MemDS before n →
    n ≠ target ∧ ∀ k, DefDependsDS ds k n → MemDS after k

private theorem DeltaDS.refl (ds : Decls) (t : Name) (s : NameSet) : DeltaDS ds t s s :=
  ⟨fun _ h => h, fun _ h no => (no h).elim⟩

private theorem DeltaDS.trans {ds : Decls} {t : Name} {a b c : NameSet}
    (p : DeltaDS ds t a b) (q : DeltaDS ds t b c) : DeltaDS ds t a c := by
  refine ⟨fun n h => q.grows n (p.grows n h), ?_⟩
  intro n hc ha
  by_cases hb : MemDS b n
  · obtain ⟨hne, deps⟩ := p.fresh n hb ha
    exact ⟨hne, fun k dep => q.grows k (deps k dep)⟩
  · exact q.fresh n hc hb

private abbrev GoPostDS (ds : Decls) (t : Name) (s f : NameSet) (m : Tm) : Prop :=
  DeltaDS ds t s f ∧ CovDS f m

private def PostDS (ds : Decls) (t : Name) (q : IndexedReachabilityGuard.Query) (f : NameSet) : Prop :=
  match q with
  | .go s m => GoPostDS ds t s f m
  | .bin .hit _ => False
  | .bin (.miss s) m => GoPostDS ds t s f m
  | .named s n eq => eq = (if t = n then .t else .f) → DeltaDS ds t s f ∧ MemDS f n
  | .seen s n vis => n ≠ t → vis = flagDS (nsHasFn s n) → DeltaDS ds t s f ∧ MemDS f n
  | .entry s e => DeltaDS ds t s f ∧ ∀ a b, e = .defn a b → CovDS f b

private theorem memDS_insert (s : NameSet) (m n : Name) :
    MemDS (nsUnionFn s (nsSingleFn m)) n ↔ MemDS s n ∨ n = m := by
  simp [MemDS, nsHasFn_union, nsHasFn_single]

private theorem evalDS_post {ds : Decls} {t : Name} {q : IndexedReachabilityGuard.Query}
    {r : IndexedReachabilityGuard.Result} (h : EvalDS ds t q r) :
    ∀ f, r = .miss f → PostDS ds t q f := by
  induction h with
  | db | prim =>
    rintro f ⟨⟩
    exact ⟨.refl .., by simp [CovDS, tmMentions]⟩
  | @named s m eq r he _ ih =>
    intro f hmiss
    obtain ⟨d, hmem⟩ := ih f hmiss (nameEq_iff.mp he)
    refine ⟨d, fun k hk => ?_⟩
    have hmk : m = k := by simpa [tmMentions] using hk
    exact hmk ▸ hmem
  | @app s f0 x r₁ r _ _ ih1 ih2 =>
    intro f hmiss
    cases r₁ with
    | hit => exact False.elim (ih2 f hmiss)
    | miss mid =>
      obtain ⟨dl, cl⟩ := ih1 mid rfl
      obtain ⟨dr, cr⟩ := ih2 f hmiss
      refine ⟨dl.trans dr, fun k hk => ?_⟩
      simp only [tmMentions, Bool.or_eq_true] at hk
      exact hk.elim (fun h => dr.grows k (cl k h)) (cr k)
  | @imp s p q r₁ r _ _ ih1 ih2 =>
    intro f hmiss
    cases r₁ with
    | hit => exact False.elim (ih2 f hmiss)
    | miss mid =>
      obtain ⟨dl, cl⟩ := ih1 mid rfl
      obtain ⟨dr, cr⟩ := ih2 f hmiss
      refine ⟨dl.trans dr, fun k hk => ?_⟩
      simp only [tmMentions, Bool.or_eq_true] at hk
      exact hk.elim (fun h => dr.grows k (cl k h)) (cr k)
  | lam _ ih | all _ ih | typeApp _ ih | typeLam _ ih | typeAll _ ih =>
    intro f hmiss; exact ih f hmiss
  | binHit | equal => intro f h; cases h
  | binMiss _ ih => exact ih
  | @unequal s m vis r hhas _ ih =>
    intro f hmiss heq
    have hne : m ≠ t := by rintro rfl; simp at heq
    exact ih f hmiss hne (has_val hhas)
  | @visited s m =>
    rintro f ⟨⟩ _ hvis
    refine ⟨.refl .., ?_⟩
    by_cases h : nsHasFn s m = true
    · exact h
    · simp [flagDS, h] at hvis
  | @enter s ms s₁ m e r hs hu hget _ ih =>
    intro f hmiss hne _
    obtain ⟨d, hbod⟩ := ih f hmiss
    have hs' := single_val hs
    have hu' := union_val hu
    subst hs'; subst hu'
    have hlook := dsTerm_sound hget
    have hins : MemDS f m := d.grows _ ((memDS_insert s m m).2 (.inr rfl))
    refine ⟨⟨fun n hn => d.grows n ((memDS_insert s m n).2 (.inl hn)), ?_⟩, hins⟩
    intro n hn hold
    by_cases hnm : n = m
    · subst hnm
      refine ⟨hne, fun k ⟨a, b, hgetb, hment⟩ => ?_⟩
      exact hbod a b (hlook.symm.trans hgetb) k hment
    · exact d.fresh n hn (fun h => ((memDS_insert s m n).1 h).elim hold hnm)
  | absent | param => rintro f ⟨⟩; exact ⟨.refl .., by simp⟩
  | defn _ ih =>
    intro f hmiss
    obtain ⟨d, hcov⟩ := ih f hmiss
    exact ⟨d, by rintro _ _ ⟨⟩; exact hcov⟩

/-- **Soundness of `tm.reaches.ds`**: whenever the unindexed visited-set search returns `bool.f`,
no finite chain of definition unfoldings in `ds` reaches `target` from any name mentioned in `body`. -/
theorem checksDS_false_excludes_reach {ds : Decls} {target : Name} {body : Tm}
    (hcheck : ChecksDS ds target body .f) :
    ¬ DefReachesTmDS ds target body := by
  cases hcheck with
  | root hwalk hbool =>
    cases hbool with
    | @miss final =>
      obtain ⟨d, hcov⟩ := evalDS_post hwalk final rfl
      rintro ⟨name, hment, hpath⟩
      have hexcl : ∀ n, Relation.ReflTransGen (DefDependsDS ds) target n → ¬ MemDS final n := by
        intro n hp
        induction hp with
        | refl =>
          intro hmem
          exact (d.fresh _ hmem (by simp [MemDS, nsHasFn])).1 rfl
        | tail _ hedge ih =>
          intro hmem
          exact ih ((d.fresh _ hmem (by simp [MemDS, nsHasFn])).2 _ hedge)
      exact hexcl name hpath (hcov name hment)

/-- When a radix trie `tt` and declaration list `ds` agree on active term entries,
`DefReachesTmDS` and `DefReachesTm` coincide. -/
theorem defReachesTmDS_iff_tt {ds : Decls} {tt : TermTrie} {target : Name} {body : Tm}
    (hagree : ∀ n, ttGetFn tt n = dsTermFn ds n) :
    DefReachesTmDS ds target body ↔ DefReachesTm tt target body := by
  have hedge : ∀ m n, DefDependsDS ds m n ↔ DefDepends tt m n := by
    intro m n
    simp only [DefDependsDS, DefDepends, hagree n]
  constructor
  · rintro ⟨m, hment, hpath⟩
    refine ⟨m, hment, ?_⟩
    clear hment
    induction hpath with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih ((hedge _ _).mp hstep)
  · rintro ⟨m, hment, hpath⟩
    refine ⟨m, hment, ?_⟩
    clear hment
    induction hpath with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih ((hedge _ _).mpr hstep)

theorem checksDS_false_excludes_reach_tt {ds : Decls} {tt : TermTrie} {target : Name} {body : Tm}
    (hagree : ∀ n, ttGetFn tt n = dsTermFn ds n)
    (hcheck : ChecksDS ds target body .f) :
    ¬ DefReachesTm tt target body := by
  rw [← defReachesTmDS_iff_tt hagree]
  exact checksDS_false_excludes_reach hcheck

/-! ## Section 3: `PrimsClosed` for All Actual Megalodon Profile Primitive Tables -/

/-- Monomorphic base types used by upstream Megalodon profiles (`mg_profiles.c`: `SET` is base 0). -/
def setTp : Tp := .base .z
def propTp : Tp := .prop

/-- Decidable check for ground simple types (no type variables, no outer `.all`). -/
def isGroundSimpleTp : Tp → Bool
  | .prop => true
  | .base _ => true
  | .arr a b => isGroundSimpleTp a && isGroundSimpleTp b
  | .var _ => false
  | .all _ => false

theorem isGroundSimpleTp_plainShape {a : Tp} (h : isGroundSimpleTp a = true) :
    tpPlainShape a = true := by
  induction a with
  | prop | base _ => rfl
  | var _ | all _ => simp [isGroundSimpleTp] at h
  | arr x y ihx ihy =>
    simp only [isGroundSimpleTp, Bool.and_eq_true] at h
    simp [tpPlainShape, ihx h.1, ihy h.2]

theorem isGroundSimpleTp_closed {a : Tp} (h : isGroundSimpleTp a = true) :
    tpFtv a = 0 ∧ tpPolyShape a = true := by
  have hftv : tpFtv a = 0 := by
    induction a with
    | prop | base _ => rfl
    | var _ | all _ => simp [isGroundSimpleTp] at h
    | arr x y ihx ihy =>
      simp only [isGroundSimpleTp, Bool.and_eq_true] at h
      simp [tpFtv, ihx h.1, ihy h.2]
  have hpoly : tpPolyShape a = true := by
    cases a with
    | prop | base _ => rfl
    | var _ | all _ => simp [isGroundSimpleTp] at h
    | arr x y => exact isGroundSimpleTp_plainShape h
  exact ⟨hftv, hpoly⟩

theorem primsClosed_cons_none {ps : Prims} (h : PrimsClosed ps) :
    PrimsClosed (.cons .none ps) := by
  intro i a hget
  cases i with
  | zero => simp [primsNthFn] at hget
  | succ i => exact h i a hget

theorem primsClosed_cons_some {a : Tp} {ps : Prims}
    (ha : tpFtv a = 0 ∧ tpPolyShape a = true) (h : PrimsClosed ps) :
    PrimsClosed (.cons (.some a) ps) := by
  intro i b hget
  cases i with
  | zero =>
    simp only [primsNthFn, PrimEntry.some.injEq] at hget
    exact hget ▸ ha
  | succ i => exact h i b hget

/-- Convert a list of optional primitive types in index order to `Prims`, matching
`mg_compiled_kernel.c` lines 397–403 (`prims.nth(ps, i) = t->prims[i]`). -/
def primsOfList : List (Option Tp) → Prims
  | [] => .nil
  | none :: rest => .cons .none (primsOfList rest)
  | some a :: rest => .cons (.some a) (primsOfList rest)

theorem primsClosed_ofList {xs : List (Option Tp)}
    (h : ∀ a, some a ∈ xs → tpFtv a = 0 ∧ tpPolyShape a = true) :
    PrimsClosed (primsOfList xs) := by
  induction xs with
  | nil => exact primsClosed_nil
  | cons x rest ih =>
    cases x with
    | none =>
      exact primsClosed_cons_none (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
    | some a =>
      exact primsClosed_cons_some
        (h a List.mem_cons_self)
        (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem primsClosed_ofList_map {α : Type} (xs : List α) (f : α → Tp)
    (hf : ∀ x, tpFtv (f x) = 0 ∧ tpPolyShape (f x) = true) :
    PrimsClosed (primsOfList (xs.map fun x => some (f x))) := by
  apply primsClosed_ofList
  intro a ha
  rcases List.mem_map.mp ha with ⟨x, _, hfx⟩
  cases hfx
  exact hf x

/-! ### 3.1 General `mg_profile_parse_type` Closure Theorem (`mg_profiles.c` lines 88–137) -/

/-- Abstract syntax of `-sexprinfo` profile types parsed by `mg_profiles.c` (`parse_tp`). -/
inductive ProfileTpAst
  | prop
  | set
  | tpvar (i : Nat)
  | arr (a b : ProfileTpAst)
  deriving DecidableEq, Repr

/-- Convert `Nat` to kernel unary `UNat`. -/
def natToUNat : Nat → UNat
  | 0 => .z
  | n + 1 => .s (natToUNat n)

theorem natToUNat_toNat (n : Nat) : (natToUNat n).toNat = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natToUNat, ih]

/-- Exact model of `parse_tp(s, pp, levels)` (`mg_profiles.c` lines 88–127):
rejects `TPVAR i` whenever `i ≥ levels`, and maps `TPVAR i` to `mg_tp_var(levels - i - 1)`. -/
def parseProfileBody (levels : Nat) : ProfileTpAst → Option Tp
  | .prop => some .prop
  | .set => some (.base .z)
  | .tpvar i => if i < levels then some (.var (natToUNat (levels - i - 1))) else none
  | .arr a b => do
    let ta ← parseProfileBody levels a
    let tb ← parseProfileBody levels b
    pure (.arr ta tb)

/-- Wrap a body type in `levels` outer `.all` quantifiers (`mg_profiles.c` lines 134–135). -/
def wrapTpAll : Nat → Tp → Tp
  | 0, a => a
  | n + 1, a => .all (wrapTpAll n a)

/-- Exact model of `mg_profile_parse_type(s, text, levels)` (`mg_profiles.c` lines 129–137). -/
def buildProfileTp (levels : Nat) (ast : ProfileTpAst) : Option Tp :=
  (parseProfileBody levels ast).map (wrapTpAll levels)

theorem parseProfileBody_bounds {levels : Nat} {ast : ProfileTpAst} {a : Tp}
    (h : parseProfileBody levels ast = some a) :
    tpFtv a ≤ levels ∧ tpPlainShape a = true := by
  induction ast generalizing a with
  | prop =>
    simp only [parseProfileBody, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_le _, rfl⟩
  | set =>
    simp only [parseProfileBody, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_le _, rfl⟩
  | tpvar i =>
    simp only [parseProfileBody] at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, rfl⟩
      simp only [tpFtv, natToUNat_toNat]
      omega
    · cases h
  | arr x y ihx ihy =>
    simp only [parseProfileBody, bind, Option.bind] at h
    cases hx : parseProfileBody levels x with
    | none => simp [hx] at h
    | some tx =>
      rw [hx] at h
      cases hy : parseProfileBody levels y with
      | none => simp [hy] at h
      | some ty =>
        simp only [hy, pure, Option.some.injEq] at h
        subst h
        obtain ⟨hx1, hx2⟩ := ihx hx
        obtain ⟨hy1, hy2⟩ := ihy hy
        exact ⟨Nat.max_le.mpr ⟨hx1, hy1⟩, by simp [tpPlainShape, hx2, hy2]⟩

theorem wrapTpAll_ftv (n : Nat) (a : Tp) : tpFtv (wrapTpAll n a) = tpFtv a - n := by
  induction n with
  | zero => simp [wrapTpAll]
  | succ n ih =>
    simp only [wrapTpAll, tpFtv, ih]
    omega

theorem wrapTpAll_polyShape (n : Nat) {a : Tp} (h : tpPlainShape a = true) :
    tpPolyShape (wrapTpAll n a) = true := by
  induction n with
  | zero =>
    cases a with
    | all _ => simp [tpPlainShape] at h
    | var _ | prop | base _ | arr _ _ => simpa [wrapTpAll, tpPolyShape] using h
  | succ n ih =>
    simp only [wrapTpAll, tpPolyShape, ih]

/-- **General parser-level `PrimsClosed` theorem**: every type accepted by `mg_profile_parse_type`
(for ANY `levels : Nat`, including polymorphic primitives with `TPVAR`) is closed and
prefix-polymorphic (`tpFtv τ = 0 ∧ tpPolyShape τ = true`). -/
theorem buildProfileTp_closed {levels : Nat} {ast : ProfileTpAst} {τ : Tp}
    (h : buildProfileTp levels ast = some τ) :
    tpFtv τ = 0 ∧ tpPolyShape τ = true := by
  simp only [buildProfileTp, Option.map_eq_some_iff] at h
  obtain ⟨body, hbody, rfl⟩ := h
  obtain ⟨hftv, hplain⟩ := parseProfileBody_bounds hbody
  exact ⟨by rw [wrapTpAll_ftv]; omega, wrapTpAll_polyShape levels hplain⟩

/-! ### 3.2 Concrete Upstream Profile Primitive Tables (`mg_profile_prims.inc`) -/

/-- `In : set → set → prop` (index 1 in HF, Egal, Mizar). -/
def tpIn : Tp := .arr setTp (.arr setTp propTp)
/-- `Empty : set` (index 2 in HF, Egal). -/
def tpEmpty : Tp := setTp
/-- `Union`, `Power`, `UnivOf` : `set → set` (indices 3, 4, 6). -/
def tpSetOp : Tp := .arr setTp setTp
/-- `Repl : set → (set → set) → set` (index 5 in HF, Egal). -/
def tpRepl : Tp := .arr setTp (.arr (.arr setTp setTp) setTp)

/-- **HOAS profile (`-hoas`)**: 0 primitives (`mg_prims_hoas`). -/
def hoasPrims : Prims := .nil

/-- **Mizar profile (`-mizar`)**: index 1 = `In`, index 3 = `Union` (`mg_prims_mizar`). -/
def mizarPrims : Prims :=
  primsOfList [none, some tpIn, none, some tpSetOp]

/-- **HF profile (`-hf`)**: indices 1..5 = `In`, `Empty`, `Union`, `Power`, `Repl` (`mg_prims_hf`). -/
def hfPrims : Prims :=
  primsOfList [none, some tpIn, some tpEmpty, some tpSetOp, some tpSetOp, some tpRepl]

/-- **Egal profile (current CeTTa visible profile)**: slot 0 is `.none`, indices 1..6 = `In`,
`Empty`, `Union`, `Power`, `Repl`, `UnivOf` (`mg_prims_egal` in `mg_profile_prims.inc`). -/
def egalPrims : Prims :=
  primsOfList [none, some tpIn, some tpEmpty, some tpSetOp, some tpSetOp, some tpRepl, some tpSetOp]

/-- Stock Megalodon polymorphic choice primitive `Eps : ∀ α, (α → prop) → α` (`syntax.ml` slot 0). -/
def tpEps : Tp := .all (.arr (.arr (.var .z) propTp) (.var .z))

/-- **Egal profile with stock polymorphic `Eps` at slot 0** (`∀ α, (α → prop) → α`),
distinguished explicitly from CeTTa's current `egalPrims` where slot 0 is `.none`. -/
def egalWithEpsPrims : Prims :=
  primsOfList [some tpEps, some tpIn, some tpEmpty, some tpSetOp, some tpSetOp, some tpRepl, some tpSetOp]

theorem primsClosed_hoas : PrimsClosed hoasPrims := primsClosed_nil

theorem primsClosed_mizar : PrimsClosed mizarPrims := by
  apply primsClosed_ofList
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, reduceCtorEq, false_or] at ha
  rcases ha with rfl | rfl <;> exact isGroundSimpleTp_closed rfl

theorem primsClosed_hf : PrimsClosed hfPrims := by
  apply primsClosed_ofList
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, reduceCtorEq, false_or] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact isGroundSimpleTp_closed rfl

theorem primsClosed_egal : PrimsClosed egalPrims := by
  apply primsClosed_ofList
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, reduceCtorEq, false_or] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isGroundSimpleTp_closed rfl

theorem primsClosed_egalWithEps : PrimsClosed egalWithEpsPrims := by
  apply primsClosed_ofList
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact buildProfileTp_closed (levels := 1) (ast := .arr (.arr (.tpvar 0) .prop) (.tpvar 0)) rfl
  · exact isGroundSimpleTp_closed rfl
  · exact isGroundSimpleTp_closed rfl
  · exact isGroundSimpleTp_closed rfl
  · exact isGroundSimpleTp_closed rfl
  · exact isGroundSimpleTp_closed rfl
  · exact isGroundSimpleTp_closed rfl

/-- The 39 exact type shapes appearing across all 1,291 entries of `mg_prims_setmm`. -/
def setmmTypeShape (k : Fin 39) : Tp :=
  match k.val with
  | 0 => (.arr (.arr setTp (.arr setTp (.arr setTp (.arr setTp propTp)))) (.arr (.arr setTp (.arr setTp (.arr setTp (.arr setTp propTp)))) (.arr (.arr setTp (.arr setTp (.arr setTp (.arr setTp propTp)))) (.arr (.arr setTp (.arr setTp (.arr setTp (.arr setTp propTp)))) (.arr setTp propTp)))))
  | 1 => (.arr (.arr setTp (.arr setTp (.arr setTp propTp))) (.arr (.arr setTp (.arr setTp (.arr setTp propTp))) (.arr (.arr setTp (.arr setTp (.arr setTp propTp))) (.arr setTp propTp))))
  | 2 => (.arr (.arr setTp (.arr setTp (.arr setTp propTp))) (.arr setTp propTp))
  | 3 => (.arr (.arr setTp (.arr setTp propTp)) (.arr (.arr setTp (.arr setTp propTp)) (.arr (.arr setTp (.arr setTp propTp)) (.arr setTp propTp))))
  | 4 => (.arr (.arr setTp (.arr setTp propTp)) (.arr (.arr setTp (.arr setTp propTp)) (.arr setTp propTp)))
  | 5 => (.arr (.arr setTp (.arr setTp propTp)) (.arr (.arr setTp (.arr setTp propTp)) propTp))
  | 6 => (.arr (.arr setTp (.arr setTp propTp)) (.arr setTp propTp))
  | 7 => (.arr (.arr setTp (.arr setTp propTp)) propTp)
  | 8 => (.arr (.arr setTp propTp) (.arr (.arr setTp (.arr setTp propTp)) (.arr setTp propTp)))
  | 9 => (.arr (.arr setTp propTp) (.arr (.arr setTp (.arr setTp propTp)) propTp))
  | 10 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr setTp propTp)))))))))
  | 11 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr setTp propTp))))))))
  | 12 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr setTp propTp)))))))
  | 13 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr setTp propTp))))))
  | 14 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) propTp)))))
  | 15 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr setTp propTp)))))
  | 16 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr setTp propTp))))
  | 17 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) propTp)))
  | 18 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr setTp propTp)))
  | 19 => (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) propTp))
  | 20 => (.arr (.arr setTp propTp) (.arr setTp propTp))
  | 21 => (.arr (.arr setTp propTp) propTp)
  | 22 => (.arr propTp (.arr (.arr setTp propTp) (.arr (.arr setTp propTp) (.arr setTp propTp))))
  | 23 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp))))))))))))
  | 24 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp)))))))))))
  | 25 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp))))))))))
  | 26 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp)))))))))
  | 27 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp))))))))
  | 28 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp)))))))
  | 29 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp))))))
  | 30 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp)))))
  | 31 => (.arr propTp (.arr propTp (.arr propTp (.arr propTp propTp))))
  | 32 => (.arr propTp (.arr propTp (.arr propTp propTp)))
  | 33 => (.arr propTp (.arr propTp propTp))
  | 34 => (.arr propTp (.arr setTp (.arr setTp propTp)))
  | 35 => (.arr propTp propTp)
  | 36 => (.arr setTp (.arr setTp propTp))
  | 37 => (.arr setTp propTp)
  | _ => propTp

theorem setmmTypeShape_ground (k : Fin 39) : isGroundSimpleTp (setmmTypeShape k) = true := by
  have hall : ∀ x : Fin 39, isGroundSimpleTp (setmmTypeShape x) = true := by decide
  exact hall k

/-- Exact shape-index table of all 1,291 primitives in `mg_prims_setmm` (indices `0..1290`),
chunked in blocks of 100 for fast Lean elaboration without raising `maxRecDepth`. -/
def setmmShapeChunks : List (List (Fin 39)) :=
  [ [ 35, 33, 33, 33, 32, 32, 32, 33, 33, 36, 19, 38, 38, 32, 32, 21, 21, 21, 20, 19, 21, 21, 20, 7, 19,
      19, 9, 9, 9, 9, 8, 37, 34, 19, 8, 18, 18, 18, 19, 19, 18, 37, 22, 20, 20, 18, 16, 18, 16, 20,
      20, 4, 4, 5, 17, 6, 20, 4, 21, 37, 37, 19, 19, 19, 19, 19, 18, 20, 20, 20, 18, 18, 18, 21, 16,
      21, 37, 21, 20, 20, 21, 19, 17, 17, 17, 17, 18, 14, 8, 16, 2, 1, 20, 20, 37, 37, 37, 37, 37, 20 ],
    [ 20, 20, 37, 16, 21, 20, 18, 18, 37, 37, 37, 37, 37, 37, 37, 19, 18, 18, 37, 37, 4, 37, 37, 37, 37,
      37, 37, 16, 16, 18, 37, 37, 37, 37, 37, 37, 37, 37, 37, 20, 38, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 20 ],
    [ 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 18, 37, 37, 37, 20, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 16, 37, 37, 37, 37, 20, 37, 37, 20, 37, 37, 37, 37, 37, 18, 16, 15, 13, 12, 11,
      10, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 8, 4, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37 ],
    [ 20, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37 ],
    [ 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37 ],
    [ 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 20, 20, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37 ],
    [ 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 4, 37, 3, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37 ],
    [ 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37 ],
    [ 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 18, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 20, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 4, 20, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 20, 37, 37, 37, 37, 31, 16, 19, 19, 16, 17, 37, 37, 37, 37, 37, 37, 18, 37 ],
    [ 37, 37, 37, 37, 20, 37, 37, 37, 37, 37, 18, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 16, 16, 18, 16, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 18, 18, 37, 37, 37, 20, 37, 37, 37 ],
    [ 37, 20, 37, 37, 37, 37, 37, 37, 37, 37, 20, 20, 37, 20, 20, 18, 18, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 32, 18, 35, 20, 9, 20, 20, 18, 20, 20, 18, 20, 37, 37, 0, 37, 37, 37,
      37, 37, 37, 16, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 18, 7,
      7, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37 ],
    [ 18, 20, 20, 37, 37, 37, 37, 21, 37, 37, 21, 37, 37, 21, 21, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 19 ],
    [ 37, 37, 37, 37, 18, 37, 37, 33, 32, 33, 31, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 19, 18, 16, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37,
      37, 20, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 19, 19, 19, 9 ] ]

def setmmShapeIds : List (Fin 39) := setmmShapeChunks.flatten

/-- **SetMM profile (`-setmm`)**: all 1,291 primitives from `mg_prims_setmm`. -/
def setmmPrims : Prims :=
  primsOfList (setmmShapeIds.map fun k => some (setmmTypeShape k))

theorem setmmShapeIds_length : setmmShapeIds.length = 1291 := by
  rw [setmmShapeIds, List.length_flatten]
  decide

theorem primsClosed_setmm : PrimsClosed setmmPrims :=
  primsClosed_ofList_map setmmShapeIds setmmTypeShape
    (fun k => isGroundSimpleTp_closed (setmmTypeShape_ground k))

/-! ### 3.3 Closed-Profile Headline Corollaries (Zero Undischarged `PrimsClosed` Premise) -/

theorem egal_kernel_semantic_soundness {rs : Names} {T : FullIdxThy}
    (hreach : SearchFullReachableThy egalPrims rs T)
    (I : EnvInterpretation.{w} T.te)
    {p : Tm} {e : Pf} (hlazy : ThmCheckLazy T.te T.kt.erase p e) :
    let hinv := fullReachableThy_invariants primsClosed_egal hreach.toFullReachableThy
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      PropHolds T.te hinv.1 M p hlazy.1 hlazy.2.2.1 :=
  search_kernel_semantic_soundness primsClosed_egal hreach I hlazy

theorem egal_kernel_not_provable_falsity {rs : Names} {T : FullIdxThy}
    (hreach : SearchFullReachableThy egalPrims rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e :=
  search_kernel_not_provable_falsity primsClosed_egal hreach hnone

theorem hf_kernel_not_provable_falsity {rs : Names} {T : FullIdxThy}
    (hreach : SearchFullReachableThy hfPrims rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e :=
  search_kernel_not_provable_falsity primsClosed_hf hreach hnone

theorem mizar_kernel_not_provable_falsity {rs : Names} {T : FullIdxThy}
    (hreach : SearchFullReachableThy mizarPrims rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e :=
  search_kernel_not_provable_falsity primsClosed_mizar hreach hnone

theorem hoas_kernel_not_provable_falsity {rs : Names} {T : FullIdxThy}
    (hreach : SearchFullReachableThy hoasPrims rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e :=
  search_kernel_not_provable_falsity primsClosed_hoas hreach hnone

theorem setmm_kernel_not_provable_falsity {rs : Names} {T : FullIdxThy}
    (hreach : SearchFullReachableThy setmmPrims rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e :=
  search_kernel_not_provable_falsity primsClosed_setmm hreach hnone

/-! ## Section 4: Positive & Negative Controls -/

namespace Controls

def nY : Name := .o .nil
def nX : Name := .i .nil
def nD : Name := .o (.o .nil)

/-- **Negative control (`tm.reaches.tt`):** On the 2-definition cycle (`param X`, `def D := X`,
candidate `realize X := D -> False`), `tm.reaches.tt` CANNOT return `bool.f`, AND explicitly
evaluates to `bool.t`. -/
theorem two_def_cycle_checks_tt :
    let tt := ttPutFn (ttPutFn .nil nX (.param .prop) .z) nD (.defn .prop (.named nX)) (.s .z)
    let body : Tm := .imp (.named nD) falseStmt
    (¬ IndexedReachabilityGuard.Checks tt nX body .f) ∧
      IndexedReachabilityGuard.Checks tt nX body .t := by
  intro tt body
  constructor
  · intro hfalse
    have hno := IndexedReachabilityGuard.negative_excludes_reach hfalse
    apply hno
    refine ⟨nD, by decide, ?_⟩
    exact Relation.ReflTransGen.single ⟨.prop, .named nX, by decide, by decide⟩
  · have hgetD : ttGetFn tt nD = .defn .prop (.named nX) := by decide
    refine .root ?_ .hit
    refine .imp ?_ .binHit
    refine .named (eq := .f) (nameEq_iff.mpr (by decide)) ?_
    refine .unequal .nil ?_
    refine .enter (.left (.left .nil)) (.leftNil (nsEq_iff.mpr (by decide)))
      (ttGet_iff.mpr hgetD.symm) ?_
    refine .defn ?_
    refine .named (eq := .t) (nameEq_iff.mpr rfl) .equal

/-- **Negative control (`tm.reaches.ds`):** On the same 2-definition cycle in unindexed `Decls`,
`tm.reaches.ds` CANNOT return `bool.f`, AND explicitly evaluates to `bool.t`. -/
theorem two_def_cycle_checks_ds :
    let ds : Decls := .cons (.defn nD .prop (.named nX)) (.cons (.param nX .prop) .nil)
    let body : Tm := .imp (.named nD) falseStmt
    (¬ ChecksDS ds nX body .f) ∧ ChecksDS ds nX body .t := by
  intro ds body
  constructor
  · intro hfalse
    have hno := checksDS_false_excludes_reach hfalse
    apply hno
    refine ⟨nD, by decide, ?_⟩
    exact Relation.ReflTransGen.single ⟨.prop, .named nX, by decide, by decide⟩
  · refine .root ?_ .hit
    refine .imp ?_ .binHit
    refine .named (eq := .f) (nameEq_iff.mpr (by decide)) ?_
    refine .unequal .nil ?_
    refine .enter (.left (.left .nil)) (.leftNil (nsEq_iff.mpr (by decide)))
      (.defHit (nameEq_iff.mpr rfl)) ?_
    refine .defn ?_
    refine .named (eq := .t) (nameEq_iff.mpr rfl) .equal

/-- **Positive control (`tm.reaches.ds`):** On an acyclic realization (`param Y`, `param X`,
`def D := X`, realizing `X := Y`), `tm.reaches.ds` evaluates to `bool.f`. -/
theorem acyclic_realization_checks_ds :
    let ds : Decls :=
      .cons (.defn nD .prop (.named nX))
        (.cons (.param nX .prop) (.cons (.param nY .prop) .nil))
    ChecksDS ds nX (.named nY) .f := by
  intro ds
  refine .root (r := .miss (nsSingleFn nY)) ?_ .miss
  refine .named (eq := .f) (nameEq_iff.mpr (by decide)) ?_
  refine .unequal .nil ?_
  refine .enter (.left .nil) (.leftNil (nsEq_iff.mpr (by decide)))
    (.defNext (nameEq_iff.mpr (by decide))
      (.paramNext (nameEq_iff.mpr (by decide)) (.paramHit (nameEq_iff.mpr rfl))))
    .param

/-- **Positive end-to-end control (`egalPrims` + `SearchFullReachableThy`):**
Starting from `FullIdxThy.empty egalPrims .nil`, admits `param Y`, `param X`, `def D := X`,
and out-of-order acyclic realization `X := Y` via `SearchFullAdmitStep.admitDefRealizeSearch`
(using an explicit `IndexedReachabilityGuard.Checks ... .f` derivation), and establishes
unprovability of `False` via `egal_kernel_not_provable_falsity`. -/
theorem egal_search_acyclic_realization_consistent :
    ∃ T : FullIdxThy,
      SearchFullReachableThy egalPrims .nil T ∧
      ttGetFn T.te.tt nD = .defn .prop (.named nX) ∧
      ttGetFn T.te.tt nX = .defn .prop (.named nY) ∧
      (¬ ∃ e : Pf, ThmCheckLazy T.te T.kt.erase falseStmt e) := by
  let T0 := FullIdxThy.empty egalPrims .nil
  let T0a := { T0 with sp := stPutFn T0.sp nY (.param .prop) }
  let T0b := { T0a with sp := stPutFn T0a.sp nX (.param .prop) }
  let T1 : FullIdxThy :=
    { T0b with
      te := { T0b.te with tt := ttPutFn T0b.te.tt nY (.param .prop) T0b.nseq }
      nseq := .s T0b.nseq }
  let T2 : FullIdxThy :=
    { T1 with
      te := { T1.te with tt := ttPutFn T1.te.tt nX (.param .prop) T1.nseq }
      nseq := .s T1.nseq }
  let T3 : FullIdxThy :=
    { T2 with
      te := { T2.te with tt := ttPutFn T2.te.tt nD (.defn .prop (.named nX)) T2.nseq }
      nseq := .s T2.nseq }
  let T4 : FullIdxThy :=
    { T3 with
      te := { T3.te with tt := ttPutFn T3.te.tt nX (.defn .prop (.named nY)) T3.nseq }
      nseq := .s T3.nseq }
  have hS1 : SearchFullAdmitStep T0 T0a := .selectParamNew .prop rfl
  have hS2 : SearchFullAdmitStep T0a T0b := .selectParamNew .prop (by decide)
  have hPY : SearchFullAdmitStep T0b T1 := .admitParam ⟨rfl, rfl⟩ .prop (by decide)
  have hPX : SearchFullAdmitStep T1 T2 := .admitParam ⟨rfl, by decide⟩ .prop (by decide)
  have hgetX2 : ttGetFn T2.te.tt nX = .param .prop := by decide
  have hD : SearchFullAdmitStep T2 T3 :=
    .admitDef ⟨rfl, by decide⟩ .prop rfl .named
      (.named (ttGet_iff.mpr hgetX2.symm) .param)
  have hgetX3 : ttGetFn T3.te.tt nX = .param .prop := by decide
  have hgetY3 : ttGetFn T3.te.tt nY = .param .prop := by decide
  have hChecks : IndexedReachabilityGuard.Checks T3.te.tt nX (.named nY) .f := by
    refine .root (r := .miss (nsSingleFn nY)) ?_ .miss
    refine .named (eq := .f) (nameEq_iff.mpr (by decide)) ?_
    refine .unequal .nil ?_
    refine .enter (.left .nil) (.leftNil (nsEq_iff.mpr (by decide)))
      (ttGet_iff.mpr hgetY3.symm) .param
  have hReal : SearchFullAdmitStep T3 T4 :=
    .admitDefRealizeSearch
      (fun h => by have := h.2; rw [hgetX3] at this; cases this)
      hgetX3 .prop rfl .named (.named (ttGet_iff.mpr hgetY3.symm) .param) hChecks
  have hReach4 : SearchFullReachableThy egalPrims .nil T4 :=
    .step (.step (.step (.step (.step (.step .empty hS1) hS2) hPY) hPX) hD) hReal
  have hNoAxH : NoAxiomsOrOpenHoles T4.kt := by
    have hkt4 : T4.kt = .nil := rfl
    rw [hkt4]
    intro n p d
    constructor <;> (intro h; simp [ktGetMetaFn] at h)
  exact ⟨T4, hReach4, by decide, by decide, egal_kernel_not_provable_falsity hReach4 hNoAxH⟩

/-- **Polymorphic primitive parser control**: `buildProfileTp 1 (arr (tpvar 0) (tpvar 0))` produces
`∀ α, α → α`, which is closed and prefix-polymorphic, whereas an out-of-range `tpvar 1` is refused. -/
theorem poly_profile_prim_control :
    (∃ τ, buildProfileTp 1 (.arr (.tpvar 0) (.tpvar 0)) = some τ ∧
      tpFtv τ = 0 ∧ tpPolyShape τ = true) ∧
    buildProfileTp 1 (.tpvar 1) = none := by
  have hcl := buildProfileTp_closed (levels := 1) (ast := .arr (.tpvar 0) (.tpvar 0))
    (τ := .all (.arr (.var .z) (.var .z))) rfl
  exact ⟨⟨.all (.arr (.var .z) (.var .z)), rfl, hcl⟩, rfl⟩

end Controls

#print axioms search_kernel_semantic_soundness
#print axioms search_kernel_semantic_soundness_idx
#print axioms search_kernel_semantic_soundness_known
#print axioms search_kernel_not_provable_falsity
#print axioms search_kernel_not_provable_falsity_idx
#print axioms checksDS_false_excludes_reach
#print axioms checksDS_false_excludes_reach_tt
#print axioms buildProfileTp_closed
#print axioms primsClosed_hoas
#print axioms primsClosed_mizar
#print axioms primsClosed_hf
#print axioms primsClosed_egal
#print axioms primsClosed_setmm
#print axioms egal_kernel_semantic_soundness
#print axioms egal_kernel_not_provable_falsity
#print axioms hf_kernel_not_provable_falsity
#print axioms mizar_kernel_not_provable_falsity
#print axioms hoas_kernel_not_provable_falsity
#print axioms setmm_kernel_not_provable_falsity
#print axioms Controls.two_def_cycle_checks_tt
#print axioms Controls.two_def_cycle_checks_ds
#print axioms Controls.acyclic_realization_checks_ds
#print axioms Controls.egal_search_acyclic_realization_consistent
#print axioms Controls.poly_profile_prim_control

end Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims
