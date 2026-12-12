module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConvExt
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedMetatheory
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader

/-!
# Published Iota Equations and the Typed Conversion Rule `cv/extra` of `LeanKernel.tcalc`

The typed specification `TypedDefEq` has a constructor `extra` for the closed equations `eqs` of
the environment; lean4lean states inductive iota this way, as closed lambda-telescopes
(`VInductDecl.iotaRule`). The hosted kernel kept no table of equations: it stores each recursor
rule as `(rec-rule c nf rhs)` and checks it under the recursor's telescope. This module drafts the
change to the kernel's inductive admission that publishes the equations it already checks,
transcribes `extra` as one typed conversion rule that reads them, and proves both.

* **The admission change** (§1; `recEqDraftText`, decoded by the kernel's reader to
  `recEqDraftRules`, `#guard`ed). The check of a recursor rule opens the recursor's parameters,
  motives and minors (`chk-rr-pfx`) and the constructor's fields (`chk-rr-flds`) as locals, infers
  the type of the recursor applied to them, to the indices and to the constructor application, and
  checks the synthesized right side applied to the same locals at that type (`crrf/z`). It now also
  returns that left side and that type, closed over the binders it opened. Each rule yields
  `(triple L rhs T)`; tagged with the recursor's universe parameters (`rule-eqs`), the equations
  travel through the block check into the pending package, and a new admission stage
  `lp/step-ind-eq` publishes each as `(env-eq ps L rhs T)` after the recursors. Twenty kernel rules
  are replaced and three are new (`lpRulesPost`).
* **The theory with published equations** (§2). A store may hold `env-eq` facts besides the
  thirteen tables (`StoreHeadsOnlyEq`). Derivations move to a theory in which `cv/extra` reads its
  equation from the store as a side condition (`toResolved`); that theory derives every other
  judgment as the kernel does over the store without its equations (`resolved_helpersAsKernel`),
  so the rule lemmas of `LeanKernelConvExt` apply unchanged.
* **`cv/extra`** (§3, §4). The rule reads an `env-eq` fact and instantiates its three sides at as
  many levels as it has universe parameters (`same-len`, `lvls-ok`, `inst-lvls`). It is
  `TypedDefEq.extra` (`cvExtra_sound`), given `StoreEqSim` (every published equation is one of
  `eqs`) and, for universe-polymorphic equations, `PolyInstEq` (the level-normalized instance of an
  equation converts with the plain one). `PolyInstEq` holds for monomorphic equations
  (`PolyInstEq.of_monomorphic`) and in every well-formed environment (`polyInstEq_of_wellFormed`).
  `convExtra_sound` is `convExt_sound` with `cv/extra` installed; `convExtra_sound_wf` discharges
  the level conditions on constants and on equations.
* **Published = checked** (§5). A derived field or prefix check returns, as its left side and type,
  exactly the closure of the left side and the type that its `crrf/z` instance inferred, with the
  rule's right side checked at that type (`PubFlds`, `PubPfx`, `draft_published`); a rule-list
  check returns one such equation per rule and none for a constructor without a rule
  (`chkRrList_published`, `PubList.elems`); every equation the block check puts into the pending
  package is such an equation (`checkBlock_package`); and `lp/step-ind-eq`, the only rule that
  publishes an equation, publishes the head of the equation list of the package it takes
  (`stepEq_publishes`, `onlyStepEqPublishes_kernel`).
* **Controls** (§6). A `Nat`-like type `N` with `N.zero`, `N.succ`, an axiom `N.bad : N` and the
  recursor `N.rec` into `Type`. The two published equations
  `λ m z s. N.rec m z s N.zero ≡ λ m z s. z` and
  `λ m z s n. N.rec m z s (N.succ n) ≡ λ m z s n. s n (N.rec m z s n)` are derived by `cv/extra`
  and carried to `TypedDefEq` (`IotaCtl.zero_typed`, `IotaCtl.succ_typed`). Applied to the locals
  `m z s` (and `n`) and reduced, they are the computation rules `N.rec m z s N.zero ≡ z` and
  `N.rec m z s (N.succ n) ≡ s n (N.rec m z s n)` (`IotaCtl.zero_pointwise`,
  `IotaCtl.succ_pointwise`). No rule covers `N.bad`: no instance of `cv/extra` concludes its
  equation (`IotaCtl.bad_refused`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConvExtra

open TCalcSpec TCalcSpec.Text TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel TCalcSpec.LeanKernel.Spec
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLevels
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelFold
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelExpr
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPure
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConv
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTyping
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypingProj
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConvExt

private def carrierBeq : TCalcSpec.Sets.Carrier → TCalcSpec.Sets.Carrier → Bool
  | .spine c1 n1, .spine c2 n2 => c1 == c2 && n1 == n2
  | .args h1, .args h2 => h1 == h2
  | .set, .set => true
  | _, _ => false

mutual
private def premBeq : PaperPrem → PaperPrem → Bool
  | .atom p1 a1, .atom p2 a2 => p1 == p2 && Term.beqList a1 a2
  | .equal a1 b1, .equal a2 b2 => Term.beq a1 a2 && Term.beq b1 b2
  | .neq a1 b1, .neq a2 b2 => Term.beq a1 a2 && Term.beq b1 b2
  | .absent g1, .absent g2 => Term.beq g1 g2
  | .fresh x1 b1, .fresh x2 b2 => x1 == x2 && premListBeq b1 b2
  | .each e1 c1 k1 b1, .each e2 c2 k2 b2 =>
      e1 == e2 && carrierBeq c1 c2 && Term.beq k1 k2 && premBeq b1 b2
  | .withAssump f1 a1 b1, .withAssump f2 a2 b2 =>
      f1 == f2 && Term.beqList a1 a2 && premListBeq b1 b2
  | .reset f1 b1, .reset f2 b2 => f1 == f2 && premListBeq b1 b2
  | .empty f1, .empty f2 => f1 == f2
  | _, _ => false

private def premListBeq : List PaperPrem → List PaperPrem → Bool
  | [], [] => true
  | x :: xs, y :: ys => premBeq x y && premListBeq xs ys
  | _, _ => false
end

private def ruleListBeq : List PaperRule → List PaperRule → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 =>
      r1.kind == r2.kind && r1.name == r2.name && r1.localNames == r2.localNames &&
        premListBeq r1.prems r2.prems && Term.beqList r1.concls r2.concls && ruleListBeq rs1 rs2
  | _, _ => false

/-! ## 1. The admission change and the rule `cv/extra`, in the kernel's syntax -/

/-- The change to Part 6 of `LeanKernel.tcalc` (not installed in the kernel file): the rules it
replaces or adds, the modes of the judgments whose arity changes, and the new store table. -/
def recEqDraftText : String :=
";; 6c-6e (draft). Published iota equations.
;;     The check of a recursor rule opens the recursor's parameters, motives and minors
;;     (chk-rr-pfx) and the constructor's fields (chk-rr-flds) as locals, infers the type of the
;;     recursor applied to them, to the indices and to the constructor application, and checks the
;;     synthesized right side applied to the same locals at that type. It now returns that left
;;     side and that type, closed over the binders it opened, as a lambda- and a pi-telescope.
;;     Each rule yields (triple L rhs T), tagged with the recursor's universe parameters, carried
;;     in the pending package, and published as (env-eq ps L rhs T) after the recursors.
(infer ind/check-block
  (policy-unsafe-ok $isU $allowU) (bool-to-safety $isU $saf) (nm-distinct $lps tt)
  (id-tm (cons (ind-entry (ihdr $leadNm $lps $leadTy) (ind-counts $np $lni $lnn)
                          (imeta $allNms $lcs (ind-flags $lr $lfl $isU))) $rest) $expTypes)
  (entry-names $expTypes $allNms) (entry-names $expCtors $ecNms) (entry-names $expRecs $erNms)
  (list-app $allNms $ecNms $tcNms) (list-app $tcNms $erNms $allExp)
  (nms-not-nested $allExp) (nms-not-reserved-quot $allExp) (nm-distinct $allExp tt) (nms-all-fresh $allExp)
  (build-raw-types $expTypes $expCtors $lps $np $isU $allNms $userRaw $declCNms)
  (nm-distinct $declCNms tt) (same-len $declCNms $ecNms tt) (map-lvl-param $lps $lvls)
  (nested-to-mutual (triple $np $lvls (pair $allNms $userRaw)) $aux $mutRaw)
  (id-tm $aux (pair $nn (pair $nauxs $_)))
  (with (CtxSafety unit $saf)
    (check-mutual-in $lps $lps $lvls $saf $np $isU $leadTy $mutRaw $nauxs $nis $isRec $isRefl $isLarge $derRecs))
  (restore-nested-recs (triple $np $leadNm $allNms) $mutRaw $aux $derRecs $finRecs)
  (verify-types $expTypes $nis $nn $isRec $isRefl)
  (verify-recs $isLarge $expRecs $finRecs $allNms $ecNms $admitRecs)
  (with (CtxSafety unit $saf)
    (check-recursors $expTypes $expCtors $admitRecs $saf $allNms $np $eqs))
  --- (check-ind-block $allowU
        (cons (ind-entry (ihdr $leadNm $lps $leadTy) (ind-counts $np $lni $lnn)
                         (imeta $allNms $lcs (ind-flags $lr $lfl $isU))) $rest)
        $expCtors $expRecs (pending-pkg $saf $expTypes (pair $expCtors (pair $admitRecs $eqs)))))
(infer chkr/go   (with-ind-sigs $ts $cs $rs $saf $allNms $np $eqs)
                 --- (check-recursors $ts $cs $rs $saf $allNms $np $eqs))
(infer wis/cons  (with (TmpSig $nm (sig $lps $ty $saf)) (with-ind-sigs $ts $cs $rs $saf $allNms $np $eqs))
                 --- (with-ind-sigs (cons (ind-entry (ihdr $nm $lps $ty) $_ $_) $ts) $cs $rs $saf $allNms $np $eqs))
(infer wis/nil   (with-ctor-sigs $cs $rs $saf $allNms $np $eqs)
                 --- (with-ind-sigs nil $cs $rs $saf $allNms $np $eqs))
(infer wcs/cons  (with (TmpSig $nm (sig $lps $ty $saf)) (with-ctor-sigs $cs $rs $saf $allNms $np $eqs))
                 --- (with-ctor-sigs (cons (ctor-entry (ihdr $nm $lps $ty) $_ $_) $cs) $rs $saf $allNms $np $eqs))
(infer wcs/nil   (chk-rec-tys $rs) (with-rec-sigs $rs $rs $saf $allNms $np $eqs)
                 --- (with-ctor-sigs nil $rs $saf $allNms $np $eqs))
(infer wrs/cons  (with (TmpSig $nm (sig $lps $ty $saf)) (with-rec-sigs $rest $allRs $saf $allNms $np $eqs))
                 --- (with-rec-sigs (cons (rec-entry (ihdr $nm $lps $ty) $_ $_) $rest) $allRs $saf $allNms $np $eqs))
(infer wrs/nil   (chk-rec-rules-all $allRs $allNms $np $eqs)
                 --- (with-rec-sigs nil $allRs $_ $allNms $np $eqs))
(infer crra/nil  --- (chk-rec-rules-all nil $_ $_ nil))
(infer crra/cons (Nat.add $rnp $nmot $pm) (Nat.add $pm $nmin $pfx) (map-lvl-param $rlps $rlvls)
                 (chk-rr-in-lps $rlps $rnm $rlvls $rty $pfx $ni $rls $allNms $np $es)
                 (rule-eqs $rlps $es $eqs1)
                 (chk-rec-rules-all $rs $allNms $np $eqs2) (list-app $eqs1 $eqs2 $eqs)
                 --- (chk-rec-rules-all (cons (rec-entry (ihdr $rnm $rlps $rty)
                                                         (rshape $_ (pair $rnp $ni) (pair $nmot $nmin))
                                                         (rbody $rls $_ $_)) $rs) $allNms $np $eqs))
(infer reqs/nil  --- (rule-eqs $_ nil nil))
(infer reqs/cons (rule-eqs $ps $es $qs)
                 --- (rule-eqs $ps (cons $e $es) (cons (pair $ps $e) $qs)))
(infer crrl/cons (with (LParam $p) (chk-rr-in-lps $ps $rnm $rlvls $rty $pfx $ni $rls $allNms $np $es))
                 --- (chk-rr-in-lps (cons $p $ps) $rnm $rlvls $rty $pfx $ni $rls $allNms $np $es))
(infer crrl/nil  (chk-rr-list $rnm $rlvls $rty $pfx $ni $rls $allNms $np $es)
                 --- (chk-rr-in-lps nil $rnm $rlvls $rty $pfx $ni $rls $allNms $np $es))
(infer crri/nil  --- (chk-rr-list $_ $_ $_ $_ $_ nil $_ $_ nil))
(infer crri/cons (infer $rhs $_)
                 (chk-rr-pfx $pfx $rty nil $rnm $rlvls $ni $c $nf $rhs $allNms $np $L $T)
                 (chk-rr-list $rnm $rlvls $rty $pfx $ni $rls $allNms $np $es)
                 --- (chk-rr-list $rnm $rlvls $rty $pfx $ni (cons (rec-rule $c $nf $rhs) $rls) $allNms $np
                                  (cons (triple $L $rhs $T) $es)))
(infer crrp/s    (check (/= $rem 0)) (Nat.sub $rem 1 $r') (whnf $ty (Pi $d (x. ($b x))))
                 (fresh $x (with (Local $x (cdecl $d))
                   (chk-rr-pfx $r' ($b $x) (cons $x $acc) $rnm $rlvls $ni $c $nf $rhs $allNms $np ($L $x) ($T $x))))
                 --- (chk-rr-pfx $rem $ty $acc $rnm $rlvls $ni $c $nf $rhs $allNms $np
                                 (Lam $d (x. ($L x))) (Pi $d (x. ($T x)))))
(infer crrp/z    (list-rev $acc nil $pfxVars)
                 (peel-idx-maj $ni $ty $allNms $np $O $ol $onp $ops)
                 (const-sig $c (sig $clps $cty $_)) (same-len $ol $clps tt)
                 (inst-lvls $clps $ol $cty $cty1) (inst-pi-params $cty1 $ops $fty)
                 (chk-rr-flds $nf $fty nil $rnm $rlvls $pfxVars $ni $O $ol $onp $ops $c $rhs $L $T)
                 --- (chk-rr-pfx 0 $ty $acc $rnm $rlvls $ni $c $nf $rhs $allNms $np $L $T))
(infer crrf/s    (check (/= $rem 0)) (Nat.sub $rem 1 $r') (whnf $fty (Pi $fd (x. ($fb x))))
                 (fresh $f (with (Local $f (cdecl $fd))
                   (chk-rr-flds $r' ($fb $f) (cons $f $acc) $rnm $rlvls $pfxVars $ni $O $ol $onp $ops $c $rhs
                                ($L $f) ($T $f))))
                 --- (chk-rr-flds $rem $fty $acc $rnm $rlvls $pfxVars $ni $O $ol $onp $ops $c $rhs
                                  (Lam $fd (x. ($L x))) (Pi $fd (x. ($T x)))))
(infer crrf/z    (list-rev $acc nil $flds)
                 (whnf $fty $wret) (e-spine $wret nil (Const $O $ol') $cas) (lvls-eq $ol' $ol)
                 (list-drop $onp $cas (some $idxs)) (list-len $idxs $ni)
                 (list-app $ops $flds $cArgs) (e-mk-apps (Const $c $ol) $cArgs $cApp)
                 (list-app $pfxVars $idxs $pi) (list-app $pi (cons $cApp nil) $lhsArgs)
                 (e-mk-apps (Const $rnm $rlvls) $lhsArgs $lhs)
                 (list-app $pfxVars $flds $rhsArgs) (e-mk-apps $rhs $rhsArgs $rhsApp)
                 (infer $lhs $lhsTy) (check-ty $rhsApp $lhsTy)
                 --- (chk-rr-flds 0 $fty $acc $rnm $rlvls $pfxVars $ni $O $ol $onp $ops $c $rhs $lhs $lhsTy))
(admit lp/step-ind-rec
  (read (cmd-step-ind-rec $tok $next)) (check (/= $tok $next))
  (ind-lock lock-key unit) (absent (pending-ind $next $_))
  (take (pending-ind $tok (pending-pkg $saf nil
          (pair nil (pair (cons (rec-entry (ihdr $nm $lps $ty) $shp $rb) $rs) $eqs)))))
  (absent (env-tag $nm $_))
  --- (env-tag $nm tag-rec) (env-sig $nm (sig $lps $ty $saf))
      (env-rec $nm (rec-entry (ihdr $nm $lps $ty) $shp $rb))
      (pending-ind $next (pending-pkg $saf nil (pair nil (pair $rs $eqs)))))
(admit lp/step-ind-eq
  (read (cmd-step-ind-eq $tok $next)) (check (/= $tok $next))
  (ind-lock lock-key unit) (absent (pending-ind $next $_))
  (take (pending-ind $tok (pending-pkg $saf nil
          (pair nil (pair nil (cons (pair $ps (triple $l $r $t)) $eqs))))))
  --- (env-eq $ps $l $r $t)
      (pending-ind $next (pending-pkg $saf nil (pair nil (pair nil $eqs)))))
(admit lp/end-ind
  (read (cmd-end-ind $tok)) (take (ind-lock lock-key unit))
  (take (pending-ind $tok (pending-pkg $_ nil (pair nil (pair nil nil)))))
  --- (ind-committed $tok unit))
(mode check-recursors   (in $ts $cs $rs $saf $allNms $np) (out $eqs))
(mode with-ind-sigs     (in $ts $cs $rs $saf $allNms $np) (out $eqs))
(mode with-ctor-sigs    (in $cs $rs $saf $allNms $np) (out $eqs))
(mode with-rec-sigs     (in $rest $allRs $saf $allNms $np) (out $eqs))
(mode chk-rec-rules-all (in $rs $allNms $np) (out $eqs))
(mode rule-eqs          (in $ps $es) (out $qs))
(mode chk-rr-in-lps     (in $ps $rnm $rlvls $rty $pfx $ni $rls $allNms $np) (out $es))
(mode chk-rr-list       (in $rnm $rlvls $rty $pfx $ni $rls $allNms $np) (out $es))
(mode chk-rr-pfx        (in $rem $ty $acc $rnm $rlvls $ni $c $nf $rhs $allNms $np) (out $L $T))
(mode chk-rr-flds       (in $rem $fty $acc $rnm $rlvls $pfxVars $ni $O $ol $onp $ops $c $rhs) (out $L $T))
(store-set env-eq 4)
"

def dCheckBlock : PaperRule :=
  { kind := .infer, name := "ind/check-block", localNames := ["$isU", "$allowU", "$saf", "$lps", "$leadNm", "$leadTy", "$np", "$lni", "$lnn", "$allNms", "$lcs", "$lr", "$lfl", "$rest", "$expTypes", "$expCtors", "$ecNms", "$expRecs", "$erNms", "$tcNms", "$allExp", "$userRaw", "$declCNms", "$lvls", "$aux", "$mutRaw", "$nn", "$nauxs", "$_", "$nis", "$isRec", "$isRefl", "$isLarge", "$derRecs", "$finRecs", "$admitRecs", "$eqs"],
    prems := [.atom "policy-unsafe-ok" [(.loc 0), (.loc 1)],
      .atom "bool-to-safety" [(.loc 0), (.loc 2)],
      .atom "nm-distinct" [(.loc 3), (.app "tt" [])],
      .atom "id-tm" [(.app "cons" [(.app "ind-entry" [(.app "ihdr" [(.loc 4), (.loc 3), (.loc 5)]), (.app "ind-counts" [(.loc 6), (.loc 7), (.loc 8)]), (.app "imeta" [(.loc 9), (.loc 10), (.app "ind-flags" [(.loc 11), (.loc 12), (.loc 0)])])]), (.loc 13)]), (.loc 14)],
      .atom "entry-names" [(.loc 14), (.loc 9)],
      .atom "entry-names" [(.loc 15), (.loc 16)],
      .atom "entry-names" [(.loc 17), (.loc 18)],
      .atom "list-app" [(.loc 9), (.loc 16), (.loc 19)],
      .atom "list-app" [(.loc 19), (.loc 18), (.loc 20)],
      .atom "nms-not-nested" [(.loc 20)],
      .atom "nms-not-reserved-quot" [(.loc 20)],
      .atom "nm-distinct" [(.loc 20), (.app "tt" [])],
      .atom "nms-all-fresh" [(.loc 20)],
      .atom "build-raw-types" [(.loc 14), (.loc 15), (.loc 3), (.loc 6), (.loc 0), (.loc 9), (.loc 21), (.loc 22)],
      .atom "nm-distinct" [(.loc 22), (.app "tt" [])],
      .atom "same-len" [(.loc 22), (.loc 16), (.app "tt" [])],
      .atom "map-lvl-param" [(.loc 3), (.loc 23)],
      .atom "nested-to-mutual" [(.app "triple" [(.loc 6), (.loc 23), (.app "pair" [(.loc 9), (.loc 21)])]), (.loc 24), (.loc 25)],
      .atom "id-tm" [(.loc 24), (.app "pair" [(.loc 26), (.app "pair" [(.loc 27), (.loc 28)])])],
      .withAssump "CtxSafety" [(.app "unit" []), (.loc 2)] [.atom "check-mutual-in" [(.loc 3), (.loc 3), (.loc 23), (.loc 2), (.loc 6), (.loc 0), (.loc 5), (.loc 25), (.loc 27), (.loc 29), (.loc 30), (.loc 31), (.loc 32), (.loc 33)]],
      .atom "restore-nested-recs" [(.app "triple" [(.loc 6), (.loc 4), (.loc 9)]), (.loc 25), (.loc 24), (.loc 33), (.loc 34)],
      .atom "verify-types" [(.loc 14), (.loc 29), (.loc 26), (.loc 30), (.loc 31)],
      .atom "verify-recs" [(.loc 32), (.loc 17), (.loc 34), (.loc 9), (.loc 16), (.loc 35)],
      .withAssump "CtxSafety" [(.app "unit" []), (.loc 2)] [.atom "check-recursors" [(.loc 14), (.loc 15), (.loc 35), (.loc 2), (.loc 9), (.loc 6), (.loc 36)]]],
    concls := [(.app "check-ind-block" [(.loc 1), (.app "cons" [(.app "ind-entry" [(.app "ihdr" [(.loc 4), (.loc 3), (.loc 5)]), (.app "ind-counts" [(.loc 6), (.loc 7), (.loc 8)]), (.app "imeta" [(.loc 9), (.loc 10), (.app "ind-flags" [(.loc 11), (.loc 12), (.loc 0)])])]), (.loc 13)]), (.loc 15), (.loc 17), (.app "pending-pkg" [(.loc 2), (.loc 14), (.app "pair" [(.loc 15), (.app "pair" [(.loc 35), (.loc 36)])])])])] }

def dChkrGo : PaperRule :=
  { kind := .infer, name := "chkr/go", localNames := ["$ts", "$cs", "$rs", "$saf", "$allNms", "$np", "$eqs"],
    prems := [.atom "with-ind-sigs" [(.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4), (.loc 5), (.loc 6)]],
    concls := [(.app "check-recursors" [(.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4), (.loc 5), (.loc 6)])] }

def dWisCons : PaperRule :=
  { kind := .infer, name := "wis/cons", localNames := ["$nm", "$lps", "$ty", "$saf", "$ts", "$cs", "$rs", "$allNms", "$np", "$eqs", "$_", "$_"],
    prems := [.withAssump "TmpSig" [(.loc 0), (.app "sig" [(.loc 1), (.loc 2), (.loc 3)])] [.atom "with-ind-sigs" [(.loc 4), (.loc 5), (.loc 6), (.loc 3), (.loc 7), (.loc 8), (.loc 9)]]],
    concls := [(.app "with-ind-sigs" [(.app "cons" [(.app "ind-entry" [(.app "ihdr" [(.loc 0), (.loc 1), (.loc 2)]), (.loc 10), (.loc 11)]), (.loc 4)]), (.loc 5), (.loc 6), (.loc 3), (.loc 7), (.loc 8), (.loc 9)])] }

def dWisNil : PaperRule :=
  { kind := .infer, name := "wis/nil", localNames := ["$cs", "$rs", "$saf", "$allNms", "$np", "$eqs"],
    prems := [.atom "with-ctor-sigs" [(.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4), (.loc 5)]],
    concls := [(.app "with-ind-sigs" [(.app "nil" []), (.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4), (.loc 5)])] }

def dWcsCons : PaperRule :=
  { kind := .infer, name := "wcs/cons", localNames := ["$nm", "$lps", "$ty", "$saf", "$cs", "$rs", "$allNms", "$np", "$eqs", "$_", "$_"],
    prems := [.withAssump "TmpSig" [(.loc 0), (.app "sig" [(.loc 1), (.loc 2), (.loc 3)])] [.atom "with-ctor-sigs" [(.loc 4), (.loc 5), (.loc 3), (.loc 6), (.loc 7), (.loc 8)]]],
    concls := [(.app "with-ctor-sigs" [(.app "cons" [(.app "ctor-entry" [(.app "ihdr" [(.loc 0), (.loc 1), (.loc 2)]), (.loc 9), (.loc 10)]), (.loc 4)]), (.loc 5), (.loc 3), (.loc 6), (.loc 7), (.loc 8)])] }

def dWcsNil : PaperRule :=
  { kind := .infer, name := "wcs/nil", localNames := ["$rs", "$saf", "$allNms", "$np", "$eqs"],
    prems := [.atom "chk-rec-tys" [(.loc 0)],
      .atom "with-rec-sigs" [(.loc 0), (.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4)]],
    concls := [(.app "with-ctor-sigs" [(.app "nil" []), (.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4)])] }

def dWrsCons : PaperRule :=
  { kind := .infer, name := "wrs/cons", localNames := ["$nm", "$lps", "$ty", "$saf", "$rest", "$allRs", "$allNms", "$np", "$eqs", "$_", "$_"],
    prems := [.withAssump "TmpSig" [(.loc 0), (.app "sig" [(.loc 1), (.loc 2), (.loc 3)])] [.atom "with-rec-sigs" [(.loc 4), (.loc 5), (.loc 3), (.loc 6), (.loc 7), (.loc 8)]]],
    concls := [(.app "with-rec-sigs" [(.app "cons" [(.app "rec-entry" [(.app "ihdr" [(.loc 0), (.loc 1), (.loc 2)]), (.loc 9), (.loc 10)]), (.loc 4)]), (.loc 5), (.loc 3), (.loc 6), (.loc 7), (.loc 8)])] }

def dWrsNil : PaperRule :=
  { kind := .infer, name := "wrs/nil", localNames := ["$allRs", "$allNms", "$np", "$eqs", "$_"],
    prems := [.atom "chk-rec-rules-all" [(.loc 0), (.loc 1), (.loc 2), (.loc 3)]],
    concls := [(.app "with-rec-sigs" [(.app "nil" []), (.loc 0), (.loc 4), (.loc 1), (.loc 2), (.loc 3)])] }

def dCrraNil : PaperRule :=
  { kind := .infer, name := "crra/nil", localNames := ["$_", "$_"],
    prems := [],
    concls := [(.app "chk-rec-rules-all" [(.app "nil" []), (.loc 0), (.loc 1), (.app "nil" [])])] }

def dCrraCons : PaperRule :=
  { kind := .infer, name := "crra/cons", localNames := ["$rnp", "$nmot", "$pm", "$nmin", "$pfx", "$rlps", "$rlvls", "$rnm", "$rty", "$ni", "$rls", "$allNms", "$np", "$es", "$eqs1", "$rs", "$eqs2", "$eqs", "$_", "$_", "$_"],
    prems := [.atom "Nat.add" [(.loc 0), (.loc 1), (.loc 2)],
      .atom "Nat.add" [(.loc 2), (.loc 3), (.loc 4)],
      .atom "map-lvl-param" [(.loc 5), (.loc 6)],
      .atom "chk-rr-in-lps" [(.loc 5), (.loc 7), (.loc 6), (.loc 8), (.loc 4), (.loc 9), (.loc 10), (.loc 11), (.loc 12), (.loc 13)],
      .atom "rule-eqs" [(.loc 5), (.loc 13), (.loc 14)],
      .atom "chk-rec-rules-all" [(.loc 15), (.loc 11), (.loc 12), (.loc 16)],
      .atom "list-app" [(.loc 14), (.loc 16), (.loc 17)]],
    concls := [(.app "chk-rec-rules-all" [(.app "cons" [(.app "rec-entry" [(.app "ihdr" [(.loc 7), (.loc 5), (.loc 8)]), (.app "rshape" [(.loc 18), (.app "pair" [(.loc 0), (.loc 9)]), (.app "pair" [(.loc 1), (.loc 3)])]), (.app "rbody" [(.loc 10), (.loc 19), (.loc 20)])]), (.loc 15)]), (.loc 11), (.loc 12), (.loc 17)])] }

def dReqsNil : PaperRule :=
  { kind := .infer, name := "reqs/nil", localNames := ["$_"],
    prems := [],
    concls := [(.app "rule-eqs" [(.loc 0), (.app "nil" []), (.app "nil" [])])] }

def dReqsCons : PaperRule :=
  { kind := .infer, name := "reqs/cons", localNames := ["$ps", "$es", "$qs", "$e"],
    prems := [.atom "rule-eqs" [(.loc 0), (.loc 1), (.loc 2)]],
    concls := [(.app "rule-eqs" [(.loc 0), (.app "cons" [(.loc 3), (.loc 1)]), (.app "cons" [(.app "pair" [(.loc 0), (.loc 3)]), (.loc 2)])])] }

def dCrrlCons : PaperRule :=
  { kind := .infer, name := "crrl/cons", localNames := ["$p", "$ps", "$rnm", "$rlvls", "$rty", "$pfx", "$ni", "$rls", "$allNms", "$np", "$es"],
    prems := [.withAssump "LParam" [(.loc 0)] [.atom "chk-rr-in-lps" [(.loc 1), (.loc 2), (.loc 3), (.loc 4), (.loc 5), (.loc 6), (.loc 7), (.loc 8), (.loc 9), (.loc 10)]]],
    concls := [(.app "chk-rr-in-lps" [(.app "cons" [(.loc 0), (.loc 1)]), (.loc 2), (.loc 3), (.loc 4), (.loc 5), (.loc 6), (.loc 7), (.loc 8), (.loc 9), (.loc 10)])] }

def dCrrlNil : PaperRule :=
  { kind := .infer, name := "crrl/nil", localNames := ["$rnm", "$rlvls", "$rty", "$pfx", "$ni", "$rls", "$allNms", "$np", "$es"],
    prems := [.atom "chk-rr-list" [(.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4), (.loc 5), (.loc 6), (.loc 7), (.loc 8)]],
    concls := [(.app "chk-rr-in-lps" [(.app "nil" []), (.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4), (.loc 5), (.loc 6), (.loc 7), (.loc 8)])] }

def dCrriNil : PaperRule :=
  { kind := .infer, name := "crri/nil", localNames := ["$_", "$_", "$_", "$_", "$_", "$_", "$_"],
    prems := [],
    concls := [(.app "chk-rr-list" [(.loc 0), (.loc 1), (.loc 2), (.loc 3), (.loc 4), (.app "nil" []), (.loc 5), (.loc 6), (.app "nil" [])])] }

def dCrriCons : PaperRule :=
  { kind := .infer, name := "crri/cons", localNames := ["$rhs", "$_", "$pfx", "$rty", "$rnm", "$rlvls", "$ni", "$c", "$nf", "$allNms", "$np", "$L", "$T", "$rls", "$es"],
    prems := [.atom "infer" [(.loc 0), (.loc 1)],
      .atom "chk-rr-pfx" [(.loc 2), (.loc 3), (.app "nil" []), (.loc 4), (.loc 5), (.loc 6), (.loc 7), (.loc 8), (.loc 0), (.loc 9), (.loc 10), (.loc 11), (.loc 12)],
      .atom "chk-rr-list" [(.loc 4), (.loc 5), (.loc 3), (.loc 2), (.loc 6), (.loc 13), (.loc 9), (.loc 10), (.loc 14)]],
    concls := [(.app "chk-rr-list" [(.loc 4), (.loc 5), (.loc 3), (.loc 2), (.loc 6), (.app "cons" [(.app "rec-rule" [(.loc 7), (.loc 8), (.loc 0)]), (.loc 13)]), (.loc 9), (.loc 10), (.app "cons" [(.app "triple" [(.loc 11), (.loc 0), (.loc 12)]), (.loc 14)])])] }

def dCrrpS : PaperRule :=
  { kind := .infer, name := "crrp/s", localNames := ["$rem", "$r'", "$ty", "$d", "$b", "", "$acc", "$rnm", "$rlvls", "$ni", "$c", "$nf", "$rhs", "$allNms", "$np", "$L", "$T"],
    prems := [.neq (.loc 0) (.code 0),
      .atom "Nat.sub" [(.loc 0), (.code 1), (.loc 1)],
      .atom "whnf" [(.loc 2), (.app "Pi" [(.loc 3), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))])],
      .fresh 5 [.withAssump "Local" [(.loc 5), (.app "cdecl" [(.loc 3)])] [.atom "chk-rr-pfx" [(.loc 1), (.app "@apply" [(.loc 4), (.loc 5)]), (.app "cons" [(.loc 5), (.loc 6)]), (.loc 7), (.loc 8), (.loc 9), (.loc 10), (.loc 11), (.loc 12), (.loc 13), (.loc 14), (.app "@apply" [(.loc 15), (.loc 5)]), (.app "@apply" [(.loc 16), (.loc 5)])]]]],
    concls := [(.app "chk-rr-pfx" [(.loc 0), (.loc 2), (.loc 6), (.loc 7), (.loc 8), (.loc 9), (.loc 10), (.loc 11), (.loc 12), (.loc 13), (.loc 14), (.app "Lam" [(.loc 3), (.lam (.app "@apply" [(.loc 15), (.bvar 0)]))]), (.app "Pi" [(.loc 3), (.lam (.app "@apply" [(.loc 16), (.bvar 0)]))])])] }

def dCrrpZ : PaperRule :=
  { kind := .infer, name := "crrp/z", localNames := ["$acc", "$pfxVars", "$ni", "$ty", "$allNms", "$np", "$O", "$ol", "$onp", "$ops", "$c", "$clps", "$cty", "$_", "$cty1", "$fty", "$nf", "$rnm", "$rlvls", "$rhs", "$L", "$T"],
    prems := [.atom "list-rev" [(.loc 0), (.app "nil" []), (.loc 1)],
      .atom "peel-idx-maj" [(.loc 2), (.loc 3), (.loc 4), (.loc 5), (.loc 6), (.loc 7), (.loc 8), (.loc 9)],
      .atom "const-sig" [(.loc 10), (.app "sig" [(.loc 11), (.loc 12), (.loc 13)])],
      .atom "same-len" [(.loc 7), (.loc 11), (.app "tt" [])],
      .atom "inst-lvls" [(.loc 11), (.loc 7), (.loc 12), (.loc 14)],
      .atom "inst-pi-params" [(.loc 14), (.loc 9), (.loc 15)],
      .atom "chk-rr-flds" [(.loc 16), (.loc 15), (.app "nil" []), (.loc 17), (.loc 18), (.loc 1), (.loc 2), (.loc 6), (.loc 7), (.loc 8), (.loc 9), (.loc 10), (.loc 19), (.loc 20), (.loc 21)]],
    concls := [(.app "chk-rr-pfx" [(.code 0), (.loc 3), (.loc 0), (.loc 17), (.loc 18), (.loc 2), (.loc 10), (.loc 16), (.loc 19), (.loc 4), (.loc 5), (.loc 20), (.loc 21)])] }

def dCrrfS : PaperRule :=
  { kind := .infer, name := "crrf/s", localNames := ["$rem", "$r'", "$fty", "$fd", "$fb", "", "$acc", "$rnm", "$rlvls", "$pfxVars", "$ni", "$O", "$ol", "$onp", "$ops", "$c", "$rhs", "$L", "$T"],
    prems := [.neq (.loc 0) (.code 0),
      .atom "Nat.sub" [(.loc 0), (.code 1), (.loc 1)],
      .atom "whnf" [(.loc 2), (.app "Pi" [(.loc 3), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))])],
      .fresh 5 [.withAssump "Local" [(.loc 5), (.app "cdecl" [(.loc 3)])] [.atom "chk-rr-flds" [(.loc 1), (.app "@apply" [(.loc 4), (.loc 5)]), (.app "cons" [(.loc 5), (.loc 6)]), (.loc 7), (.loc 8), (.loc 9), (.loc 10), (.loc 11), (.loc 12), (.loc 13), (.loc 14), (.loc 15), (.loc 16), (.app "@apply" [(.loc 17), (.loc 5)]), (.app "@apply" [(.loc 18), (.loc 5)])]]]],
    concls := [(.app "chk-rr-flds" [(.loc 0), (.loc 2), (.loc 6), (.loc 7), (.loc 8), (.loc 9), (.loc 10), (.loc 11), (.loc 12), (.loc 13), (.loc 14), (.loc 15), (.loc 16), (.app "Lam" [(.loc 3), (.lam (.app "@apply" [(.loc 17), (.bvar 0)]))]), (.app "Pi" [(.loc 3), (.lam (.app "@apply" [(.loc 18), (.bvar 0)]))])])] }

def dCrrfZ : PaperRule :=
  { kind := .infer, name := "crrf/z", localNames := ["$acc", "$flds", "$fty", "$wret", "$O", "$ol'", "$cas", "$ol", "$onp", "$idxs", "$ni", "$ops", "$cArgs", "$c", "$cApp", "$pfxVars", "$pi", "$lhsArgs", "$rnm", "$rlvls", "$lhs", "$rhsArgs", "$rhs", "$rhsApp", "$lhsTy"],
    prems := [.atom "list-rev" [(.loc 0), (.app "nil" []), (.loc 1)],
      .atom "whnf" [(.loc 2), (.loc 3)],
      .atom "e-spine" [(.loc 3), (.app "nil" []), (.app "Const" [(.loc 4), (.loc 5)]), (.loc 6)],
      .atom "lvls-eq" [(.loc 5), (.loc 7)],
      .atom "list-drop" [(.loc 8), (.loc 6), (.app "some" [(.loc 9)])],
      .atom "list-len" [(.loc 9), (.loc 10)],
      .atom "list-app" [(.loc 11), (.loc 1), (.loc 12)],
      .atom "e-mk-apps" [(.app "Const" [(.loc 13), (.loc 7)]), (.loc 12), (.loc 14)],
      .atom "list-app" [(.loc 15), (.loc 9), (.loc 16)],
      .atom "list-app" [(.loc 16), (.app "cons" [(.loc 14), (.app "nil" [])]), (.loc 17)],
      .atom "e-mk-apps" [(.app "Const" [(.loc 18), (.loc 19)]), (.loc 17), (.loc 20)],
      .atom "list-app" [(.loc 15), (.loc 1), (.loc 21)],
      .atom "e-mk-apps" [(.loc 22), (.loc 21), (.loc 23)],
      .atom "infer" [(.loc 20), (.loc 24)],
      .atom "check-ty" [(.loc 23), (.loc 24)]],
    concls := [(.app "chk-rr-flds" [(.code 0), (.loc 2), (.loc 0), (.loc 18), (.loc 19), (.loc 15), (.loc 10), (.loc 4), (.loc 7), (.loc 8), (.loc 11), (.loc 13), (.loc 22), (.loc 20), (.loc 24)])] }

def dStepRec : PaperRule :=
  { kind := .admit, name := "lp/step-ind-rec", localNames := ["$tok", "$next", "$_", "$saf", "$nm", "$lps", "$ty", "$shp", "$rb", "$rs", "$eqs", "$_"],
    prems := [.atom "read" [(.app "cmd-step-ind-rec" [(.loc 0), (.loc 1)])],
      .neq (.loc 0) (.loc 1),
      .atom "ind-lock" [(.app "lock-key" []), (.app "unit" [])],
      .absent (.app "pending-ind" [(.loc 1), (.loc 2)]),
      .atom "take" [(.app "pending-ind" [(.loc 0), (.app "pending-pkg" [(.loc 3), (.app "nil" []), (.app "pair" [(.app "nil" []), (.app "pair" [(.app "cons" [(.app "rec-entry" [(.app "ihdr" [(.loc 4), (.loc 5), (.loc 6)]), (.loc 7), (.loc 8)]), (.loc 9)]), (.loc 10)])])])])],
      .absent (.app "env-tag" [(.loc 4), (.loc 11)])],
    concls := [(.app "env-tag" [(.loc 4), (.app "tag-rec" [])]), (.app "env-sig" [(.loc 4), (.app "sig" [(.loc 5), (.loc 6), (.loc 3)])]), (.app "env-rec" [(.loc 4), (.app "rec-entry" [(.app "ihdr" [(.loc 4), (.loc 5), (.loc 6)]), (.loc 7), (.loc 8)])]), (.app "pending-ind" [(.loc 1), (.app "pending-pkg" [(.loc 3), (.app "nil" []), (.app "pair" [(.app "nil" []), (.app "pair" [(.loc 9), (.loc 10)])])])])] }

def dStepEq : PaperRule :=
  { kind := .admit, name := "lp/step-ind-eq", localNames := ["$tok", "$next", "$_", "$saf", "$ps", "$l", "$r", "$t", "$eqs"],
    prems := [.atom "read" [(.app "cmd-step-ind-eq" [(.loc 0), (.loc 1)])],
      .neq (.loc 0) (.loc 1),
      .atom "ind-lock" [(.app "lock-key" []), (.app "unit" [])],
      .absent (.app "pending-ind" [(.loc 1), (.loc 2)]),
      .atom "take" [(.app "pending-ind" [(.loc 0), (.app "pending-pkg" [(.loc 3), (.app "nil" []), (.app "pair" [(.app "nil" []), (.app "pair" [(.app "nil" []), (.app "cons" [(.app "pair" [(.loc 4), (.app "triple" [(.loc 5), (.loc 6), (.loc 7)])]), (.loc 8)])])])])])]],
    concls := [(.app "env-eq" [(.loc 4), (.loc 5), (.loc 6), (.loc 7)]), (.app "pending-ind" [(.loc 1), (.app "pending-pkg" [(.loc 3), (.app "nil" []), (.app "pair" [(.app "nil" []), (.app "pair" [(.app "nil" []), (.loc 8)])])])])] }

def dEndInd : PaperRule :=
  { kind := .admit, name := "lp/end-ind", localNames := ["$tok", "$_"],
    prems := [.atom "read" [(.app "cmd-end-ind" [(.loc 0)])],
      .atom "take" [(.app "ind-lock" [(.app "lock-key" []), (.app "unit" [])])],
      .atom "take" [(.app "pending-ind" [(.loc 0), (.app "pending-pkg" [(.loc 1), (.app "nil" []), (.app "pair" [(.app "nil" []), (.app "pair" [(.app "nil" []), (.app "nil" [])])])])])]],
    concls := [(.app "ind-committed" [(.loc 0), (.app "unit" [])])] }

/-- The rules of the admission change, in the order of the text. -/
def recEqDraftRules : List PaperRule :=
  [dCheckBlock, dChkrGo, dWisCons, dWisNil, dWcsCons, dWcsNil, dWrsCons, dWrsNil, dCrraNil,
    dCrraCons, dReqsNil, dReqsCons, dCrrlCons, dCrrlNil, dCrriNil, dCrriCons, dCrrpS, dCrrpZ,
    dCrrfS, dCrrfZ, dStepRec, dStepEq, dEndInd]

-- Build-time check (evaluation): the kernel's reader decodes the text to `recEqDraftRules`; the
-- text declares ten modes and one store table, a set of 4-tuples.
#guard match readFile recEqDraftText with
  | .ok es =>
      let modes := es.filterMap fun | Entry.form t@(.app "mode" _) => some t | _ => none
      let ssets := es.filterMap fun | Entry.form t@(.app "store-set" _) => some t | _ => none
      match decodeRules (.spine "cons" "nil") es with
      | some rs => rs.length == 23 && ruleListBeq rs recEqDraftRules && modes.length == 10 &&
          ssets.length == 1
      | none => false
  | .error _ => false

/-- The rule `cv/extra`, appended to the extension conversions of §4g (not installed in the kernel
file). -/
def cvExtraText : String :=
";; 4g (extensions, draft). A published equation at universe levels: the store's closed equation
;;     (env-eq ps l r T), with as many levels us as it has universe parameters, instantiates its
;;     three sides.
(infer cv/extra
  (env-eq $ps $l $r $T) (same-len $us $ps tt) (lvls-ok $us)
  (inst-lvls $ps $us $l $l') (inst-lvls $ps $us $r $r') (inst-lvls $ps $us $T $T')
  --- (conv $l' $r' $T'))
"

def cvExtra : PaperRule :=
  { kind := .infer, name := "cv/extra", localNames := ["$ps", "$l", "$r", "$T", "$us", "$l'", "$r'", "$T'"],
    prems := [.atom "env-eq" [(.loc 0), (.loc 1), (.loc 2), (.loc 3)],
      .atom "same-len" [(.loc 4), (.loc 0), (.app "tt" [])],
      .atom "lvls-ok" [(.loc 4)],
      .atom "inst-lvls" [(.loc 0), (.loc 4), (.loc 1), (.loc 5)],
      .atom "inst-lvls" [(.loc 0), (.loc 4), (.loc 2), (.loc 6)],
      .atom "inst-lvls" [(.loc 0), (.loc 4), (.loc 3), (.loc 7)]],
    concls := [(.app "conv" [(.loc 5), (.loc 6), (.loc 7)])] }
-- Build-time check (evaluation): the kernel's reader decodes the text to `cvExtra`.
#guard match readFile cvExtraText with
  | .ok es =>
      match decodeRules (.spine "cons" "nil") es with
      | some rs => rs.length == 1 && ruleListBeq rs [cvExtra]
      | none => false
  | .error _ => false

theorem recEqDraftRules_counts :
    recEqDraftRules.length = 23 ∧
    (recEqDraftRules.filter (·.kind == .infer)).length = 20 ∧
    (recEqDraftRules.filter (·.kind == .admit)).length = 3 := by
  decide

/-! ## 2. Stores with published equations, and the theory with `cv/extra` -/

/-- A published equation `(env-eq ps l r T)`. -/
def IsEqFact (a : TTerm) : Prop := ∃ args, a = .app "env-eq" args

theorem not_isEqFact_of_head {h : String} {args : List TTerm} (hh : h ≠ "env-eq") :
    ¬ IsEqFact (.app h args) := by
  rintro ⟨_, he⟩
  exact hh (Term.app.inj he).1

/-- Every fact of the store is headed by one of the thirteen declared tables or is a published
equation. -/
def StoreHeadsOnlyEq (store : TTerm → Prop) : Prop :=
  ∀ a, store a → ∃ h args, a = .app h args ∧ (h ∈ lpStoreHeads ∨ h = "env-eq")

/-- The store without its published equations. -/
def baseStore (store : TTerm → Prop) : TTerm → Prop := fun a => store a ∧ ¬ IsEqFact a

theorem storeHeadsOnly_base {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store) :
    StoreHeadsOnly (baseStore store) := by
  intro a ha
  obtain ⟨h, args, rfl, hh⟩ := hS a ha.1
  rcases hh with hh | rfl
  · exact ⟨h, args, rfl, hh⟩
  · exact (ha.2 ⟨args, rfl⟩).elim

theorem storeHeadsOnlyEq_of {store : TTerm → Prop} (hS : StoreHeadsOnly store) :
    StoreHeadsOnlyEq store := by
  intro a ha
  obtain ⟨h, args, rfl, hh⟩ := hS a ha
  exact ⟨h, args, rfl, Or.inl hh⟩

theorem storeSim_toBase {store : TTerm → Prop} {E : RawEnv} (h : StoreSim store E) :
    StoreSim (baseStore store) E :=
  ⟨fun hs => h.sig hs.1, fun hs => h.defn hs.1⟩

theorem storeIndSim_toBase {store : TTerm → Prop} {E : RawEnv} (h : StoreIndSim store E) :
    StoreIndSim (baseStore store) E :=
  ⟨fun hs => h.ind hs.1, fun hs => h.ctor hs.1⟩

theorem storeQuotSim_toBase {store : TTerm → Prop} {E : RawEnv} (h : StoreQuotSim store E) :
    StoreQuotSim (baseStore store) E :=
  fun h1 h2 h3 h4 => h h1.1 h2.1 h3.1 h4.1

/-- A published equation is one of `eqs`: its universe parameters, left side, right side and type
translate, the three sides are scoped by those parameters, and they form an equation of `eqs`. -/
def EqSim (eqs : RawDefEq → Prop) (ps l r T : TTerm) : Prop :=
  ∃ (kps : List KName) (L R Ty : RawExpr), toKNameList? ps = some kps ∧
    trTm [] 0 l = some L ∧ trTm [] 0 r = some R ∧ trTm [] 0 T = some Ty ∧
    exprLevelsInScope kps L = true ∧ exprLevelsInScope kps R = true ∧
    exprLevelsInScope kps Ty = true ∧ eqs ⟨kps, L, R, Ty⟩

/-- **The store simulation of the equation table**: every published equation is an equation of
`eqs`. -/
structure StoreEqSim (store : TTerm → Prop) (eqs : RawDefEq → Prop) : Prop where
  eq : ∀ {ps l r T : TTerm}, store (.app "env-eq" [ps, l, r, T]) → EqSim eqs ps l r T

/-- **What universe-polymorphic equations need.** `cv/extra` instantiates an equation with
normalized levels (`inst-lvls`), `TypedDefEq.extra` plainly (`substLevelsRaw`). For an equation
with universe parameters, the level-normalized instance of each side converts with the plain one at
the plain type, and that of the type converts with the plain type at a sort. Equations without
universe parameters need nothing (`PolyInstEq.of_monomorphic`). -/
structure PolyInstEq (pg : ProjGuardPolicy) (E : RawEnv) (eqs : RawDefEq → Prop)
    (kps : List KName) (safety : Safety) : Prop where
  lhs : ∀ {Γ : List RawLocalDecl} {df : RawDefEq} {ls : List KLevel} {L : RawExpr},
    eqs df → df.lparams ≠ [] → (∀ l ∈ ls, Level.paramsInScope kps l = true) →
    ls.length = df.lparams.length → RawAlphaEq L (substLevelsRaw df.lparams ls df.lhs) →
    exprLevelsInScope kps L = true →
    TypedDefEq true pg E eqs kps safety Γ (substLevelsRaw df.lparams ls df.lhs) L
      (substLevelsRaw df.lparams ls df.type)
  rhs : ∀ {Γ : List RawLocalDecl} {df : RawDefEq} {ls : List KLevel} {R : RawExpr},
    eqs df → df.lparams ≠ [] → (∀ l ∈ ls, Level.paramsInScope kps l = true) →
    ls.length = df.lparams.length → RawAlphaEq R (substLevelsRaw df.lparams ls df.rhs) →
    exprLevelsInScope kps R = true →
    TypedDefEq true pg E eqs kps safety Γ (substLevelsRaw df.lparams ls df.rhs) R
      (substLevelsRaw df.lparams ls df.type)
  type : ∀ {Γ : List RawLocalDecl} {df : RawDefEq} {ls : List KLevel} {T : RawExpr},
    eqs df → df.lparams ≠ [] → (∀ l ∈ ls, Level.paramsInScope kps l = true) →
    ls.length = df.lparams.length → RawAlphaEq T (substLevelsRaw df.lparams ls df.type) →
    exprLevelsInScope kps T = true →
    ∃ u, TypedDefEq true pg E eqs kps safety Γ (substLevelsRaw df.lparams ls df.type) T (.sort u)

/-- Equations without universe parameters have the property vacuously. -/
theorem PolyInstEq.of_monomorphic {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} (hmono : ∀ df, eqs df → df.lparams = []) :
    PolyInstEq pg E eqs kps safety where
  lhs hdf hne := (hne (hmono _ hdf)).elim
  rhs hdf hne := (hne (hmono _ hdf)).elim
  type hdf hne := (hne (hmono _ hdf)).elim

/-- §4g with the extension rules, the projection walk and `cv/extra`. -/
def convExtraAll : List PaperRule := convExtAll ++ [cvExtra]

/-- The kernel's paper theory with §4g, the extension rules, the walk and `cv/extra` installed,
over Lean terms, on a store that may hold published equations. -/
def ConvExtraTheory (maxNat : Nat) (store : TTerm → Prop) : ScopedInst String TTerm → Prop :=
  fun inst => ConvTheory maxNat store convExtraAll inst ∧ LitsOkConv inst.concl

/-! ### Moving derivations off the equation table -/

section Transfer

mutual
/-- A rule instance stays an instance over a smaller store: only `absent` reads the store. -/
theorem premInst_anti {st st' : TTerm → Prop} (hsub : ∀ a, st' a → st a)
    {fh : String → String} {wild : Nat → Bool} :
    ∀ {bound : Nat} {τ : HOSolution} {p : PaperPrem} {ips : List (ScopedPrem String TTerm)},
      PremInst st fh wild bound τ p ips → PremInst st' fh wild bound τ p ips
  | _, _, _, _, .atom => .atom
  | _, _, _, _, .equal h => .equal h
  | _, _, _, _, .neq h => .neq h
  | _, _, _, _, .absent h => .absent (fun a ha => h a (hsub a ha))
  | _, _, _, _, .fresh opened => .fresh (fun k hk => premListInst_anti hsub (opened k hk))
  | _, _, _, _, .each hm he => .each hm (eachPremInst_anti hsub he)
  | _, _, _, _, .withAssump hb => .withAssump (premListInst_anti hsub hb)
  | _, _, _, _, .reset hb => .reset (premListInst_anti hsub hb)
  | _, _, _, _, .empty => .empty

theorem eachPremInst_anti {st st' : TTerm → Prop} (hsub : ∀ a, st' a → st a)
    {fh : String → String} {wild : Nat → Bool} :
    ∀ {bound : Nat} {τ : HOSolution} {e : Nat} {body : PaperPrem} {ms : List TTerm}
      {ips : List (ScopedPrem String TTerm)},
      EachPremInst st fh wild bound τ e body ms ips → EachPremInst st' fh wild bound τ e body ms ips
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hm hms => .cons (premInst_anti hsub hm) (eachPremInst_anti hsub hms)

theorem premListInst_anti {st st' : TTerm → Prop} (hsub : ∀ a, st' a → st a)
    {fh : String → String} {wild : Nat → Bool} :
    ∀ {bound : Nat} {τ : HOSolution} {ps : List PaperPrem} {ips : List (ScopedPrem String TTerm)},
      PremListInst st fh wild bound τ ps ips → PremListInst st' fh wild bound τ ps ips
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hp hps => .cons (premInst_anti hsub hp) (premListInst_anti hsub hps)
end

theorem inferInst_anti {st st' : TTerm → Prop} (hsub : ∀ a, st' a → st a) {fh : String → String}
    {r : PaperRule} {inst : ScopedInst String TTerm} (hi : InferInst st fh r inst) :
    InferInst st' fh r inst := by
  obtain ⟨c, τ, bound, hk, hc, hwf, hpl, hce⟩ := hi
  exact ⟨c, τ, bound, hk, hc, hwf, premListInst_anti hsub hpl, hce⟩

theorem withNat_base_sub {maxNat : Nat} {store : TTerm → Prop} :
    ∀ a, withNatHostRels maxNat (baseStore store) a → withNatHostRels maxNat store a
  | _, .inl h => .inl h.1
  | _, .inr h => .inr h

/-- An instance of `cv/extra` whose equation is read from the store: the premise reading it is
replaced by the store fact `a`. -/
def ExtraResolved (maxNat : Nat) (store : TTerm → Prop) (inst : ScopedInst String TTerm) : Prop :=
  ∃ a, InferInst (withNatHostRels maxNat store) lpFamHead cvExtra
    ⟨.req a :: inst.prems, inst.concl⟩ ∧ store a

/-- **The theory with resolved equations.** The extended theory of `LeanKernelConvExt` over the
store without its equations, and `cv/extra` either with its equation read from the store as a side
condition, or as a plain rule whose equation premise must be derived. -/
def ResolvedTheory (maxNat : Nat) (store : TTerm → Prop) : ScopedInst String TTerm → Prop :=
  fun inst => ConvExtTheory maxNat (baseStore store) inst ∨
    (ExtraResolved maxNat store inst ∧ LitsOkConv inst.concl) ∨
    (InferInst (withNatHostRels maxNat (baseStore store)) lpFamHead cvExtra inst ∧
      LitsOkConv inst.concl)

private theorem lpRules_avoid_eq :
    lpRules.all (fun r => premsHeadsAvoid ["env-eq"] r.prems) = true := by
  simp only [lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem convExtAll_avoid_eq :
    convExtAll.all (fun r => premsHeadsAvoid ["env-eq"] r.prems) = true := by
  decide

private theorem lpRules_no_eq_concl : noInferHeadIn ["env-eq"] lpRules = true :=
  noInferHeadIn_lpRules (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem convExtraAll_no_eq_concl : noInferHeadIn ["env-eq"] convExtraAll = true := by
  decide

private theorem cvExtra_tail_avoid_eq : premsHeadsAvoid ["env-eq"] cvExtra.prems.tail = true := by
  decide

theorem mem_lp_or_ext {r : PaperRule} (h : r ∈ lpRules ++ convExtraAll) :
    r ∈ lpRules ++ convExtAll ∨ r = cvExtra := by
  simp only [convExtraAll, List.mem_append, List.mem_singleton] at h
  rcases h with h | h | h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inl (List.mem_append_right _ h)
  · exact Or.inr h

theorem avoid_eq_of_mem {r : PaperRule} (h : r ∈ lpRules ++ convExtAll) :
    premsHeadsAvoid ["env-eq"] r.prems = true := by
  rcases List.mem_append.mp h with h | h
  · exact List.all_eq_true.mp lpRules_avoid_eq _ h
  · exact List.all_eq_true.mp convExtAll_avoid_eq _ h

/-- A derived published equation in the extended theory is an assumption or a store fact. -/
theorem eqFact_of_derived {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {args : List TTerm}
    (hd : SDerivable (ConvExtraTheory maxNat store) Γ (.app "env-eq" args)) :
    (∃ f, (f, Term.app "env-eq" args) ∈ Γ) ∨ store (.app "env-eq" args) := by
  rcases hd.ends_with with ⟨f, hm⟩ | ⟨inst, ⟨hr, _⟩, hc, _⟩
  · exact Or.inl ⟨f, hm⟩
  · right
    cases hr with
    | storeFact hs =>
        dsimp only at hc; rw [hc] at hs
        rcases hs with h | h
        · exact h
        · exact (not_natHostRel_of_head (by decide) h).elim
    | inferRule hmem hi =>
        exfalso
        rcases List.mem_append.mp hmem with hlp | hx
        · exact inferInst_not_head_of_list lpRules_no_eq_concl hlp hi List.mem_cons_self hc
        · exact inferInst_not_head_of_list convExtraAll_no_eq_concl hx hi List.mem_cons_self hc

/-- **Transfer.** Every judgment other than a published equation that the extended theory
derives, the theory with resolved equations derives. -/
theorem toResolved {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (ConvExtraTheory maxNat store) Γ j) (hj : ¬ IsEqFact j) :
    SDerivable (ResolvedTheory maxNat store) Γ j := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    ¬ IsEqFact j → SDerivable (ResolvedTheory maxNat store) Γ j
  have hM : ∀ Γ j, M Γ j → (∀ h args, j = .app h args → h ∉ ["env-eq"]) →
      SDerivable (ResolvedTheory maxNat store) Γ j := by
    intro Γ j hm ha
    exact hm (fun ⟨args, he⟩ => ha _ _ he (by simp))
  have hall : M Γ j := sderivable_ind_ctx (M := M)
    (fun _ _ _ hm _ => .assumption hm)
    (fun Γ' inst hr hp hhold hconc => by
      obtain ⟨hr, hlit⟩ := hr
      cases hr with
      | storeFact hs =>
          rcases hs with h | h
          · exact .rule (Or.inl ⟨.storeFact (Or.inl ⟨h, hconc⟩), hlit⟩)
              (fun _ hp => (List.not_mem_nil hp).elim)
          · exact .rule (Or.inl ⟨.storeFact (Or.inr h), hlit⟩)
              (fun _ hp => (List.not_mem_nil hp).elim)
      | @inferRule r _ hmem hi =>
          rcases mem_lp_or_ext hmem with hmem' | rfl
          · refine .rule (Or.inl ⟨.inferRule hmem' (inferInst_anti withNat_base_sub hi), hlit⟩)
              fun p hpm => ?_
            obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi
            exact sprem_of_holdsAll (T := ["env-eq"]) hM (hhold p hpm)
              (premListInst_leavesAll hpi (avoid_eq_of_mem hmem') p hpm)
          · obtain ⟨c, τ, bound, hk, hcs, hwf, hpi, hce⟩ := hi
            have hpi' := hpi
            obtain ⟨ps', hps', hrest⟩ := inv_prem_atom (by exact hpi')
            have hrestAll : ∀ p ∈ ps', SPremDerivable (ResolvedTheory maxNat store) Γ' p :=
              fun p hpm => sprem_of_holdsAll (T := ["env-eq"]) hM
                (hhold p (hps' ▸ List.mem_cons_of_mem _ hpm))
                (premListInst_leavesAll hrest cvExtra_tail_avoid_eq p hpm)
            have heqd := hp _ (hps' ▸ List.mem_cons_self)
            cases heqd with
            | req hd' =>
                rcases eqFact_of_derived hd' with ⟨f, hm⟩ | hs
                · refine .rule (Or.inr (Or.inr ⟨⟨c, τ, bound, hk, hcs, hwf,
                    premListInst_anti withNat_base_sub hpi, hce⟩, hlit⟩)) fun p hpm => ?_
                  rw [hps'] at hpm
                  rcases List.mem_cons.mp hpm with rfl | hpm
                  · exact .req (.assumption hm)
                  · exact hrestAll p hpm
                · have hi' : InferInst (withNatHostRels maxNat store) lpFamHead cvExtra
                      ⟨.req _ :: ps', inst.concl⟩ := ⟨c, τ, bound, hk, hcs, hwf, hps' ▸ hpi, hce⟩
                  exact .rule (r := ⟨ps', inst.concl⟩) (Or.inr (Or.inl ⟨⟨_, hi', hs⟩, hlit⟩))
                    hrestAll)
    hd
  exact hall hj

private theorem lpRules_avoid_extHeads :
    lpRules.all (fun r => premsHeadsAvoid convExtHeads r.prems) = true := by
  simp only [lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

theorem cvExtra_concl_head {st : TTerm → Prop} {inst : ScopedInst String TTerm}
    (hi : InferInst st lpFamHead cvExtra inst) {h : String} {args : List TTerm}
    (hc : inst.concl = .app h args) : h = "conv" :=
  inst_head_of_concl hi rfl (by decide) hc

/-- **The theory with resolved equations derives every judgment outside `convExtHeads` as the
kernel does** over the store without its equations. -/
theorem resolved_helpersAsKernel {maxNat : Nat} {store : TTerm → Prop} :
    HelpersAsKernel maxNat (baseStore store) (ResolvedTheory maxNat store) := by
  intro Γ j hj hd
  let M : TCtx → TTerm → Prop := fun Γ j =>
    (∀ h args, j = .app h args → h ∉ convExtHeads) →
      SDerivable (LeanTheory maxNat (baseStore store)) Γ j
  have hall : M Γ j := sderivable_ind_ctx (M := M)
    (fun _ _ _ hm _ => .assumption hm)
    (fun Γ' inst hr _ hhold hconc => by
      rcases hr with ⟨hr, _⟩ | ⟨⟨a, hi, _⟩, _⟩ | ⟨hi, _⟩
      · cases hr with
        | storeFact hs => exact .rule (.storeFact hs) (fun _ hp => (List.not_mem_nil hp).elim)
        | @inferRule r _ hmem hi =>
            rcases List.mem_append.mp hmem with hlp | hext
            · refine .rule (.inferRule hlp hi) fun p hp => ?_
              obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi
              have hav : premsHeadsAvoid convExtHeads r.prems = true :=
                List.all_eq_true.mp lpRules_avoid_extHeads _ hlp
              exact sprem_of_holdsAll (M := M) (fun _ _ hm ha => hm ha) (hhold p hp)
                (premListInst_leavesAll hpi hav p hp)
            · exfalso
              obtain ⟨h, args, hcs, hin⟩ := convExtAll_concludes _ hext
              have hne : h ≠ "@apply" := by
                intro he; subst he; simp [convExtHeads] at hin
              obtain ⟨c, τ, _, _, hcs', _, _, hce⟩ := hi
              rw [hcs] at hcs'; cases hcs'
              rw [hoSW_app_of_ne hne] at hce
              exact hconc h _ hce hin
      · exfalso
        obtain ⟨c, τ, _, _, hcs, _, _, hce⟩ := hi
        cases hcs
        simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hce
        exact hconc "conv" _ hce (by decide)
      · exfalso
        obtain ⟨c, τ, _, _, hcs, _, _, hce⟩ := hi
        cases hcs
        simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hce
        exact hconc "conv" _ hce (by decide))
    hd
  exact hall hj

end Transfer

/-! ## 3. Soundness of `cv/extra` -/

section ExtraCase

variable {maxNat : Nat} {store : TTerm → Prop} {R : ScopedInst String TTerm → Prop}
  {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}

/-- **`cv/extra` is `TypedDefEq.extra`**, for an instance whose equation `a` is a store fact, given
the simulation of the equation table and, for a universe-polymorphic equation, `PolyInstEq`. -/
theorem cvExtra_sound (hR : HelpersAsKernel maxNat (baseStore store) R)
    (hS : StoreHeadsOnlyEq store) (heq : StoreEqSim store eqs)
    (hpeq : PolyInstEq pg E eqs kps safety) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {a : TTerm}
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvExtra
      ⟨.req a :: inst.prems, inst.concl⟩)
    (ha : store a) (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A := by
  have hS' := storeHeadsOnly_base hS
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs
  dsimp only at hce
  rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hp5⟩ := inv_prem_atom hp4
  obtain ⟨ps6, hps6, hnil⟩ := inv_prem_atom hp5
  rw [inv_prem_nil hnil] at hps6
  simp only [List.cons.injEq, ScopedPrem.req.injEq] at hps1
  obtain ⟨rfl, hps1⟩ := hps1
  rw [hps6] at hps5; rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  rw [hps1] at hp
  have m1 : ∀ {α} {a : α} {l : List α}, a ∈ a :: l := List.mem_cons_self
  have mS : ∀ {α} {a b : α} {l : List α}, a ∈ l → a ∈ b :: l := List.mem_cons_of_mem _
  have h2 := hR.prem (by decide) (hp _ m1)
  have h3 := hR.prem (by decide) (hp _ (mS m1))
  have h4 := hR.prem (by decide) (hp _ (mS (mS m1)))
  have h5 := hR.prem (by decide) (hp _ (mS (mS (mS m1))))
  have h6 := hR.prem (by decide) (hp _ (mS (mS (mS (mS m1)))))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce h2 h3 h4 h5 h6 ha
  obtain ⟨rfl, rfl, rfl⟩ := hce
  obtain ⟨kps', L, Rr, Ty, hps, hL, hRr, hTy, hLs, hRs, hTys, hdf⟩ := heq.eq ha
  obtain ⟨kus, hkus, hsus⟩ := lvls_ok_sound hS' hΓ.fam hΓ.lparams h3
  have hlen := len_of_same_len hS' hΓ.fam hkus hps h2
  intro ns Δ _
  have hext : TypedDefEq true pg E eqs kps safety Δ (substLevelsRaw kps' kus L)
      (substLevelsRaw kps' kus Rr) (substLevelsRaw kps' kus Ty) :=
    TypedDefEq.extra (df := ⟨kps', L, Rr, Ty⟩) hdf hLs hRs hTys hsus hlen
  have hLns := trTm_nil_any (ns := ns) 0 _ _ hL
  have hRns := trTm_nil_any (ns := ns) 0 _ _ hRr
  have hTns := trTm_nil_any (ns := ns) 0 _ _ hTy
  by_cases hmono : kps' = []
  · subst hmono
    have hnil := toKNameList?_eq_nil hps
    rw [hnil] at h4 h5 h6
    rw [inst_lvls_nil hS' hΓ.fam h4, inst_lvls_nil hS' hΓ.fam h5, inst_lvls_nil hS' hΓ.fam h6]
    have hk0 : kus = [] := List.eq_nil_of_length_eq_zero hlen
    subst hk0
    rw [substLevelsRaw_nil, substLevelsRaw_nil, substLevelsRaw_nil] at hext
    exact ⟨L, Rr, Ty, hLns, hRns, hTns,
      exprLevelsInScope_mono (fun _ h => (List.not_mem_nil h).elim) hLs,
      exprLevelsInScope_mono (fun _ h => (List.not_mem_nil h).elim) hRs,
      exprLevelsInScope_mono (fun _ h => (List.not_mem_nil h).elim) hTys, hext⟩
  · obtain ⟨L', hL', halL, hsL'⟩ := inst_lvls_tr hS' hΓ.fam hlen hsus hps hkus h4 hLns hLs
    obtain ⟨R', hR', halR, hsR'⟩ := inst_lvls_tr hS' hΓ.fam hlen hsus hps hkus h5 hRns hRs
    obtain ⟨T', hT', halT, hsT'⟩ := inst_lvls_tr hS' hΓ.fam hlen hsus hps hkus h6 hTns hTys
    have e1 := hpeq.lhs (Γ := Δ) (df := ⟨kps', L, Rr, Ty⟩) hdf hmono hsus hlen halL hsL'
    have e2 := hpeq.rhs (Γ := Δ) (df := ⟨kps', L, Rr, Ty⟩) hdf hmono hsus hlen halR hsR'
    obtain ⟨u, e3⟩ := hpeq.type (Γ := Δ) (df := ⟨kps', L, Rr, Ty⟩) hdf hmono hsus hlen halT hsT'
    exact ⟨L', R', T', hL', hR', hT', hsL', hsR', hsT',
      .defeqDF e3 (.trans (.symm e1) (.trans hext e2))⟩

/-- An instance of `cv/extra` concludes a conversion. -/
theorem cvExtra_concl_conv {st : TTerm → Prop} {ps : List (ScopedPrem String TTerm)} {j : TTerm}
    (hi : InferInst st lpFamHead cvExtra ⟨ps, j⟩) : ∃ args, j = .app "conv" args := by
  obtain ⟨c, τ, _, _, hcs, _, _, hce⟩ := hi
  cases hcs
  exact ⟨_, by simpa [hoSW, hoSWAppFrom] using hce⟩

/-- In a conversion context, the equation premise of a plain instance of `cv/extra` has no
derivation: the store without its equations has none, and no rule concludes one. -/
theorem cvExtra_plain_refused (hR : HelpersAsKernel maxNat (baseStore store) R) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat (baseStore store)) lpFamHead cvExtra inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p) : False := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, _⟩ := hi
  obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
  have h1 := hR.prem (by decide) (hp _ (hps1 ▸ List.mem_cons_self))
  have hs := store_head_sound hΓ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  exact hs.2 ⟨_, rfl⟩

end ExtraCase

theorem walkMotive_conv {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {Γ : TCtx} {args : List TTerm} :
    WalkMotive pg E eqs kps safety Γ (.app "conv" args) :=
  fun _ => by simp

/-! ## 4. Soundness of §4g with `cv/extra` -/

/-- **The induction** over the theory with resolved equations: conversions mean `ConvMeaning`,
walks their meaning. -/
theorem resolved_sound_motive {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hst : StoreSim (baseStore store) E) (hind : StoreIndSim (baseStore store) E)
    (hquot : StoreQuotSim (baseStore store) E) (heq : StoreEqSim store eqs)
    (hpoly : PolyInstConv true .semEqZero E eqs kps safety)
    (htele : PolyInstTele .semEqZero E eqs kps safety)
    (hpeq : PolyInstEq .semEqZero E eqs kps safety) {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (ResolvedTheory maxNat store) Γ j) :
    ConvExtMotive .semEqZero E eqs kps safety Γ j := by
  have hS' := storeHeadsOnly_base hS
  have hR : HelpersAsKernel maxNat (baseStore store) (ResolvedTheory maxNat store) :=
    resolved_helpersAsKernel
  have hJ := ConvLaws.ofTypedDefEq hpoly
  have hcc := convRules_concludeConv
  refine sderivable_ind_ctx (M := ConvExtMotive .semEqZero E eqs kps safety) ?_ ?_ hd
  · intro Γ' f j hm
    refine And.intro (fun hΓ' => ?_) (fun hΓ' => ?_)
    · cases j with
      | app h args =>
          by_cases hh : h = "conv"
          · subst hh; exact (not_mem_ctx_of_head hΓ'.fam (by decide) hm).elim
          · simp [hh]
      | _ => trivial
    · cases j with
      | app h args =>
          by_cases hh1 : h = "cvp-params"
          · subst hh1; exact (not_mem_ctx_of_head hΓ'.fam (by decide) hm).elim
          · by_cases hh2 : h = "cvp-walk"
            · subst hh2; exact (not_mem_ctx_of_head hΓ'.fam (by decide) hm).elim
            · simp [hh1, hh2]
      | _ => trivial
  · intro Γ' inst hr hp hhold
    have hhold' : ∀ p ∈ inst.prems,
        PremHoldsCtx (ConvMotive true E kps safety (TypedDefEq true .semEqZero E eqs kps safety))
          Γ' p :=
      fun p hp1 => premHoldsCtx_mono (fun _ _ h => h.1) p (hhold p hp1)
    rcases hr with ⟨hr, hok⟩ | ⟨⟨a, hi, ha⟩, _⟩ | ⟨hi, _⟩
    · refine And.intro (fun hΓ' => ?_) (fun hΓ' => ?_)
      · cases hcj : inst.concl with
        | app h args =>
            by_cases hh : h = "conv"
            · subst hh
              match args with
              | [t, s, A] =>
                  show ConvMeaning true kps _ Γ' t s A
                  obtain ⟨r, hrmem, hi⟩ := conv_rule_of_concl hS' hr hcj
                  rcases List.mem_append.mp hrmem with hcx | hw
                  · rcases List.mem_append.mp hcx with hr15 | hr6
                    · simp only [convRules, List.mem_cons, List.not_mem_nil, or_false] at hr15
                      rcases hr15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl | rfl | rfl
                      · exact cvVar_sound hJ hcc hS' hΓ' hi (prems_to_conv hR (by decide) hi hp) hcj
                      · exact cvSymm_sound hJ hΓ' hi hhold' hcj
                      · exact cvTrans_sound hJ hΓ' hi hhold' hcj
                      · exact cvSort_sound hJ hcc hS' hΓ' hi (prems_to_conv hR (by decide) hi hp)
                          hcj
                      · exact cvConst_sound hJ hcc hS' hst hΓ' hi
                          (prems_to_conv hR (by decide) hi hp) hcj
                      · exact cvApp_sound hJ hΓ' hi hhold' hcj
                      · exact cvLam_sound hJ hΓ' hi hhold' hcj
                      · exact cvPi_sound_ext hJ hR hS' hΓ' hi hp hhold' hcj
                      · exact cvRetype_sound hJ hΓ' hi hhold' hcj
                      · exact cvBeta_sound hJ hΓ' hi hhold' hcj
                      · exact cvEta_sound hJ hΓ' hi hhold' hcj
                      · exact cvIrrel_sound hJ hΓ' hi hhold' hcj
                      · exact cvDelta_sound hJ hcc hS' hst hΓ' hi
                          (prems_to_conv hR (by decide) hi hp) hcj
                      · exact cvZeta_sound hJ rfl hΓ' hi hhold' hcj
                      · exact cvZvar_sound hJ hcc hS' hi (prems_to_conv hR (by decide) hi hp) hcj
                    · simp only [convExtRules, List.mem_cons, List.not_mem_nil, or_false] at hr6
                      rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact cvNatZero_sound hR hind hΓ' hi hp hhold' hcj
                      · exact cvNatSucc_sound hR hS' hind hΓ' hi hp hhold' hcj
                      · exact cvStrLit_sound hR hS' hst hΓ' hi hp hhold' hcj (hok _ _ _ hcj).1
                      · exact cvQuot_sound hR hS' hquot hΓ' hi hp hhold' hcj
                      · exact cvProjBeta_sound hR hS' hind hΓ' hi hp hhold' hcj
                      · exact cvStructEta_sound hR hS' hind hΓ' hi hp hhold' hcj
                      · exact cvProj_sound hR hS' hind htele hΓ' hi hp hhold hcj
                  · exfalso
                    simp only [projWalkRules, List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      exact absurd (inst_head_of_concl hi rfl (by decide) hcj) (by decide)
              | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => trivial
            · simp [hh]
        | _ => trivial
      · cases hcj : inst.concl with
        | app h args =>
            by_cases hh1 : h = "cvp-params"
            · subst hh1
              match args with
              | [ty, ps, r] =>
                  show ParamsMeaning .semEqZero E eqs kps safety Γ' ty ps r
                  obtain ⟨r, hrmem, hi⟩ := walk_rule_of_concl hS' hr (by decide) hcj
                  simp only [projWalkRules, List.mem_cons, List.not_mem_nil, or_false] at hrmem
                  rcases hrmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact cvpNil_sound hi hcj
                  · exact cvpCons_sound hΓ' hi hhold hcj
                  all_goals exact absurd (inst_head_of_concl hi rfl (by decide) hcj) (by decide)
              | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => trivial
            · by_cases hh2 : h = "cvp-walk"
              · subst hh2
                match args with
                | [I, sb, mp, cur, tgt, ty, out] =>
                    show WalkMeaning .semEqZero E eqs kps safety Γ' I sb mp cur tgt ty out
                    obtain ⟨r, hrmem, hi⟩ := walk_rule_of_concl hS' hr (by decide) hcj
                    simp only [projWalkRules, List.mem_cons, List.not_mem_nil, or_false] at hrmem
                    rcases hrmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd (inst_head_of_concl hi rfl (by decide) hcj) (by decide)
                    · exact absurd (inst_head_of_concl hi rfl (by decide) hcj) (by decide)
                    · exact cvwHitFF_sound hΓ' hi hhold hcj
                    · exact cvwHitTT_sound hΓ' hi hhold hcj
                    · exact cvwStepFF_sound hR hS' hΓ' hi hp hhold hcj
                    · exact cvwStepNdep_sound hR hS' hΓ' hi hp hhold hcj
                    · exact cvwStepDep_sound hR hS' hΓ' hi hp hhold hcj
                | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
                | [_, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => trivial
              · simp [hh1, hh2]
        | _ => trivial
    · obtain ⟨args, hcj⟩ := cvExtra_concl_conv hi
      rw [hcj]
      refine And.intro (fun hΓ' => ?_) walkMotive_conv
      match args, hcj with
      | [t, s, A], hcj => exact cvExtra_sound hR hS heq hpeq hΓ' hi ha hp hcj
      | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => trivial
    · refine And.intro (fun hΓ' => ?_) (fun hΓ' => ?_) <;>
        exact (cvExtra_plain_refused hR hΓ'.fam hi hp).elim

/-- **Soundness of §4g with Lean's extension conversions and `cv/extra`.** In the kernel with §4g,
the extension rules, the projection walk and `cv/extra` installed, on a store that holds published
equations besides the thirteen tables, every conversion derived over Lean terms in a conversion
context means the extended typed judgment `TypedDefEq true` under the policy of Lean's kernel. The
hypotheses are those of `convExt_sound`, with the published equations simulated (`StoreEqSim`)
and, for universe-polymorphic equations, `PolyInstEq`. -/
theorem convExtra_sound {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hst : StoreSim store E) (hind : StoreIndSim store E) (hquot : StoreQuotSim store E)
    (heq : StoreEqSim store eqs)
    (hpoly : PolyInstConv true .semEqZero E eqs kps safety)
    (htele : PolyInstTele .semEqZero E eqs kps safety)
    (hpeq : PolyInstEq .semEqZero E eqs kps safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvExtraTheory maxNat store) Γ (.app "conv" [t, s, A])) :
    ConvMeaning true kps (TypedDefEq true .semEqZero E eqs kps safety) Γ t s A :=
  (resolved_sound_motive hS (storeSim_toBase hst) (storeIndSim_toBase hind)
    (storeQuotSim_toBase hquot) heq hpoly htele hpeq
    (toResolved hd (not_isEqFact_of_head (by decide)))).1 hΓ

/-- In an environment whose constants and equations are universe-monomorphic, the extended
conversion with `cv/extra` is sound with no assumption on instantiation. -/
theorem convExtra_sound_monomorphic {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnlyEq store) {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} (hst : StoreSim store E) (hind : StoreIndSim store E)
    (hquot : StoreQuotSim store E) (heq : StoreEqSim store eqs)
    (hmono : ∀ c ci, E.lookup c = some ci → ci.levelParams = [])
    (heqmono : ∀ df, eqs df → df.lparams = [])
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvExtraTheory maxNat store) Γ (.app "conv" [t, s, A])) :
    ConvMeaning true kps (TypedDefEq true .semEqZero E eqs kps safety) Γ t s A :=
  convExtra_sound hS hst hind hquot heq (PolyInstConv.of_monomorphic hmono)
    (PolyInstTele.of_monomorphic hmono) (PolyInstEq.of_monomorphic heqmono) hΓ hd

/-- **Conservativity.** A judgment outside `convExtHeads` other than a published equation has the
same derivations in the theory with `cv/extra` as in the kernel's own theory over the store without
its equations. -/
theorem convExtra_conservative {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (ConvExtraTheory maxNat store) Γ j)
    (hj : ∀ h args, j = .app h args → h ∉ convExtHeads ∧ h ≠ "env-eq") :
    SDerivable (LeanTheory maxNat (baseStore store)) Γ j :=
  resolved_helpersAsKernel (fun h args he => (hj h args he).1)
    (toResolved hd (fun ⟨_, he⟩ => (hj _ _ he).2 rfl))

/-- The extension is monotone: every derivation of `LeanKernelConvExt`'s theory is one of the
theory with `cv/extra`. -/
theorem convExt_to_extra {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (ConvExtTheory maxNat store) Γ j) :
    SDerivable (ConvExtraTheory maxNat store) Γ j :=
  hd.mono fun inst hr => by
    obtain ⟨hr, hok⟩ := hr
    refine ⟨?_, hok⟩
    cases hr with
    | storeFact hs => exact .storeFact hs
    | inferRule hmem hi =>
        refine .inferRule ?_ hi
        rcases List.mem_append.mp hmem with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ h)

/-! ### `PolyInstEq` in well-formed environments

In an environment whose allowed part, unfoldings and equations erase to exactly an `Ordered`
lean4lean environment (`EnvSim`, `EnvReadBack`), lean4lean types both sides of every equation at
its type (`Ordered.defEqWF`) and the type at a sort (`IsDefEq.isType`); it instantiates them
(`IsDefEq.instL`), passes to the level-equivalent instance (`IsDefEq.eqUpToLevels`), and the
converse erasure reads the result back. -/

section WellFormed

open Lean4Lean
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPolyInst (dedupNames mem_dedupNames
  nodup_dedupNames vLevelToK kLevelToVLevel_vLevelToK scope_of_rawToVExpr wf_of_mem_map_scope
  readBack_closed EnvReadBack)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
  {kps : List KName} {safety : Safety} {venv : VEnv}

private theorem scope_dedup {ls : List KLevel} (hls : ∀ l ∈ ls, Level.paramsInScope kps l = true) :
    ∀ l ∈ ls, Level.paramsInScope (dedupNames kps) l = true :=
  fun l hl => LeanKernelPolyInst.paramsInScope_mono (fun _ h => mem_dedupNames.mpr h) (hls l hl)

/-- A side of an equation, instantiated plainly and up to level equivalence, converts at the
plainly instantiated type. `side` selects the left (`true`) or the right (`false`) side. -/
theorem instEqSide_conv (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) (side : Bool) {Γ : List RawLocalDecl}
    {df : RawDefEq} {ls : List KLevel} {X : RawExpr} (hdf : eqs df)
    (hls : ∀ l ∈ ls, Level.paramsInScope kps l = true) (hlen : ls.length = df.lparams.length)
    (hal : RawAlphaEq X (substLevelsRaw df.lparams ls (if side then df.lhs else df.rhs)))
    (hX : exprLevelsInScope kps X = true) :
    TypedDefEq ext pg E eqs kps safety Γ
      (substLevelsRaw df.lparams ls (if side then df.lhs else df.rhs)) X
      (substLevelsRaw df.lparams ls df.type) := by
  have hkps : ∀ n, n ∈ kps → n ∈ dedupNames kps := fun _ h => mem_dedupNames.mpr h
  have hlsd := scope_dedup hls
  have hvls := wf_of_mem_map_scope hlsd
  obtain ⟨vl, vr, vt, hvl, hvr, hvt, hvdf⟩ := hsim.extra_sim hdf
  obtain ⟨hl, hr⟩ := henv.defEqWF hvdf
  have hside : ∃ vs, rawToVExpr df.lparams (if side then df.lhs else df.rhs) = some vs ∧
      venv.HasType df.lparams.length [] vs vt := by
    cases side
    · exact ⟨vr, hvr, hr⟩
    · exact ⟨vl, hvl, hl⟩
  obtain ⟨vs, hvs, hs⟩ := hside
  have hw := hs.levelWF trivial
  have hscS : exprLevelsInScope df.lparams (if side then df.lhs else df.rhs) = true :=
    scope_of_rawToVExpr hvs hw.1
  have hscT : exprLevelsInScope df.lparams df.type = true := scope_of_rawToVExpr hvt hw.2.2
  have hSS := rawToVExpr_substLevelsRaw (qps := dedupNames kps) hlen hscS hvs
  have hST := rawToVExpr_substLevelsRaw (qps := dedupNames kps) hlen hscT hvt
  obtain ⟨vX, hvX, hEq⟩ := eqUpToLevels_of_rawAlphaEq hal.symm
    (substLevelsRaw_scope hlen hlsd hscS) (exprLevelsInScope_mono hkps hX) hSS
  exact readBack_closed henv hback
    (VEnv.IsDefEq.eqUpToLevels (Γ := []) henv trivial (hs.instL hvls) hEq) hSS hvX hST Γ

/-- The type of an equation, instantiated plainly and up to level equivalence, converts at a
sort. -/
theorem instEqType_conv (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) {Γ : List RawLocalDecl} {df : RawDefEq}
    {ls : List KLevel} {T : RawExpr} (hdf : eqs df)
    (hls : ∀ l ∈ ls, Level.paramsInScope kps l = true) (hlen : ls.length = df.lparams.length)
    (hal : RawAlphaEq T (substLevelsRaw df.lparams ls df.type))
    (hT : exprLevelsInScope kps T = true) :
    ∃ u, TypedDefEq ext pg E eqs kps safety Γ (substLevelsRaw df.lparams ls df.type) T
      (.sort u) := by
  have hkps : ∀ n, n ∈ kps → n ∈ dedupNames kps := fun _ h => mem_dedupNames.mpr h
  have hlsd := scope_dedup hls
  have hvls := wf_of_mem_map_scope hlsd
  obtain ⟨vl, vr, vt, hvl, _, hvt, hvdf⟩ := hsim.extra_sim hdf
  obtain ⟨hl, _⟩ := henv.defEqWF hvdf
  obtain ⟨v, hv⟩ := VEnv.IsDefEq.isType (Γ := []) henv trivial hl
  have hscT : exprLevelsInScope df.lparams df.type = true :=
    scope_of_rawToVExpr hvt (hv.levelWF trivial).1
  have hS := rawToVExpr_substLevelsRaw (qps := dedupNames kps) hlen hscT hvt
  obtain ⟨vT, hvT, hEq⟩ := eqUpToLevels_of_rawAlphaEq hal.symm
    (substLevelsRaw_scope hlen hlsd hscT) (exprLevelsInScope_mono hkps hT) hS
  have hd := VEnv.IsDefEq.eqUpToLevels (Γ := []) henv trivial (hv.instL hvls) hEq
  have hu := VLevel.WF.inst (l := v) hvls
  refine ⟨vLevelToK (dedupNames kps) (v.inst (ls.map (kLevelToVLevel (dedupNames kps)))),
    readBack_closed henv hback hd hS hvT ?_ Γ⟩
  simp [rawToVExpr, kLevelToVLevel_vLevelToK (nodup_dedupNames kps) hu, VExpr.instL]

/-- **`PolyInstEq` holds in every well-formed environment**: one whose allowed part, unfoldings and
equations erase to exactly an `Ordered` lean4lean environment. -/
theorem polyInstEq_of_wellFormed (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv) : PolyInstEq pg E eqs kps safety where
  lhs hdf _ hls hlen hal hL := instEqSide_conv henv hsim hback true hdf hls hlen hal hL
  rhs hdf _ hls hlen hal hR := instEqSide_conv henv hsim hback false hdf hls hlen hal hR
  type hdf _ hls hlen hal hT := instEqType_conv henv hsim hback hdf hls hlen hal hT

/-- **Soundness of §4g with `cv/extra` in well-formed environments**: `convExtra_sound` with the
level conditions on constants (`PolyInstConv`) and on equations (`PolyInstEq`) discharged. The
condition on constructor telescopes (`PolyInstTele`) remains, as for `convExt_sound`. -/
theorem convExtra_sound_wf {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    (hst : StoreSim store E) (hind : StoreIndSim store E) (hquot : StoreQuotSim store E)
    (heq : StoreEqSim store eqs) (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : EnvReadBack E eqs safety venv)
    (htele : PolyInstTele .semEqZero E eqs kps safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvExtraTheory maxNat store) Γ (.app "conv" [t, s, A])) :
    ConvMeaning true kps (TypedDefEq true .semEqZero E eqs kps safety) Γ t s A :=
  convExtra_sound hS hst hind hquot heq
    (LeanKernelPolyInst.polyInstConv_of_wellFormed henv hsim hback) htele
    (polyInstEq_of_wellFormed henv hsim hback) hΓ hd

end WellFormed

/-! ## 5. Published = checked -/

/-- The paper theory of the kernel with the admission change installed: its `infer` rules added to
the kernel's (the rules it replaces conclude their judgments at the old arities). -/
abbrev DraftTheory (maxNat : Nat) (store : TTerm → Prop) :=
  PaperTheory (withNatHostRels maxNat store) lpFamHead (lpRules ++ recEqDraftRules)

/-- Decidable check: no `infer` rule of `rs` concludes a judgment headed `h` with `n` arguments. -/
def noConclArity (h : String) (n : Nat) (rs : List PaperRule) : Bool :=
  rs.all fun r => r.kind != .infer ||
    match r.concls with
    | [.app h' args] => h' != "@apply" && (h' != h || args.length != n)
    | _ => false

theorem inferInst_not_arity {st : TTerm → Prop} {fh : String → String} {h : String} {n : Nat}
    {rs : List PaperRule} (hall : noConclArity h n rs = true) {r : PaperRule} (hr : r ∈ rs)
    {inst : ScopedInst String TTerm} (hi : InferInst st fh r inst) {args : List TTerm}
    (hc : inst.concl = .app h args) (hlen : args.length = n) : False := by
  have h1 := List.all_eq_true.mp hall r hr
  obtain ⟨c, τ, bound, hk, hcs, _, _, hceq⟩ := hi
  rw [hk] at h1
  simp only [bne_self_eq_false, Bool.false_or] at h1
  rw [hcs] at h1
  cases c with
  | app ch cargs =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
      rw [hc, hoSW_app_of_ne h1.1] at hceq
      obtain ⟨rfl, rfl⟩ := Term.app.inj hceq
      rcases h1.2 with h2 | h2
      · exact h2 rfl
      · exact h2 (by simpa using hlen)
  | _ => simp at h1

private theorem lp_noArity_flds : noConclArity "chk-rr-flds" 15 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lp_noArity_pfx : noConclArity "chk-rr-pfx" 13 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lp_noArity_list : noConclArity "chk-rr-list" 9 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

/-- A derived judgment of the draft's check is concluded by a rule of the draft. -/
theorem draft_inst_of_concl {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {inst : ScopedInst String TTerm} (hr : DraftTheory maxNat store inst) {h : String}
    {args : List TTerm} (hc : inst.concl = .app h args) (hns : h ∉ lpStoreHeads)
    (hne : h ≠ "env-eq") (hnn : NatOp.ofName? h = none)
    (hlp : noConclArity h args.length lpRules = true) :
    ∃ r ∈ recEqDraftRules, InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hc; rw [hc] at hs
      rcases hs with hs | hs
      · obtain ⟨h', args', he, hh⟩ := hS _ hs
        obtain ⟨rfl, rfl⟩ := Term.app.inj he
        rcases hh with hh | hh
        · exact (hns hh).elim
        · exact (hne hh).elim
      · exact (not_natHostRel_of_head hnn hs).elim
  | inferRule hmem hi =>
      rcases List.mem_append.mp hmem with hlp' | hd
      · exact (inferInst_not_arity hlp hlp' hi hc rfl).elim
      · exact ⟨_, hd, hi⟩

/-- Which rules of the draft conclude the judgments of its check. -/
theorem draft_rule_cases {st : TTerm → Prop} {r : PaperRule} (hr : r ∈ recEqDraftRules)
    {inst : ScopedInst String TTerm} (hi : InferInst st lpFamHead r inst) {h : String}
    {args : List TTerm} (hc : inst.concl = .app h args) :
    (h = "chk-rr-flds" → r = dCrrfS ∨ r = dCrrfZ) ∧
    (h = "chk-rr-pfx" → r = dCrrpS ∨ r = dCrrpZ) ∧
    (h = "chk-rr-list" → r = dCrriNil ∨ r = dCrriCons) := by
  simp only [recEqDraftRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (obtain ⟨_, _, _, hk, _⟩ := hi; exact absurd hk (by decide))
    | (have he := inst_head_of_concl hi rfl (by decide) hc
       subst he
       refine ⟨?_, ?_, ?_⟩ <;> intro he <;> first | exact absurd he (by decide) | simp)

/-- **What the draft's field check returns.** `L` and `T` close, field by field, the left side and
the type that its base case `crrf/z` inferred: the recursor `rnm` at `rlvls` applied to the prefix
locals `pfxVars`, to the indices and to the constructor `c` at `ol` applied to the parameters `ops`
and the field locals `flds`; the synthesized right side `rhs` applied to the prefix and field locals
is checked at that type. Each binder is the field local the check opened, declared with the domain
it read; the field locals are, in order, the ones accumulated in `acc`. -/
inductive PubFlds (R : ScopedInst String TTerm → Prop) (rnm rlvls pfxVars c ol ops rhs : TTerm) :
    TCtx → TTerm → TTerm → TTerm → Prop where
  | checked {Γ : TCtx} {acc flds cArgs cApp idxs pi lhsArgs lhs rhsArgs rhsApp lhsTy : TTerm} :
      SDerivable R Γ (.app "list-rev" [acc, .app "nil" [], flds]) →
      SDerivable R Γ (.app "list-app" [ops, flds, cArgs]) →
      SDerivable R Γ (.app "e-mk-apps" [.app "Const" [c, ol], cArgs, cApp]) →
      SDerivable R Γ (.app "list-app" [pfxVars, idxs, pi]) →
      SDerivable R Γ (.app "list-app" [pi, .app "cons" [cApp, .app "nil" []], lhsArgs]) →
      SDerivable R Γ (.app "e-mk-apps" [.app "Const" [rnm, rlvls], lhsArgs, lhs]) →
      SDerivable R Γ (.app "list-app" [pfxVars, flds, rhsArgs]) →
      SDerivable R Γ (.app "e-mk-apps" [rhs, rhsArgs, rhsApp]) →
      SDerivable R Γ (.app "infer" [lhs, lhsTy]) →
      SDerivable R Γ (.app "check-ty" [rhsApp, lhsTy]) →
      PubFlds R rnm rlvls pfxVars c ol ops rhs Γ acc lhs lhsTy
  | bind {Γ : TCtx} {acc fd BL BT : TTerm} (avoid : List Nat) :
      (∀ k, k ∉ avoid →
        PubFlds R rnm rlvls pfxVars c ol ops rhs
          (("Local", .app "local-decl" [freshAtom k, .app "cdecl" [fd]]) :: Γ)
          (.app "cons" [freshAtom k, acc]) (openLam BL (freshAtom k)) (openLam BT (freshAtom k))) →
      PubFlds R rnm rlvls pfxVars c ol ops rhs Γ acc (.app "Lam" [fd, .lam BL])
        (.app "Pi" [fd, .lam BT])

/-- **What the draft's prefix check returns**: `L` and `T` close, binder by binder over the
recursor's parameters, motives and minors, the closure that the field check returned; the prefix
locals passed to it are, in order, the ones accumulated in `acc`. -/
inductive PubPfx (R : ScopedInst String TTerm → Prop) (rnm rlvls c rhs : TTerm) :
    TCtx → TTerm → TTerm → TTerm → Prop where
  | flds {Γ : TCtx} {acc pfxVars ol ops L T : TTerm} :
      SDerivable R Γ (.app "list-rev" [acc, .app "nil" [], pfxVars]) →
      PubFlds R rnm rlvls pfxVars c ol ops rhs Γ (.app "nil" []) L T →
      PubPfx R rnm rlvls c rhs Γ acc L T
  | bind {Γ : TCtx} {acc d BL BT : TTerm} (avoid : List Nat) :
      (∀ k, k ∉ avoid →
        PubPfx R rnm rlvls c rhs (("Local", .app "local-decl" [freshAtom k, .app "cdecl" [d]]) :: Γ)
          (.app "cons" [freshAtom k, acc]) (openLam BL (freshAtom k)) (openLam BT (freshAtom k))) →
      PubPfx R rnm rlvls c rhs Γ acc (.app "Lam" [d, .lam BL]) (.app "Pi" [d, .lam BT])

/-- What a derived judgment of the draft's check means. -/
def PubMotive (R : ScopedInst String TTerm → Prop) (Γ : TCtx) (j : TTerm) : Prop :=
  CtxOnlyFamHeads Γ →
  (∀ rem fty acc rnm rlvls pfxVars ni O ol onp ops c rhs L T : TTerm,
    j = .app "chk-rr-flds" [rem, fty, acc, rnm, rlvls, pfxVars, ni, O, ol, onp, ops, c, rhs, L, T] →
    PubFlds R rnm rlvls pfxVars c ol ops rhs Γ acc L T) ∧
  (∀ rem ty acc rnm rlvls ni c nf rhs allNms np L T : TTerm,
    j = .app "chk-rr-pfx" [rem, ty, acc, rnm, rlvls, ni, c, nf, rhs, allNms, np, L, T] →
    PubPfx R rnm rlvls c rhs Γ acc L T)

/-- **Published = checked, below a recursor rule.** Every derived field or prefix check of the
draft returns, as `L` and `T`, exactly the closure of the left side and type its `crrf/z` instance
inferred, with the synthesized right side checked at that type (`PubFlds`, `PubPfx`). -/
theorem draft_published {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {Γ : TCtx} {j : TTerm} (hd : SDerivable (DraftTheory maxNat store) Γ j) :
    PubMotive (DraftTheory maxNat store) Γ j := by
  refine sderivable_ind_ctx (M := PubMotive (DraftTheory maxNat store)) ?_ ?_ hd
  · intro Γ' f j hm hΓ'
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hj
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
  · intro Γ' inst hr hp hhold hΓ'
    have m1 : ∀ {α} {a : α} {l : List α}, a ∈ a :: l := List.mem_cons_self
    have mS : ∀ {α} {a b : α} {l : List α}, a ∈ l → a ∈ b :: l := List.mem_cons_of_mem _
    refine ⟨?_, ?_⟩
    · intro rem fty acc rnm rlvls pfxVars ni O ol onp ops c rhs L T hcj
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_flds
      rcases (draft_rule_cases hrm hi hcj).1 rfl with rfl | rfl
      · -- crrf/s: one field binder
        obtain ⟨cc, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨_, q1⟩ := inv_prem_neq hpi
        obtain ⟨ps2, hps2, q2⟩ := inv_prem_atom q1
        obtain ⟨ps3, hps3, q3⟩ := inv_prem_atom q2
        obtain ⟨⟨Lav, hL⟩, _, _, _⟩ := inv_prem_fresh_with q3
          (fun q hq => hhold q (hps2 ▸ mS (hps3 ▸ mS hq)))
        simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        refine PubFlds.bind (Lav ++ List.range bound) fun k hk => ?_
        have hkL : k ∉ Lav := fun h => hk (List.mem_append_left _ h)
        have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt =>
          hk (List.mem_append_right _ (List.mem_range.mpr hlt))
        have hb := hL k hbk hkL
        simp only [PubMotive, lpFamHead_local] at hb
        simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
        rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (3 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (6 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (7 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (8 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (9 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (10 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (11 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (12 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (13 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (14 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (15 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (16 : Nat) ≠ 5),
          ← openLam_hoSW_eta_updLoc τ (by decide : (4 : Nat) ≠ 5),
          ← openLam_hoSW_eta_updLoc τ (by decide : (17 : Nat) ≠ 5),
          ← openLam_hoSW_eta_updLoc τ (by decide : (18 : Nat) ≠ 5)] at hb
        exact (hb (ctxOnlyFamHeads_cons hΓ' (by decide))).1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
      · -- crrf/z: the check itself
        obtain ⟨cc, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, q1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, hps2, q2⟩ := inv_prem_atom q1
        obtain ⟨ps3, hps3, q3⟩ := inv_prem_atom q2
        obtain ⟨ps4, hps4, q4⟩ := inv_prem_atom q3
        obtain ⟨ps5, hps5, q5⟩ := inv_prem_atom q4
        obtain ⟨ps6, hps6, q6⟩ := inv_prem_atom q5
        obtain ⟨ps7, hps7, q7⟩ := inv_prem_atom q6
        obtain ⟨ps8, hps8, q8⟩ := inv_prem_atom q7
        obtain ⟨ps9, hps9, q9⟩ := inv_prem_atom q8
        obtain ⟨ps10, hps10, q10⟩ := inv_prem_atom q9
        obtain ⟨ps11, hps11, q11⟩ := inv_prem_atom q10
        obtain ⟨ps12, hps12, q12⟩ := inv_prem_atom q11
        obtain ⟨ps13, hps13, q13⟩ := inv_prem_atom q12
        obtain ⟨ps14, hps14, q14⟩ := inv_prem_atom q13
        obtain ⟨ps15, hps15, hnil⟩ := inv_prem_atom q14
        rw [inv_prem_nil hnil] at hps15; rw [hps15] at hps14; rw [hps14] at hps13
        rw [hps13] at hps12; rw [hps12] at hps11; rw [hps11] at hps10; rw [hps10] at hps9
        rw [hps9] at hps8; rw [hps8] at hps7; rw [hps7] at hps6; rw [hps6] at hps5
        rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
        rw [hps1] at hp
        have d1 := sprem_req' (hp _ m1)
        have d7 := sprem_req' (hp _ (mS (mS (mS (mS (mS (mS m1)))))))
        have d8 := sprem_req' (hp _ (mS (mS (mS (mS (mS (mS (mS m1))))))))
        have d9 := sprem_req' (hp _ (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))
        have d10 := sprem_req' (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))))
        have d11 := sprem_req' (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))))
        have d12 := sprem_req' (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))))))
        have d13 := sprem_req' (hp _
          (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))))))
        have d14 := sprem_req' (hp _
          (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))))))))
        have d15 := sprem_req' (hp _
          (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))))))))
        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce d1 d7 d8 d9 d10
        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte]
          at d11 d12 d13 d14 d15
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact PubFlds.checked d1 d7 d8 d9 d10 d11 d12 d13 d14 d15
    · intro rem ty acc rnm rlvls ni c nf rhs allNms np L T hcj
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_pfx
      rcases (draft_rule_cases hrm hi hcj).2.1 rfl with rfl | rfl
      · -- crrp/s: one prefix binder
        obtain ⟨cc, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨_, q1⟩ := inv_prem_neq hpi
        obtain ⟨ps2, hps2, q2⟩ := inv_prem_atom q1
        obtain ⟨ps3, hps3, q3⟩ := inv_prem_atom q2
        obtain ⟨⟨Lav, hL⟩, _, _, _⟩ := inv_prem_fresh_with q3
          (fun q hq => hhold q (hps2 ▸ mS (hps3 ▸ mS hq)))
        simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        refine PubPfx.bind (Lav ++ List.range bound) fun k hk => ?_
        have hkL : k ∉ Lav := fun h => hk (List.mem_append_left _ h)
        have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt =>
          hk (List.mem_append_right _ (List.mem_range.mpr hlt))
        have hb := hL k hbk hkL
        simp only [PubMotive, lpFamHead_local] at hb
        simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
        rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (3 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (6 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (7 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (8 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (9 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (10 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (11 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (12 : Nat) ≠ 5),
          hoSW_updLoc_ne (by decide : (13 : Nat) ≠ 5), hoSW_updLoc_ne (by decide : (14 : Nat) ≠ 5),
          ← openLam_hoSW_eta_updLoc τ (by decide : (4 : Nat) ≠ 5),
          ← openLam_hoSW_eta_updLoc τ (by decide : (15 : Nat) ≠ 5),
          ← openLam_hoSW_eta_updLoc τ (by decide : (16 : Nat) ≠ 5)] at hb
        exact (hb (ctxOnlyFamHeads_cons hΓ' (by decide))).2 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
      · -- crrp/z: the prefix is open; the field check follows
        obtain ⟨cc, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, q1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, hps2, q2⟩ := inv_prem_atom q1
        obtain ⟨ps3, hps3, q3⟩ := inv_prem_atom q2
        obtain ⟨ps4, hps4, q4⟩ := inv_prem_atom q3
        obtain ⟨ps5, hps5, q5⟩ := inv_prem_atom q4
        obtain ⟨ps6, hps6, q6⟩ := inv_prem_atom q5
        obtain ⟨ps7, hps7, hnil⟩ := inv_prem_atom q6
        rw [inv_prem_nil hnil] at hps7; rw [hps7] at hps6; rw [hps6] at hps5
        rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
        rw [hps1] at hp hhold
        have d1 := sprem_req' (hp _ m1)
        have ih7 := hhold _ (mS (mS (mS (mS (mS (mS m1))))))
        simp only [PremHoldsCtx, PubMotive] at ih7
        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce d1 ih7
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact PubPfx.flds d1 ((ih7 hΓ').1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- **What the draft's check of a recursor's rules returns**: one equation `(triple L rhs T)` per
rule `(rec-rule c nf rhs)`, in order. Its right side is the rule's own, which is typed; its left
side and type are what the prefix check returned for that rule (`PubPfx`). -/
inductive PubList (R : ScopedInst String TTerm → Prop) (rnm rlvls : TTerm) (Γ : TCtx) :
    TTerm → TTerm → Prop where
  | nil : PubList R rnm rlvls Γ (.app "nil" []) (.app "nil" [])
  | cons {c nf rhs A L T rls es : TTerm} :
      SDerivable R Γ (.app "infer" [rhs, A]) →
      PubPfx R rnm rlvls c rhs Γ (.app "nil" []) L T →
      PubList R rnm rlvls Γ rls es →
      PubList R rnm rlvls Γ (.app "cons" [.app "rec-rule" [c, nf, rhs], rls])
        (.app "cons" [.app "triple" [L, rhs, T], es])

/-- **Published = checked, for a recursor's rules.** Every derived check of a rule list returns
exactly one checked equation per rule (`PubList`): an equation for a constructor comes from that
constructor's rule, and there is none for a constructor without one. -/
theorem chkRrList_published {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {rnm rlvls rty pfx ni rls allNms np es : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ
      (.app "chk-rr-list" [rnm, rlvls, rty, pfx, ni, rls, allNms, np, es])) :
    PubList (DraftTheory maxNat store) rnm rlvls Γ rls es := by
  let M : TCtx → TTerm → Prop := fun Γ j => CtxOnlyFamHeads Γ →
    ∀ rnm rlvls rty pfx ni rls allNms np es : TTerm,
      j = .app "chk-rr-list" [rnm, rlvls, rty, pfx, ni, rls, allNms, np, es] →
      PubList (DraftTheory maxNat store) rnm rlvls Γ rls es
  have hall : M Γ (.app "chk-rr-list" [rnm, rlvls, rty, pfx, ni, rls, allNms, np, es]) :=
    sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ _ _ _ _ _ _ _ _ hj => by
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim)
    (fun Γ' inst hr hp hhold hΓ' rnm rlvls rty pfx ni rls allNms np es hcj => by
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_list
      rcases (draft_rule_cases hrm hi hcj).2.2 rfl with rfl | rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, _, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, -, -, -, -, rfl, -, -, rfl⟩ := hce
        exact .nil
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, q1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, hps2, q2⟩ := inv_prem_atom q1
        obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom q2
        rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
        rw [hps1] at hp hhold
        have d1 := sprem_req' (hp _ List.mem_cons_self)
        have d2 := sprem_req' (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have ih3 := hhold _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [PremHoldsCtx, hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq,
          ↓reduceIte] at ih3 d1 d2
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        have hpfx := ((draft_published hS d2) hΓ').2 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
        exact .cons d1 hpfx (ih3 hΓ' _ _ _ _ _ _ _ _ _ rfl))
    hd
  exact hall hΓ _ _ _ _ _ _ _ _ _ rfl

/-- Decidable check: the only rule of `rs` that can conclude or publish a fact headed `env-eq` is
`lp/step-ind-eq`. -/
def onlyStepEqPublishes (rs : List PaperRule) : Bool :=
  rs.all fun r => r.name == "lp/step-ind-eq" ||
    r.concls.all fun c => match c with
      | .app h _ => h != "env-eq" && h != "@apply"
      | _ => false

theorem onlyStepEqPublishes_kernel :
    onlyStepEqPublishes (lpRules ++ recEqDraftRules) = true := by
  simp only [onlyStepEqPublishes, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

/-- **What `lp/step-ind-eq` publishes.** Under every solution its conclusions are one equation and
the remaining package, and the equation is the head of the equation list of the package it takes.
With the draft installed it is the only rule that publishes an equation
(`onlyStepEqPublishes_kernel`). -/
theorem stepEq_publishes (τ : HOSolution) :
    dStepEq.concls.map (hoSW τ 0) =
      [.app "env-eq" [hoSW τ 0 (.loc 4), hoSW τ 0 (.loc 5), hoSW τ 0 (.loc 6), hoSW τ 0 (.loc 7)],
        .app "pending-ind" [hoSW τ 0 (.loc 1), .app "pending-pkg" [hoSW τ 0 (.loc 3), .app "nil" [],
          .app "pair" [.app "nil" [], .app "pair" [.app "nil" [], hoSW τ 0 (.loc 8)]]]]] ∧
    PaperPrem.atom "take" [.app "pending-ind" [.loc 0, .app "pending-pkg" [.loc 3, .app "nil" [],
      .app "pair" [.app "nil" [], .app "pair" [.app "nil" [], .app "cons" [.app "pair" [.loc 4,
        .app "triple" [.loc 5, .loc 6, .loc 7]], .loc 8]]]]]] ∈ dStepEq.prems := by
  refine ⟨?_, by simp [dStepEq]⟩
  simp (disch := decide) only [dStepEq, List.map_cons, List.map_nil, hoSW_app_of_ne]

/-! ### From the rule check to the pending package -/

/-- The judgments the admission change concludes. -/
def draftHeads : List String :=
  ["check-ind-block", "check-recursors", "with-ind-sigs", "with-ctor-sigs", "with-rec-sigs",
    "chk-rec-rules-all", "rule-eqs", "chk-rr-in-lps", "chk-rr-list", "chk-rr-pfx", "chk-rr-flds"]

private theorem lpRules_closedUnder_draft : lpRules.all (closedUnder draftHeads) = true := by
  simp only [lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

theorem draftRules_concludeDraft : ∀ r ∈ recEqDraftRules, r.kind = .infer →
    ∃ h args, r.concls = [.app h args] ∧ h ∈ draftHeads := by
  intro r hr hk
  simp only [recEqDraftRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd hk (by decide) | exact ⟨_, _, rfl, by decide⟩

/-- **Conservativity of the admission change.** A judgment outside `draftHeads` has the same
derivations with the change installed as in the kernel's own theory. -/
theorem draft_conservative {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ j)
    (hj : ∀ h args, j = .app h args → h ∉ draftHeads) :
    SDerivable (LeanTheory maxNat store) Γ j := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    (∀ h args, j = .app h args → h ∉ draftHeads) → SDerivable (LeanTheory maxNat store) Γ j
  have hall : M Γ j := sderivable_ind_ctx (M := M)
    (fun _ _ _ hm _ => .assumption hm)
    (fun Γ' inst hr _ hhold hconc => by
      cases hr with
      | storeFact hs => exact .rule (.storeFact hs) (fun _ hp => (List.not_mem_nil hp).elim)
      | @inferRule r _ hmem hi =>
          rcases List.mem_append.mp hmem with hlp | hdr
          · have hcl := List.all_eq_true.mp lpRules_closedUnder_draft _ hlp
            have hav : premsHeadsAvoid draftHeads r.prems = true := by
              obtain ⟨c, τ, bound, hk, hcs, _, _, hce⟩ := hi
              unfold closedUnder at hcl
              rw [hk, hcs] at hcl
              cases c with
              | app ch cargs =>
                  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne,
                    ne_eq, Bool.or_eq_true] at hcl
                  obtain ⟨hne, hin | hav⟩ := hcl
                  · rw [hoSW_app_of_ne hne] at hce
                    exact absurd (by simpa using hin) (hconc ch _ hce)
                  · exact hav
              | _ => simp at hcl
            refine .rule (.inferRule hlp hi) fun p hp => ?_
            obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi
            exact sprem_of_holdsAll (M := M) (fun _ _ hm ha => hm ha) (hhold p hp)
              (premListInst_leavesAll hpi hav p hp)
          · exfalso
            obtain ⟨c, τ, _, hk, hcs', _, _, hce⟩ := hi
            obtain ⟨h, args, hcs, hin⟩ := draftRules_concludeDraft _ hdr hk
            have hne : h ≠ "@apply" := by intro he; subst he; simp [draftHeads] at hin
            rw [hcs] at hcs'; cases hcs'
            rw [hoSW_app_of_ne hne] at hce
            exact hconc h _ hce hin)
    hd
  exact hall hj

/-- A derivation of the kernel's own theory of a judgment other than a published equation is one
over the store without its equations. -/
theorem lean_to_base {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ j) (hj : ¬ IsEqFact j) :
    SDerivable (LeanTheory maxNat (baseStore store)) Γ j := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    ¬ IsEqFact j → SDerivable (LeanTheory maxNat (baseStore store)) Γ j
  have hM : ∀ Γ j, M Γ j → (∀ h args, j = .app h args → h ∉ ["env-eq"]) →
      SDerivable (LeanTheory maxNat (baseStore store)) Γ j :=
    fun _ _ hm ha => hm (fun ⟨args, he⟩ => ha _ _ he (by simp))
  have hall : M Γ j := sderivable_ind_ctx (M := M)
    (fun _ _ _ hm _ => .assumption hm)
    (fun Γ' inst hr _ hhold hconc => by
      cases hr with
      | storeFact hs =>
          rcases hs with h | h
          · exact .rule (.storeFact (Or.inl ⟨h, hconc⟩)) (fun _ hp => (List.not_mem_nil hp).elim)
          · exact .rule (.storeFact (Or.inr h)) (fun _ hp => (List.not_mem_nil hp).elim)
      | @inferRule r _ hmem hi =>
          refine .rule (.inferRule hmem (inferInst_anti withNat_base_sub hi)) fun p hp => ?_
          obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi
          exact sprem_of_holdsAll (T := ["env-eq"]) hM (hhold p hp)
            (premListInst_leavesAll hpi (avoid_eq_of_mem (List.mem_append_left _ hmem)) p hp))
    hd
  exact hall hj

/-- A helper premise of the draft's check, read in the kernel over the store without equations. -/
theorem draft_helper {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {h : String}
    {args : List TTerm} (hd : SDerivable (DraftTheory maxNat store) Γ (.app h args))
    (hh : h ∉ draftHeads) (he : h ≠ "env-eq") :
    SDerivable (LeanTheory maxNat (baseStore store)) Γ (.app h args) :=
  lean_to_base (draft_conservative hd (fun _ _ hj => (Term.app.inj hj).1 ▸ hh))
    (not_isEqFact_of_head he)

private theorem lp_noArity_inLps : noConclArity "chk-rr-in-lps" 10 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lp_noArity_ruleEqs : noConclArity "rule-eqs" 3 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lp_noArity_crra : noConclArity "chk-rec-rules-all" 4 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lp_noArity_wrs : noConclArity "with-rec-sigs" 6 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lp_noArity_wcs : noConclArity "with-ctor-sigs" 6 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lp_noArity_wis : noConclArity "with-ind-sigs" 7 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lp_noArity_chkr : noConclArity "check-recursors" 7 lpRules = true := by
  simp only [noConclArity, lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

/-- Which rules of the draft conclude the judgments that carry the equations up. -/
theorem draft_rule_cases2 {st : TTerm → Prop} {r : PaperRule} (hr : r ∈ recEqDraftRules)
    {inst : ScopedInst String TTerm} (hi : InferInst st lpFamHead r inst) {h : String}
    {args : List TTerm} (hc : inst.concl = .app h args) :
    (h = "chk-rr-in-lps" → r = dCrrlCons ∨ r = dCrrlNil) ∧
    (h = "rule-eqs" → r = dReqsNil ∨ r = dReqsCons) ∧
    (h = "chk-rec-rules-all" → r = dCrraNil ∨ r = dCrraCons) ∧
    (h = "with-rec-sigs" → r = dWrsCons ∨ r = dWrsNil) ∧
    (h = "with-ctor-sigs" → r = dWcsCons ∨ r = dWcsNil) ∧
    (h = "with-ind-sigs" → r = dWisCons ∨ r = dWisNil) ∧
    (h = "check-recursors" → r = dChkrGo) := by
  simp only [recEqDraftRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (obtain ⟨_, _, _, hk, _⟩ := hi; exact absurd hk (by decide))
    | (have he := inst_head_of_concl hi rfl (by decide) hc
       subst he
       refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;>
         first | exact absurd he (by decide) | simp)

/-- The equations a derived rule-list check returns, element by element: each is
`(triple L rhs T)` for a rule `(rec-rule c nf rhs)` of the list, with `L` and `T` what the prefix
check returned for it. In particular no equation is returned for a constructor without a rule. -/
theorem PubList.elems {R : ScopedInst String TTerm → Prop} {rnm rlvls : TTerm} {Γ : TCtx}
    {rls es : TTerm} (h : PubList R rnm rlvls Γ rls es) :
    ∃ rlsL xs, toTList? rls = some rlsL ∧ toTList? es = some xs ∧ ∀ e ∈ xs,
      ∃ L rhs T c nf, e = .app "triple" [L, rhs, T] ∧ .app "rec-rule" [c, nf, rhs] ∈ rlsL ∧
        PubPfx R rnm rlvls c rhs Γ (.app "nil" []) L T := by
  induction h with
  | nil => exact ⟨[], [], rfl, rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | @cons c nf rhs _ L T _ _ _ hp _ ih =>
      obtain ⟨rlsL, xs, hrls, hxs, hall⟩ := ih
      refine ⟨.app "rec-rule" [c, nf, rhs] :: rlsL, .app "triple" [L, rhs, T] :: xs,
        by simp [toTList?, hrls], by simp [toTList?, hxs], fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, _, _, _, _, rfl, List.mem_cons_self, hp⟩
      · obtain ⟨L, rhs, T, c, nf, rfl, hm, hp'⟩ := hall e he
        exact ⟨L, rhs, T, c, nf, rfl, List.mem_cons_of_mem _ hm, hp'⟩

/-- The rule-list check under the recursor's universe parameters (`chk-rr-in-lps`) returns what
the rule-list check returns in the extended context. -/
theorem chkRrInLps_published {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {ps rnm rlvls rty pfx ni rls allNms np es : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ
      (.app "chk-rr-in-lps" [ps, rnm, rlvls, rty, pfx, ni, rls, allNms, np, es])) :
    ∃ Γ', CtxOnlyFamHeads Γ' ∧ PubList (DraftTheory maxNat store) rnm rlvls Γ' rls es := by
  let M : TCtx → TTerm → Prop := fun Γ j => CtxOnlyFamHeads Γ →
    ∀ ps rnm rlvls rty pfx ni rls allNms np es : TTerm,
      j = .app "chk-rr-in-lps" [ps, rnm, rlvls, rty, pfx, ni, rls, allNms, np, es] →
      ∃ Γ', CtxOnlyFamHeads Γ' ∧ PubList (DraftTheory maxNat store) rnm rlvls Γ' rls es
  have hall : M Γ (.app "chk-rr-in-lps" [ps, rnm, rlvls, rty, pfx, ni, rls, allNms, np, es]) :=
    sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ _ _ _ _ _ _ _ _ _ hj => by
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim)
    (fun Γ' inst hr hp hhold hΓ' ps rnm rlvls rty pfx ni rls allNms np es hcj => by
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_inLps
      rcases (draft_rule_cases2 hrm hi hcj).1 rfl with rfl | rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ib, ips, hps, hb, hnil⟩ := inv_prem_with hpi
        rw [inv_prem_nil hnil, List.append_nil] at hps
        obtain ⟨ib1, hib1, hbnil⟩ := inv_prem_atom hb
        rw [inv_prem_nil hbnil] at hib1
        rw [hib1] at hps
        rw [hps] at hhold
        have ih := hhold _ List.mem_cons_self
        simp only [PremHoldsCtx, lpFamHead, hoSW, List.map] at ih
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact ih (ctxOnlyFamHeads_cons (fam := "LParam") hΓ' (by decide)) _ _ _ _ _ _ _ _ _ _ rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
        rw [inv_prem_nil hnil] at hps1
        rw [hps1] at hp
        have d1 := sprem_req' (hp _ List.mem_cons_self)
        simp only [hoSW, List.map] at d1
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact ⟨Γ', hΓ', chkRrList_published hS hΓ' d1⟩)
    hd
  exact hall hΓ _ _ _ _ _ _ _ _ _ _ rfl

/-- `rule-eqs` tags each equation with the recursor's universe parameters. -/
theorem ruleEqs_published {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {ps es qs : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ (.app "rule-eqs" [ps, es, qs])) :
    ∃ xs, toTList? es = some xs ∧ toTList? qs = some (xs.map fun e => .app "pair" [ps, e]) := by
  let M : TCtx → TTerm → Prop := fun Γ j => CtxOnlyFamHeads Γ →
    ∀ ps es qs : TTerm, j = .app "rule-eqs" [ps, es, qs] →
      ∃ xs, toTList? es = some xs ∧ toTList? qs = some (xs.map fun e => .app "pair" [ps, e])
  have hall : M Γ (.app "rule-eqs" [ps, es, qs]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ _ _ hj => by
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim)
    (fun Γ' inst hr hp hhold hΓ' ps es qs hcj => by
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_ruleEqs
      rcases (draft_rule_cases2 hrm hi hcj).2.1 rfl with rfl | rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, _, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, rfl, rfl⟩ := hce
        exact ⟨[], rfl, rfl⟩
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
        rw [inv_prem_nil hnil] at hps1
        rw [hps1] at hhold
        have ih := hhold _ List.mem_cons_self
        simp only [PremHoldsCtx, hoSW, List.map] at ih
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨rfl, rfl, rfl⟩ := hce
        obtain ⟨xs, hxs, hqs⟩ := ih hΓ' _ _ _ rfl
        exact ⟨hoSWKey τ 0 (.vLocal 3) :: xs, by simp [toTList?, hxs], by simp [toTList?, hqs]⟩)
    hd
  exact hall hΓ _ _ _ rfl

/-- An equation `(pair ps (triple L rhs T))` of the pending package that the draft's check returned:
`rlvls` are the recursor's universe parameters `ps` as levels, and over a context of family
assumptions `L` and `T` are what the prefix check returned for a rule of the recursor `rnm` with
the right side `rhs` and the constructor `c`. -/
def CheckedEq (R : ScopedInst String TTerm → Prop) (e : TTerm) : Prop :=
  ∃ ps L rhs T, e = .app "pair" [ps, .app "triple" [L, rhs, T]] ∧
    ∃ (Γ₀ Γ : TCtx) (rnm rlvls c : TTerm), SDerivable R Γ₀ (.app "map-lvl-param" [ps, rlvls]) ∧
      CtxOnlyFamHeads Γ ∧ PubPfx R rnm rlvls c rhs Γ (.app "nil" []) L T

/-- Every element of the kernel list `es` is a checked equation. -/
def AllChecked (R : ScopedInst String TTerm → Prop) (es : TTerm) : Prop :=
  ∃ xs, toTList? es = some xs ∧ ∀ e ∈ xs, CheckedEq R e

/-- **The equations of all the recursors** (`chk-rec-rules-all`) are checked equations. -/
theorem chkRecRulesAll_published {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnlyEq store) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {rs allNms np eqs : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ
      (.app "chk-rec-rules-all" [rs, allNms, np, eqs])) :
    AllChecked (DraftTheory maxNat store) eqs := by
  let M : TCtx → TTerm → Prop := fun Γ j => CtxOnlyFamHeads Γ →
    ∀ rs allNms np eqs : TTerm, j = .app "chk-rec-rules-all" [rs, allNms, np, eqs] →
      AllChecked (DraftTheory maxNat store) eqs
  have hall : M Γ (.app "chk-rec-rules-all" [rs, allNms, np, eqs]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ _ _ _ hj => by
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim)
    (fun Γ' inst hr hp hhold hΓ' rs allNms np eqs hcj => by
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_crra
      rcases (draft_rule_cases2 hrm hi hcj).2.2.1 rfl with rfl | rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, _, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, -, -, rfl⟩ := hce
        exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, q1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, hps2, q2⟩ := inv_prem_atom q1
        obtain ⟨ps3, hps3, q3⟩ := inv_prem_atom q2
        obtain ⟨ps4, hps4, q4⟩ := inv_prem_atom q3
        obtain ⟨ps5, hps5, q5⟩ := inv_prem_atom q4
        obtain ⟨ps6, hps6, q6⟩ := inv_prem_atom q5
        obtain ⟨ps7, hps7, hnil⟩ := inv_prem_atom q6
        rw [inv_prem_nil hnil] at hps7; rw [hps7] at hps6; rw [hps6] at hps5
        rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
        rw [hps1] at hp hhold
        have m1 : ∀ {α} {a : α} {l : List α}, a ∈ a :: l := List.mem_cons_self
        have mS : ∀ {α} {a b : α} {l : List α}, a ∈ l → a ∈ b :: l := List.mem_cons_of_mem _
        have d3 := sprem_req' (hp _ (mS (mS m1)))
        have d4 := sprem_req' (hp _ (mS (mS (mS m1))))
        have d5 := sprem_req' (hp _ (mS (mS (mS (mS m1)))))
        have ih6 := hhold _ (mS (mS (mS (mS (mS m1)))))
        have d7 := sprem_req' (hp _ (mS (mS (mS (mS (mS (mS m1)))))))
        simp only [PremHoldsCtx, hoSW, List.map] at d3 d4 d5 ih6 d7
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, rfl, rfl, rfl⟩ := hce
        obtain ⟨Γx, hΓx, hpub⟩ := chkRrInLps_published hS hΓ' d4
        obtain ⟨rlsL, xs, -, hxs, hxall⟩ := hpub.elems
        obtain ⟨xs', hxs', hqs⟩ := ruleEqs_published hS hΓ' d5
        rw [hxs] at hxs'; cases hxs'
        obtain ⟨ys, hys, hyall⟩ := ih6 hΓ' _ _ _ _ rfl
        have happ := list_app_sound (storeHeadsOnly_base hS) hΓ' hqs hys
          (draft_helper d7 (by decide) (by decide))
        refine ⟨_, by rw [happ, toTList?_mkTList], fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
          obtain ⟨L, rhs, T, c, nf, rfl, -, hpp⟩ := hxall x hx
          exact ⟨_, L, rhs, T, rfl, Γ', Γx, _, _, c, d3, hΓx, hpp⟩
        · exact hyall e he)
    hd
  exact hall hΓ _ _ _ _ rfl

/-- The recursor signatures in scope (`with-rec-sigs`): the returned equations are checked. -/
theorem withRecSigs_published {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {rest allRs saf allNms np eqs : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ
      (.app "with-rec-sigs" [rest, allRs, saf, allNms, np, eqs])) :
    AllChecked (DraftTheory maxNat store) eqs := by
  let M : TCtx → TTerm → Prop := fun Γ j => CtxOnlyFamHeads Γ →
    ∀ rest allRs saf allNms np eqs : TTerm,
      j = .app "with-rec-sigs" [rest, allRs, saf, allNms, np, eqs] →
      AllChecked (DraftTheory maxNat store) eqs
  have hall : M Γ (.app "with-rec-sigs" [rest, allRs, saf, allNms, np, eqs]) :=
    sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ _ _ _ _ _ hj => by
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim)
    (fun Γ' inst hr hp hhold hΓ' rest allRs saf allNms np eqs hcj => by
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_wrs
      rcases (draft_rule_cases2 hrm hi hcj).2.2.2.1 rfl with rfl | rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ib, ips, hps, hb, hnil⟩ := inv_prem_with hpi
        rw [inv_prem_nil hnil, List.append_nil] at hps
        obtain ⟨ib1, hib1, hbnil⟩ := inv_prem_atom hb
        rw [inv_prem_nil hbnil] at hib1
        rw [hib1] at hps
        rw [hps] at hhold
        have ih := hhold _ List.mem_cons_self
        simp only [PremHoldsCtx, lpFamHead, hoSW, hoSWAppFrom, hoSWList, List.map,
          String.reduceEq, ↓reduceIte] at ih
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact ih (ctxOnlyFamHeads_cons (fam := "TmpSig") hΓ' (by decide)) _ _ _ _ _ _ rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
        rw [inv_prem_nil hnil] at hps1
        rw [hps1] at hp
        have d1 := sprem_req' (hp _ List.mem_cons_self)
        simp only [hoSW, List.map] at d1
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, rfl, -, rfl, rfl, rfl⟩ := hce
        exact chkRecRulesAll_published hS hΓ' d1)
    hd
  exact hall hΓ _ _ _ _ _ _ rfl

/-- The constructor signatures in scope (`with-ctor-sigs`): the returned equations are checked. -/
theorem withCtorSigs_published {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {cs rs saf allNms np eqs : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ
      (.app "with-ctor-sigs" [cs, rs, saf, allNms, np, eqs])) :
    AllChecked (DraftTheory maxNat store) eqs := by
  let M : TCtx → TTerm → Prop := fun Γ j => CtxOnlyFamHeads Γ →
    ∀ cs rs saf allNms np eqs : TTerm,
      j = .app "with-ctor-sigs" [cs, rs, saf, allNms, np, eqs] →
      AllChecked (DraftTheory maxNat store) eqs
  have hall : M Γ (.app "with-ctor-sigs" [cs, rs, saf, allNms, np, eqs]) :=
    sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ _ _ _ _ _ hj => by
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim)
    (fun Γ' inst hr hp hhold hΓ' cs rs saf allNms np eqs hcj => by
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_wcs
      rcases (draft_rule_cases2 hrm hi hcj).2.2.2.2.1 rfl with rfl | rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ib, ips, hps, hb, hnil⟩ := inv_prem_with hpi
        rw [inv_prem_nil hnil, List.append_nil] at hps
        obtain ⟨ib1, hib1, hbnil⟩ := inv_prem_atom hb
        rw [inv_prem_nil hbnil] at hib1
        rw [hib1] at hps
        rw [hps] at hhold
        have ih := hhold _ List.mem_cons_self
        simp only [PremHoldsCtx, lpFamHead, hoSW, hoSWAppFrom, hoSWList, List.map,
          String.reduceEq, ↓reduceIte] at ih
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact ih (ctxOnlyFamHeads_cons (fam := "TmpSig") hΓ' (by decide)) _ _ _ _ _ _ rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, q1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom q1
        rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
        rw [hps1] at hp
        have d2 := sprem_req' (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [hoSW, List.map] at d2
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact withRecSigs_published hS hΓ' d2)
    hd
  exact hall hΓ _ _ _ _ _ _ rfl

/-- The inductive signatures in scope (`with-ind-sigs`): the returned equations are checked. -/
theorem withIndSigs_published {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {ts cs rs saf allNms np eqs : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ
      (.app "with-ind-sigs" [ts, cs, rs, saf, allNms, np, eqs])) :
    AllChecked (DraftTheory maxNat store) eqs := by
  let M : TCtx → TTerm → Prop := fun Γ j => CtxOnlyFamHeads Γ →
    ∀ ts cs rs saf allNms np eqs : TTerm,
      j = .app "with-ind-sigs" [ts, cs, rs, saf, allNms, np, eqs] →
      AllChecked (DraftTheory maxNat store) eqs
  have hall : M Γ (.app "with-ind-sigs" [ts, cs, rs, saf, allNms, np, eqs]) :=
    sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' _ _ _ _ _ _ _ hj => by
      subst hj; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim)
    (fun Γ' inst hr hp hhold hΓ' ts cs rs saf allNms np eqs hcj => by
      obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hcj (by decide) (by decide) (by decide)
        lp_noArity_wis
      rcases (draft_rule_cases2 hrm hi hcj).2.2.2.2.2.1 rfl with rfl | rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ib, ips, hps, hb, hnil⟩ := inv_prem_with hpi
        rw [inv_prem_nil hnil, List.append_nil] at hps
        obtain ⟨ib1, hib1, hbnil⟩ := inv_prem_atom hb
        rw [inv_prem_nil hbnil] at hib1
        rw [hib1] at hps
        rw [hps] at hhold
        have ih := hhold _ List.mem_cons_self
        simp only [PremHoldsCtx, lpFamHead, hoSW, hoSWAppFrom, hoSWList, List.map,
          String.reduceEq, ↓reduceIte] at ih
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact ih (ctxOnlyFamHeads_cons (fam := "TmpSig") hΓ' (by decide)) _ _ _ _ _ _ _ rfl
      · obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
        cases hcs
        rw [hcj] at hce
        obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
        rw [inv_prem_nil hnil] at hps1
        rw [hps1] at hp
        have d1 := sprem_req' (hp _ List.mem_cons_self)
        simp only [hoSW, List.map] at d1
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
        exact withCtorSigs_published hS hΓ' d1)
    hd
  exact hall hΓ _ _ _ _ _ _ _ rfl

/-- **Published = checked, for a whole inductive block**: every equation a derived
`check-recursors` returns is a checked equation (`CheckedEq`). -/
theorem checkRecursors_published {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnlyEq store) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ)
    {ts cs rs saf allNms np eqs : TTerm}
    (hd : SDerivable (DraftTheory maxNat store) Γ
      (.app "check-recursors" [ts, cs, rs, saf, allNms, np, eqs])) :
    AllChecked (DraftTheory maxNat store) eqs := by
  rcases hd.ends_with with ⟨f, hm⟩ | ⟨inst, hr, hc, hp⟩
  · exact (not_mem_ctx_of_head hΓ (by decide) hm).elim
  · obtain ⟨r, hrm, hi⟩ := draft_inst_of_concl hS hr hc (by decide) (by decide) (by decide)
      lp_noArity_chkr
    obtain rfl := (draft_rule_cases2 hrm hi hc).2.2.2.2.2.2 rfl
    obtain ⟨cc, τ, bound, _, hcs, _, hpi, hce⟩ := hi
    cases hcs
    rw [hc] at hce
    obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
    rw [inv_prem_nil hnil] at hps1
    rw [hps1] at hp
    have d1 := sprem_req' (hp _ List.mem_cons_self)
    simp only [hoSW, List.map] at d1
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
    exact withIndSigs_published hS hΓ d1

/-- The instance of a premise that is a judgment, or a judgment under one family assumption. -/
def simpleInst (fh : String → String) (τ : HOSolution) :
    PaperPrem → Option (ScopedPrem String TTerm)
  | .atom p args => some (.req (.app p (args.map (hoSW τ 0))))
  | .withAssump fam fargs [.atom p args] =>
      some (.withAssump fam (.app (fh fam) (fargs.map (hoSW τ 0)))
        (.req (.app p (args.map (hoSW τ 0)))))
  | _ => none

/-- A premise of either simple shape contributes its instance to the instance of the premise
list. -/
theorem simpleInst_mem {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool} :
    ∀ {bound : Nat} {τ : HOSolution} {ps : List PaperPrem} {ips : List (ScopedPrem String TTerm)},
      PremListInst st fh wild bound τ ps ips →
      ∀ {p : PaperPrem} {q : ScopedPrem String TTerm}, p ∈ ps → simpleInst fh τ p = some q →
        q ∈ ips
  | _, _, _, _, .nil, _, _, hp, _ => (List.not_mem_nil hp).elim
  | _, _, _, _, .cons hp0 hps, p, q, hp, hq => by
      rcases List.mem_cons.mp hp with rfl | hp
      · refine List.mem_append_left _ ?_
        cases hp0 with
        | atom =>
            simp only [simpleInst, Option.some.injEq] at hq
            subst hq; exact List.mem_singleton_self _
        | withAssump hbody =>
            rename_i body _
            match body, hbody with
            | [.atom _ _], hb =>
                obtain ⟨ps', hps', hnil⟩ := inv_prem_atom hb
                rw [inv_prem_nil hnil] at hps'
                subst hps'
                simp only [simpleInst, Option.some.injEq] at hq
                subst hq; exact List.mem_singleton_self _
            | [], _ => simp [simpleInst] at hq
            | [.equal _ _], _ | [.neq _ _], _ | [.absent _], _ | [.fresh _ _], _
            | [.each _ _ _ _], _ | [.withAssump _ _ _], _ | [.reset _ _], _ | [.empty _], _ =>
                simp [simpleInst] at hq
            | _ :: _ :: _, _ => simp [simpleInst] at hq
        | equal | neq | absent | fresh | each | reset | empty => simp [simpleInst] at hq
      · exact List.mem_append_right _ (simpleInst_mem hps hp hq)

/-- **The package of the draft's block check**: every instance of the draft's `ind/check-block`
whose premises are derivable concludes a pending package whose equations are checked equations
(`AllChecked`): the output of its `check-recursors` premise, run with the declaration's safety in
scope. -/
theorem checkBlock_package {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnlyEq store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead dCheckBlock inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (DraftTheory maxNat store) Γ p) :
    ∃ allowU types ctors recs saf types' ctors' admitRecs eqs : TTerm,
      inst.concl = .app "check-ind-block" [allowU, types, ctors, recs,
        .app "pending-pkg" [saf, types', .app "pair" [ctors', .app "pair" [admitRecs, eqs]]]] ∧
      AllChecked (DraftTheory maxNat store) eqs := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs
  have hmem := simpleInst_mem hpi
    (p := .withAssump "CtxSafety" [.app "unit" [], .loc 2] [.atom "check-recursors"
      [.loc 14, .loc 15, .loc 35, .loc 2, .loc 9, .loc 6, .loc 36]])
    (by simp [dCheckBlock]) rfl
  have hd := hp _ hmem
  cases hd with
  | withAssump hq =>
      cases hq with
      | req hj =>
          simp only [List.map_cons, List.map_nil, lpFamHead] at hj
          have hall := checkRecursors_published hS
            (ctxOnlyFamHeads_cons (fam := "CtxSafety") hΓ (by decide)) hj
          refine ⟨?w1, ?w2, ?w3, ?w4, ?w5, ?w6, ?w7, ?w8, hoSW τ 0 (.loc 36), ?heq, hall⟩
          case heq =>
            rw [hce]
            simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil]
            exact rfl

/-- The names of the kernel's rules the change replaces or adds. -/
def draftNames : List String := recEqDraftRules.map (·.name)

/-- The kernel's rule list with the change installed: the replaced rules removed, the change's
rules added. -/
def lpRulesPost : List PaperRule :=
  lpRules.filter (fun r => !(draftNames.contains r.name)) ++ recEqDraftRules

/-- Twenty of the change's rules replace kernel rules of the same name; three are new
(`reqs/nil`, `reqs/cons`, `lp/step-ind-eq`). -/
theorem lpRulesPost_length : lpRulesPost.length = 844 := by
  simp only [lpRulesPost, List.length_append, lpRules, List.filter_append]
  decide

/-- Every derivation of the kernel with the change installed is one of `DraftTheory`, so the
theorems of this section hold for it. -/
theorem post_to_draft {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SDerivable (PaperTheory (withNatHostRels maxNat store) lpFamHead lpRulesPost) Γ j) :
    SDerivable (DraftTheory maxNat store) Γ j :=
  h.mono fun inst hr => by
    cases hr with
    | storeFact hs => exact .storeFact hs
    | inferRule hmem hi =>
        refine .inferRule ?_ hi
        rcases List.mem_append.mp hmem with h | h
        · exact List.mem_append_left _ (List.mem_filter.mp h).1
        · exact List.mem_append_right _ h

/-! ## 6. Controls -/

private theorem lpRules_no_conv' : noInferHeadIn ["conv"] lpRules = true :=
  noInferHeadIn_lpRules (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

section Kit

variable {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx}

/-- A derivation of the kernel's own theory is one of the theory with `cv/extra`. -/
theorem lean_to_extra (hS : StoreHeadsOnlyEq store) {j : TTerm}
    (h : SDerivable (LeanTheory maxNat store) Γ j) :
    SDerivable (ConvExtraTheory maxNat store) Γ j :=
  h.mono fun inst hr => by
    cases hr with
    | storeFact hs =>
        refine ⟨.storeFact hs, fun t s A hc => ?_⟩
        dsimp only at hc; rw [hc] at hs
        rcases hs with h' | h'
        · obtain ⟨h'', _, he, hh⟩ := hS _ h'
          cases (Term.app.inj he).1
          rcases hh with hh | hh <;> exact absurd hh (by decide)
        · exact (not_natHostRel_of_head (by decide) h').elim
    | inferRule hmem hi =>
        exact ⟨.inferRule (List.mem_append_left _ hmem) hi, fun t s A hc =>
          (inferInst_not_head_of_list lpRules_no_conv' hmem hi List.mem_cons_self hc).elim⟩

/-- A helper judgment derived by the kit of the typed theory. -/
theorem kit_to_extra (hS : StoreHeadsOnlyEq store) {h : String} {args : List TTerm}
    (hd : SDerivable (TypingTheory maxNat store []) Γ (.app h args))
    (hh : h ∉ typingDependentHeads) (hc : h ≠ "conv") :
    SDerivable (ConvExtraTheory maxNat store) Γ (.app h args) :=
  lean_to_extra hS (conv_conservative convRules_concludeConv
    (typing_conservative (fun _ hr => (List.not_mem_nil hr).elim) hd
      (fun _ _ he => (Term.app.inj he).1 ▸ hh))
    (fun _ he => hc (Term.app.inj he).1))

/-- One rule instance of the theory with `cv/extra`, under a solution read from a list of values. -/
theorem cxx_step {r : PaperRule} (hr : r ∈ lpRules ++ convExtraAll) {vs : List TTerm}
    {bound : Nat} {c : TTerm} {ips : List (ScopedPrem String TTerm)} (hk : r.kind = .infer)
    (hc : r.concls = [c]) (hwf : solWf r.nlocals bound (tauOf vs))
    (hpl : PremListInst (withNatHostRels maxNat store) lpFamHead r.isWild bound (tauOf vs) r.prems
      ips)
    (hp : ∀ p ∈ ips, SPremDerivable (ConvExtraTheory maxNat store) Γ p) {j : TTerm}
    (hj : hoSW (tauOf vs) 0 c = j) (hok : LitsOkConv j) :
    SDerivable (ConvExtraTheory maxNat store) Γ j := by
  subst hj
  exact SDerivable.rule (r := (⟨ips, hoSW (tauOf vs) 0 c⟩ : ScopedInst String TTerm))
    ⟨PaperTheory.inferRule hr ⟨c, tauOf vs, bound, hk, hc, hwf, hpl, rfl⟩, hok⟩ hp

/-- A store fact, in the theory with `cv/extra`. -/
theorem cxx_store {a : TTerm} (h : store a) (hok : LitsOkConv a) :
    SDerivable (ConvExtraTheory maxNat store) Γ a :=
  SDerivable.rule (r := (⟨[], a⟩ : ScopedInst String TTerm))
    ⟨PaperTheory.storeFact (Or.inl h), hok⟩ prems_nil

theorem mem_cxx_extra : cvExtra ∈ lpRules ++ convExtraAll :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- **`cv/extra` at a published equation without universe parameters**: the store's
`(env-eq nil l r T)` derives `(conv l r T)`. -/
theorem cxx_extra_mono (hS : StoreHeadsOnlyEq store) {l r T : TTerm}
    (hs : store (.app "env-eq" [tNil, l, r, T]))
    (hg : [tNil, l, r, T, tNil, l, r, T].all (goodVal 0) = true)
    (hok : LitsOkConv (.app "conv" [l, r, T])) :
    SDerivable (ConvExtraTheory maxNat store) Γ (.app "conv" [l, r, T]) := by
  have hl : [l].all (goodVal 0) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg ⊢; exact hg.2.1
  have hr : [r].all (goodVal 0) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg ⊢; exact hg.2.2.1
  have hT : [T].all (goodVal 0) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg ⊢
    exact hg.2.2.2.1
  exact cxx_step mem_cxx_extra (vs := [tNil, l, r, T, tNil, l, r, T]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) hg)
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))))))
    (prems_cons (.req (cxx_store hs (litsOkConv_ne (by decide))))
      (prems_cons (.req (kit_to_extra hS (d_sameLenNil (maxNat := maxNat) (store := store)
        (ts := []) (Γ := Γ)) (by decide) (by decide)))
      (prems_cons (.req (kit_to_extra hS (d_lvlsOkNil (maxNat := maxNat) (store := store)
        (ts := []) (Γ := Γ)) (by decide) (by decide)))
      (prems_cons (.req (kit_to_extra hS (d_instNil (maxNat := maxNat) (store := store)
        (ts := []) (Γ := Γ) hl) (by decide) (by decide)))
      (prems_cons (.req (kit_to_extra hS (d_instNil (maxNat := maxNat) (store := store)
        (ts := []) (Γ := Γ) hr) (by decide) (by decide)))
      (prems_cons (.req (kit_to_extra hS (d_instNil (maxNat := maxNat) (store := store)
        (ts := []) (Γ := Γ) hT) (by decide) (by decide))) prems_nil)))))) rfl hok

/-- In a context of family assumptions, every conversion that an instance of `cv/extra` with
derivable premises concludes comes from a published equation, and at an equation without universe
parameters its left side is that equation's left side. -/
theorem extra_lhs_mono (hS : StoreHeadsOnlyEq store) (hΓ : CtxOnlyFamHeads Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvExtra inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (ConvExtraTheory maxNat store) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ∃ ps l r T, store (.app "env-eq" [ps, l, r, T]) ∧ (ps = tNil → t = l) := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs
  rw [hc] at hce
  obtain ⟨ps1, hps1, q1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, q2⟩ := inv_prem_atom q1
  obtain ⟨ps3, hps3, q3⟩ := inv_prem_atom q2
  obtain ⟨ps4, hps4, _⟩ := inv_prem_atom q3
  rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp
  have m1 : ∀ {α} {a : α} {l : List α}, a ∈ a :: l := List.mem_cons_self
  have mS : ∀ {α} {a b : α} {l : List α}, a ∈ l → a ∈ b :: l := List.mem_cons_of_mem _
  have h1 := sprem_req' (hp _ m1)
  have h4 := sprem_req' (hp _ (mS (mS (mS m1))))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce h1 h4
  obtain ⟨rfl, rfl, rfl⟩ := hce
  rcases eqFact_of_derived h1 with ⟨f, hm⟩ | hs
  · exact (not_mem_ctx_of_head hΓ (by decide) hm).elim
  · refine ⟨_, _, _, _, hs, fun hps => ?_⟩
    rw [hps] at h4
    have h4' := convExtra_conservative h4 (fun h args he => by
      cases (Term.app.inj he).1; exact ⟨by decide, by decide⟩)
    exact inst_lvls_nil (storeHeadsOnly_base hS) hΓ h4'

end Kit

/-! ### The control environment

`N : Type` with `N.zero : N` and `N.succ : N → N`, and its recursor into `Type`,
`N.rec : (m : N → Type) → m N.zero → ((n : N) → m n → m (N.succ n)) → (t : N) → m t`, with its two
rules; an axiom `N.bad : N` is a closed term of `N` that no rule covers. The store holds the five
signatures and the two equations the admission change publishes for `N.rec`; the declaration is
safe and has no locals. Binders are anonymous, as the kernel reads them. -/

namespace IotaCtl

def kNN : KName := kN "N"
def kNZ : KName := .str (kN "N") "zero"
def kNS : KName := .str (kN "N") "succ"
def kNR : KName := .str (kN "N") "rec"
def kNB : KName := .str (kN "N") "bad"

def appT (f a : TTerm) : TTerm := .app "App" [f, a]
def lamT (A b : TTerm) : TTerm := .app "Lam" [A, .lam b]
def piTm (A b : TTerm) : TTerm := .app "Pi" [A, .lam b]

def tN : TTerm := cT "N"
def tZc : TTerm := .app "Const" [nmT2 "N" "zero", tNil]
def tSc : TTerm := .app "Const" [nmT2 "N" "succ", tNil]
def tRc : TTerm := .app "Const" [nmT2 "N" "rec", tNil]
def tBc : TTerm := .app "Const" [nmT2 "N" "bad", tNil]
/-- `N → Type`. -/
def tMot : TTerm := piTm tN tSort1
/-- `m N.zero`, below the motive `m`. -/
def tMinZ : TTerm := appT (.bvar 0) tZc
/-- `(n : N) → m n → m (N.succ n)`, below `m` and `z`. -/
def tMinS : TTerm :=
  piTm tN (piTm (appT (.bvar 2) (.bvar 0)) (appT (.bvar 3) (appT tSc (.bvar 1))))
/-- `N.rec m z s t`. -/
def recT (m z s t : TTerm) : TTerm := appT (appT (appT (appT tRc m) z) s) t
/-- The recursor's type. -/
def tRecTy : TTerm := piTm tMot (piTm tMinZ (piTm tMinS (piTm tN (appT (.bvar 3) (.bvar 0)))))

/-- `λ m z s. N.rec m z s N.zero`. -/
def lZ : TTerm := lamT tMot (lamT tMinZ (lamT tMinS (recT (.bvar 2) (.bvar 1) (.bvar 0) tZc)))
/-- `λ m z s. z`. -/
def rZ : TTerm := lamT tMot (lamT tMinZ (lamT tMinS (.bvar 1)))
/-- `(m : N → Type) → m N.zero → (…) → m N.zero`. -/
def tyZ : TTerm := piTm tMot (piTm tMinZ (piTm tMinS (appT (.bvar 2) tZc)))
/-- `λ m z s n. N.rec m z s (N.succ n)`. -/
def lS : TTerm :=
  lamT tMot (lamT tMinZ (lamT tMinS (lamT tN
    (recT (.bvar 3) (.bvar 2) (.bvar 1) (appT tSc (.bvar 0))))))
/-- `λ m z s n. s n (N.rec m z s n)`. -/
def rS : TTerm :=
  lamT tMot (lamT tMinZ (lamT tMinS (lamT tN
    (appT (appT (.bvar 1) (.bvar 0)) (recT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))))))
/-- `(m : N → Type) → m N.zero → (…) → (n : N) → m (N.succ n)`. -/
def tyS : TTerm :=
  piTm tMot (piTm tMinZ (piTm tMinS (piTm tN (appT (.bvar 3) (appT tSc (.bvar 0))))))
/-- The left side an equation for `N.bad` would have: `λ m z s. N.rec m z s N.bad`. -/
def lBad : TTerm := lamT tMot (lamT tMinZ (lamT tMinS (recT (.bvar 2) (.bvar 1) (.bvar 0) tBc)))

def NR : RawExpr := .const kNN []
def ZR : RawExpr := .const kNZ []
def SR : RawExpr := .const kNS []
def motR : RawExpr := .forallE an NR (.sort (.succ .zero)) biD
def minZR : RawExpr := .app (.bvar 0) ZR
def minSR : RawExpr :=
  .forallE an NR
    (.forallE an (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app SR (.bvar 1))) biD) biD
def recR (m z s t : RawExpr) : RawExpr := .app (.app (.app (.app (.const kNR []) m) z) s) t
def recTyR : RawExpr :=
  .forallE an motR (.forallE an minZR (.forallE an minSR
    (.forallE an NR (.app (.bvar 3) (.bvar 0)) biD) biD) biD) biD
/-- `λ m z s. N.rec m z s N.zero`. -/
def LZ : RawExpr :=
  .lam an motR (.lam an minZR (.lam an minSR (recR (.bvar 2) (.bvar 1) (.bvar 0) ZR) biD) biD) biD
/-- `λ m z s. z`. -/
def RZ : RawExpr := .lam an motR (.lam an minZR (.lam an minSR (.bvar 1) biD) biD) biD
/-- `(m : N → Type) → m N.zero → (…) → m N.zero`. -/
def TZ : RawExpr :=
  .forallE an motR (.forallE an minZR (.forallE an minSR (.app (.bvar 2) ZR) biD) biD) biD
/-- `λ m z s n. N.rec m z s (N.succ n)`. -/
def LS : RawExpr :=
  .lam an motR (.lam an minZR (.lam an minSR (.lam an NR
    (recR (.bvar 3) (.bvar 2) (.bvar 1) (.app SR (.bvar 0))) biD) biD) biD) biD
/-- `λ m z s n. s n (N.rec m z s n)`. -/
def RS : RawExpr :=
  .lam an motR (.lam an minZR (.lam an minSR (.lam an NR
    (.app (.app (.bvar 1) (.bvar 0)) (recR (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))) biD) biD) biD)
    biD
/-- `(m : N → Type) → m N.zero → (…) → (n : N) → m (N.succ n)`. -/
def TS : RawExpr :=
  .forallE an motR (.forallE an minZR (.forallE an minSR
    (.forallE an NR (.app (.bvar 3) (.app SR (.bvar 0))) biD) biD) biD) biD

def nInfo : RawConstInfo :=
  .inductInfo kNN [] (.sort (.succ .zero)) 0 0 0 [kNN] [kNZ, kNS] true false false
def zInfo : RawConstInfo := .ctorInfo kNZ [] NR kNN 0 0 0 false
def sInfo : RawConstInfo := .ctorInfo kNS [] (.forallE an NR NR biD) kNN 1 0 1 false
def recInfo : RawConstInfo :=
  .recInfo kNR [] recTyR [kNN] 0 0 1 2 [⟨kNZ, 0, RZ⟩, ⟨kNS, 1, RS⟩] false false
def badInfo : RawConstInfo := .axiomInfo kNB [] NR false

def env : RawEnv where
  lookup n :=
    if n = kNN then some nInfo
    else if n = kNZ then some zInfo
    else if n = kNS then some sInfo
    else if n = kNR then some recInfo
    else if n = kNB then some badInfo
    else none
  quotInit := false

/-- The equations of the environment: the two iota rules of `N.rec`. -/
def eqs (df : RawDefEq) : Prop := df = ⟨[], LZ, RZ, TZ⟩ ∨ df = ⟨[], LS, RS, TS⟩

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    ci = nInfo ∨ ci = zInfo ∨ ci = sInfo ∨ ci = recInfo ∨ ci = badInfo := by
  simp only [env] at h
  split at h
  · cases h; exact .inl rfl
  split at h
  · cases h; exact .inr (.inl rfl)
  split at h
  · cases h; exact .inr (.inr (.inl rfl))
  split at h
  · cases h; exact .inr (.inr (.inr (.inl rfl)))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr rfl)))
  cases h

theorem env_N : env.lookup kNN = some nInfo := by simp [env]
theorem env_Z : env.lookup kNZ = some zInfo := by simp [env, kNN, kNZ, kN]
theorem env_S : env.lookup kNS = some sInfo := by simp [env, kNN, kNZ, kNS, kN]
theorem env_R : env.lookup kNR = some recInfo := by simp [env, kNN, kNZ, kNS, kNR, kN]
theorem env_B : env.lookup kNB = some badInfo := by simp [env, kNN, kNZ, kNS, kNR, kNB, kN]

theorem env_mono : ∀ c ci, env.lookup c = some ci → ci.levelParams = [] := by
  intro c ci h
  rcases env_lookup h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem eqs_mono : ∀ df, eqs df → df.lparams = [] := by
  rintro df (rfl | rfl) <;> rfl

def sigN : TTerm := .app "env-sig" [nmT "N", .app "sig" [tNil, tSort1, tSafe]]
def sigZ : TTerm := .app "env-sig" [nmT2 "N" "zero", .app "sig" [tNil, tN, tSafe]]
def sigS : TTerm := .app "env-sig" [nmT2 "N" "succ", .app "sig" [tNil, piTm tN tN, tSafe]]
def sigR : TTerm := .app "env-sig" [nmT2 "N" "rec", .app "sig" [tNil, tRecTy, tSafe]]
def sigB : TTerm := .app "env-sig" [nmT2 "N" "bad", .app "sig" [tNil, tN, tSafe]]
/-- The equation published for `N.zero`. -/
def eqZ : TTerm := .app "env-eq" [tNil, lZ, rZ, tyZ]
/-- The equation published for `N.succ`. -/
def eqS : TTerm := .app "env-eq" [tNil, lS, rS, tyS]

def store (a : TTerm) : Prop :=
  a = sigN ∨ a = sigZ ∨ a = sigS ∨ a = sigR ∨ a = sigB ∨ a = eqZ ∨ a = eqS

theorem tr_LZ : trTm [] 0 lZ = some LZ := rfl
theorem tr_RZ : trTm [] 0 rZ = some RZ := rfl
theorem tr_TZ : trTm [] 0 tyZ = some TZ := rfl
theorem tr_LS : trTm [] 0 lS = some LS := rfl
theorem tr_RS : trTm [] 0 rS = some RS := rfl
theorem tr_TS : trTm [] 0 tyS = some TS := rfl
theorem tr_recTy : trTm [] 0 tRecTy = some recTyR := rfl

theorem store_heads : StoreHeadsOnlyEq store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem storeSim : StoreSim store env where
  sig := by
    intro c sg h
    simp only [store, sigN, sigZ, sigS, sigR, sigB, eqZ, eqS, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨_, _, tNil, tSort1, tSafe, rfl, env_N, rfl, rfl, rfl, rfl,
        by simp [nInfo, RawConstInfo.isUnsafe], by simp [nInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tN, tSafe, rfl, env_Z, rfl, rfl, rfl, rfl,
        by simp [zInfo, RawConstInfo.isUnsafe], by simp [zInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, piTm tN tN, tSafe, rfl, env_S, rfl, rfl, rfl, rfl,
        by simp [sInfo, RawConstInfo.isUnsafe], by simp [sInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tRecTy, tSafe, rfl, env_R, rfl, rfl, tr_recTy, rfl,
        by simp [recInfo, RawConstInfo.isUnsafe], by simp [recInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tN, tSafe, rfl, env_B, rfl, rfl, rfl, rfl,
        by simp [badInfo, RawConstInfo.isUnsafe], by simp [badInfo, RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [store, sigN, sigZ, sigS, sigR, sigB, eqZ, eqS, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact absurd h (by decide)

theorem storeIndSim : StoreIndSim store env where
  ind := by
    intro I e h
    simp only [store, sigN, sigZ, sigS, sigR, sigB, eqZ, eqS, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact absurd h (by decide)
  ctor := by
    intro c e h
    simp only [store, sigN, sigZ, sigS, sigR, sigB, eqZ, eqS, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact absurd h (by decide)

theorem storeQuotSim : StoreQuotSim store env := by
  intro h
  simp only [store, sigN, sigZ, sigS, sigR, sigB, eqZ, eqS, Term.app.injEq, List.cons.injEq,
    and_true] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    exact absurd h (by decide)

/-- The published equations are those of `eqs`. -/
theorem storeEqSim : StoreEqSim store eqs where
  eq := by
    intro ps l r T h
    simp only [store, sigN, sigZ, sigS, sigR, sigB, eqZ, eqS, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ |
      ⟨-, rfl, rfl, rfl, rfl⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨[], LZ, RZ, TZ, rfl, tr_LZ, tr_RZ, tr_TZ, rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨[], LS, RS, TS, rfl, tr_LS, tr_RS, tr_TS, rfl, rfl, rfl, Or.inr rfl⟩

/-- A safe declaration with no locals. -/
def ctx : TCtx := [("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

theorem convCtx : ConvCtx env [] .safe ctx where
  fam := ctxOnlyFamHeads_cons (fam := "CtxSafety") ctxOnlyFamHeads_nil (by decide)
  lparams := ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_nil [])
  safety := by
    intro f sv hm
    simp only [ctx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    obtain ⟨-, -, -, rfl, -⟩ := hm
    rfl
  tmpSig := by
    intro f c sg hm
    simp only [ctx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    obtain ⟨-, h, -⟩ := hm
    exact absurd h (by decide)

theorem locals : LocalsTr true [] (ctxLocals ctx) [] [] := by
  simpa [ctx, ctxLocals, localEntry?] using (LocalsTr.nil : LocalsTr true [] [] [] [])

abbrev Th := ConvExtraTheory 8 store

/-! #### Positive control: the two iota equations -/

/-- The kernel derives the published equation for `N.zero` by `cv/extra`. -/
theorem derive_zero : SDerivable Th ctx (.app "conv" [lZ, rZ, tyZ]) :=
  cxx_extra_mono store_heads (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (by decide) (litsOkConv_of rfl rfl rfl)

/-- The kernel derives the published equation for `N.succ` by `cv/extra`. -/
theorem derive_succ : SDerivable Th ctx (.app "conv" [lS, rS, tyS]) :=
  cxx_extra_mono store_heads (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    (by decide) (litsOkConv_of rfl rfl rfl)

/-- **Iota at `N.zero`, carried to `TypedDefEq`**:
`λ m z s. N.rec m z s N.zero ≡ λ m z s. z : (m : N → Type) → m N.zero → (…) → m N.zero`. -/
theorem zero_typed : TypedDefEq true .semEqZero env eqs [] .safe [] LZ RZ TZ := by
  obtain ⟨t', s', A', ht, hs, hA, -, -, -, hd⟩ :=
    convExtra_sound_monomorphic store_heads storeSim storeIndSim storeQuotSim storeEqSim env_mono
      eqs_mono convCtx derive_zero [] [] locals
  rw [tr_LZ] at ht; rw [tr_RZ] at hs; rw [tr_TZ] at hA
  cases ht; cases hs; cases hA
  exact hd

/-- **Iota at `N.succ`, carried to `TypedDefEq`**:
`λ m z s n. N.rec m z s (N.succ n) ≡ λ m z s n. s n (N.rec m z s n)`. -/
theorem succ_typed : TypedDefEq true .semEqZero env eqs [] .safe [] LS RS TS := by
  obtain ⟨t', s', A', ht, hs, hA, -, -, -, hd⟩ :=
    convExtra_sound_monomorphic store_heads storeSim storeIndSim storeQuotSim storeEqSim env_mono
      eqs_mono convCtx derive_succ [] [] locals
  rw [tr_LS] at ht; rw [tr_RS] at hs; rw [tr_TS] at hA
  cases ht; cases hs; cases hA
  exact hd

/-! #### Negative control: a constructor no rule covers -/

/-- Every conversion `cv/extra` concludes in a context of family assumptions has, as its left
side, the left side of a published equation: `N.rec m z s N.zero` or `N.rec m z s (N.succ n)`,
closed over the motive, the minors and the fields. -/
theorem extra_lhs {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels 8 store) lpFamHead cvExtra inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable Th Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) : t = lZ ∨ t = lS := by
  obtain ⟨ps, l, r, T, hs, ht⟩ := extra_lhs_mono store_heads hΓ hi hp hc
  simp only [store, sigN, sigZ, sigS, sigR, sigB, eqZ, eqS, Term.app.injEq, List.cons.injEq,
    and_true] at hs
  rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ |
    ⟨-, rfl, rfl, rfl, rfl⟩
  all_goals first | exact absurd h (by decide) | skip
  · exact .inl (ht rfl)
  · exact .inr (ht rfl)

/-- **No equation for `N.bad`.** No instance of `cv/extra` with derivable premises concludes a
conversion whose left side is `λ m z s. N.rec m z s N.bad`: the published equations cover the
constructors of `N.rec`'s rules only. -/
theorem bad_refused {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels 8 store) lpFamHead cvExtra inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable Th Γ p) {s A : TTerm} :
    inst.concl ≠ .app "conv" [lBad, s, A] := by
  intro hc
  rcases extra_lhs hΓ hi hp hc with h | h <;> exact absurd h (by decide)

end IotaCtl

/-! #### The computation rules, pointwise

With the motive `m`, the minors `z`, `s` (and the field `n`) as the locals of the context, the
carried equation, applied to them and reduced by `beta`, is the computation rule itself:
`N.rec m z s N.zero ≡ z : m N.zero` and `N.rec m z s (N.succ n) ≡ s n (N.rec m z s n) :
m (N.succ n)`. The reduction types each lambda body below the binders it reduces
(`TypedDefEq.instN` substitutes the locals already applied). -/

namespace IotaCtl

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedMetatheory

abbrev TD := TypedDefEq true .semEqZero env eqs [] .safe

theorem allowed {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    constAllowed .safe ci := by
  rcases env_lookup h with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem envClosed : EnvClosed env eqs where
  type_closed h := by
    rcases env_lookup h with rfl | rfl | rfl | rfl | rfl <;>
      simp [RawConstInfo.type, nInfo, zInfo, sInfo, recInfo, badInfo, ClosedN, NR, recTyR, motR,
        minZR, minSR, ZR, SR]
  value_closed h hv := by
    rcases env_lookup h with rfl | rfl | rfl | rfl | rfl <;>
      simp [RawConstInfo.deltaValue?, nInfo, zInfo, sInfo, recInfo, badInfo] at hv
  eqn_closed hdf := by
    rcases hdf with rfl | rfl <;>
      simp [ClosedN, LZ, RZ, TZ, LS, RS, TS, recR, NR, ZR, SR, motR, minZR, minSR]

/-- A constant of the control environment at its type. -/
theorem tyConst {Γ : List RawLocalDecl} {c : KName} {ci : RawConstInfo}
    (h : env.lookup c = some ci) (hsc : exprLevelsInScope [] ci.type = true) :
    TD Γ (.const c []) (.const c []) ci.type := by
  have hmono := env_mono c ci h
  have := TypedDefEq.constDF (ext := true) (pg := .semEqZero) (eqs := eqs) (ps := []) (Γ := Γ)
    (ls := []) (ls' := []) h (allowed h) (by rw [hmono]; exact hsc) (by simp) (by simp)
    (by simp [hmono]) .nil
  rwa [hmono, substLevelsRaw_nil] at this

theorem tdN {Γ : List RawLocalDecl} : TD Γ NR NR (.sort (.succ .zero)) := tyConst env_N rfl
theorem tdZ {Γ : List RawLocalDecl} : TD Γ ZR ZR NR := tyConst env_Z rfl
theorem tdS {Γ : List RawLocalDecl} : TD Γ SR SR (.forallE an NR NR biD) := tyConst env_S rfl
theorem tdRec {Γ : List RawLocalDecl} : TD Γ (.const kNR []) (.const kNR []) recTyR :=
  tyConst env_R rfl

/-- `m N.zero : Type` below the motive. -/
theorem fmMinZ {Γ : List RawLocalDecl} :
    TD (.cdecl motR :: Γ) minZR minZR (.sort (.succ .zero)) := by
  have hm : TD (.cdecl motR :: Γ) (.bvar 0) (.bvar 0) motR := .bvar .zeroC
  exact .appDF hm tdZ

/-- `(n : N) → m n → m (N.succ n)` is a type below the motive and the first minor. -/
theorem fmMinS {Γ : List RawLocalDecl} :
    TD (.cdecl minZR :: .cdecl motR :: Γ) minSR minSR
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) := by
  have hm2 : TD (.cdecl NR :: .cdecl minZR :: .cdecl motR :: Γ) (.bvar 2) (.bvar 2) motR :=
    .bvar (.succ (.succ .zeroC))
  have hn0 : TD (.cdecl NR :: .cdecl minZR :: .cdecl motR :: Γ) (.bvar 0) (.bvar 0) NR :=
    .bvar .zeroC
  have hA := TypedDefEq.appDF hm2 hn0
  have hm3 : TD (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl NR :: .cdecl minZR :: .cdecl motR :: Γ)
      (.bvar 3) (.bvar 3) motR := .bvar (.succ (.succ (.succ .zeroC)))
  have hn1 : TD (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl NR :: .cdecl minZR :: .cdecl motR :: Γ)
      (.bvar 1) (.bvar 1) NR := .bvar (.succ .zeroC)
  have hB := TypedDefEq.appDF hm3 (TypedDefEq.appDF tdS hn1)
  exact .forallEDF tdN (.forallEDF hA hB)

/-- The three locals `s, z, m` below a context `Γ`. -/
abbrev C3 (Γ : List RawLocalDecl) : List RawLocalDecl :=
  .cdecl minSR :: .cdecl minZR :: .cdecl motR :: Γ

theorem v3m {Γ : List RawLocalDecl} : TD (C3 Γ) (.bvar 2) (.bvar 2) motR :=
  .bvar (.succ (.succ .zeroC))
theorem v3z {Γ : List RawLocalDecl} : TD (C3 Γ) (.bvar 1) (.bvar 1) (.app (.bvar 2) ZR) :=
  .bvar (.succ .zeroC)
theorem v3s {Γ : List RawLocalDecl} : TD (C3 Γ) (.bvar 0) (.bvar 0) (minSR.lift 1 0) :=
  .bvar .zeroC

/-- `N.rec m z s N.zero : m N.zero` below the motive and the minors. -/
theorem tyRecZ {Γ : List RawLocalDecl} :
    TD (C3 Γ) (recR (.bvar 2) (.bvar 1) (.bvar 0) ZR) (recR (.bvar 2) (.bvar 1) (.bvar 0) ZR)
      (.app (.bvar 2) ZR) := by
  have h1 := TypedDefEq.appDF tdRec (v3m (Γ := Γ))
  have h2 := TypedDefEq.appDF h1 (v3z (Γ := Γ))
  have h3 := TypedDefEq.appDF h2 (v3s (Γ := Γ))
  exact TypedDefEq.appDF h3 tdZ

/-- The local context `s, z, m` of the computation rule at `N.zero`. -/
abbrev ΔZ : List RawLocalDecl := C3 []

/-- A closed three-binder telescope applied to the three locals reduces to its body. -/
theorem beta3 {e T : RawExpr} (H : TD (C3 ΔZ) e e T) :
    TD ΔZ (.app (.app (.app (.lam an motR (.lam an minZR (.lam an minSR e biD) biD) biD) (.bvar 2))
        (.bvar 1)) (.bvar 0))
      (((e.inst1 (.bvar 2) 2).inst1 (.bvar 1) 1).inst1 (.bvar 0) 0)
      (((T.inst1 (.bvar 2) 2).inst1 (.bvar 1) 1).inst1 (.bvar 0) 0) := by
  have H3 : TD (.cdecl minZR :: .cdecl motR :: ΔZ) (.lam an minSR e biD) (.lam an minSR e biD)
      (.forallE an minSR T biD) := .lamDF fmMinS H
  have H2 : TD (.cdecl motR :: ΔZ) (.lam an minZR (.lam an minSR e biD) biD)
      (.lam an minZR (.lam an minSR e biD) biD) (.forallE an minZR (.forallE an minSR T biD) biD) :=
    .lamDF fmMinZ H3
  have b1 := TypedDefEq.beta (n := an) (bi := biD) H2 v3m
  have H3' := TypedDefEq.instN envClosed (d₀ := .cdecl motR) v3m H3 (.succ .zero)
  have b2 := TypedDefEq.beta (n := an) (bi := biD) H3' v3z
  have H' := TypedDefEq.instN envClosed (d₀ := .cdecl (minZR.inst1 (.bvar 2) 0)) v3z
    (TypedDefEq.instN envClosed (d₀ := .cdecl motR) v3m H (.succ (.succ .zero))) (.succ .zero)
  have b3 := TypedDefEq.beta (n := an) (bi := biD) H' v3s
  exact .trans (.appDF (.trans (.appDF b1 v3z) b2) v3s) b3

/-- **The computation rule at `N.zero`, pointwise**: in the context `m : N → Type`,
`z : m N.zero`, `s : (n : N) → m n → m (N.succ n)`, `N.rec m z s N.zero ≡ z : m N.zero`, from the
published equation the kernel derives by `cv/extra` (`zero_typed`). -/
theorem zero_pointwise :
    TD ΔZ (recR (.bvar 2) (.bvar 1) (.bvar 0) ZR) (.bvar 1) (.app (.bvar 2) ZR) := by
  have c0 : TD ΔZ LZ RZ TZ :=
    TypedDefEq.weak envClosed (.cdecl minSR) (TypedDefEq.weak envClosed (.cdecl minZR)
      (TypedDefEq.weak envClosed (.cdecl motR) zero_typed))
  have c1 := TypedDefEq.appDF (TypedDefEq.appDF (TypedDefEq.appDF c0 v3m) v3z) v3s
  exact .trans (.symm (beta3 tyRecZ)) (.trans c1 (beta3 v3z))

/-- The four locals `n, s, z, m` below a context `Γ`. -/
abbrev C4 (Γ : List RawLocalDecl) : List RawLocalDecl := .cdecl NR :: C3 Γ

theorem v4m {Γ : List RawLocalDecl} : TD (C4 Γ) (.bvar 3) (.bvar 3) motR :=
  .bvar (.succ (.succ (.succ .zeroC)))
theorem v4z {Γ : List RawLocalDecl} : TD (C4 Γ) (.bvar 2) (.bvar 2) (.app (.bvar 3) ZR) :=
  .bvar (.succ (.succ .zeroC))
theorem v4s {Γ : List RawLocalDecl} :
    TD (C4 Γ) (.bvar 1) (.bvar 1) ((minSR.lift 1 0).lift 1 0) := .bvar (.succ .zeroC)
theorem v4n {Γ : List RawLocalDecl} : TD (C4 Γ) (.bvar 0) (.bvar 0) NR := .bvar .zeroC

/-- `N.rec m z s n : m n` below the motive, the minors and the field. -/
theorem tyRecN {Γ : List RawLocalDecl} :
    TD (C4 Γ) (recR (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
      (recR (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.bvar 0)) := by
  have h1 := TypedDefEq.appDF tdRec (v4m (Γ := Γ))
  have h2 := TypedDefEq.appDF h1 (v4z (Γ := Γ))
  have h3 := TypedDefEq.appDF h2 (v4s (Γ := Γ))
  exact TypedDefEq.appDF h3 (v4n (Γ := Γ))

/-- `N.rec m z s (N.succ n) : m (N.succ n)` below the motive, the minors and the field. -/
theorem tyRecS {Γ : List RawLocalDecl} :
    TD (C4 Γ) (recR (.bvar 3) (.bvar 2) (.bvar 1) (.app SR (.bvar 0)))
      (recR (.bvar 3) (.bvar 2) (.bvar 1) (.app SR (.bvar 0)))
      (.app (.bvar 3) (.app SR (.bvar 0))) := by
  have h1 := TypedDefEq.appDF tdRec (v4m (Γ := Γ))
  have h2 := TypedDefEq.appDF h1 (v4z (Γ := Γ))
  have h3 := TypedDefEq.appDF h2 (v4s (Γ := Γ))
  exact TypedDefEq.appDF h3 (TypedDefEq.appDF tdS (v4n (Γ := Γ)))

/-- `s n (N.rec m z s n) : m (N.succ n)` below the motive, the minors and the field. -/
theorem tyRhsS {Γ : List RawLocalDecl} :
    TD (C4 Γ) (.app (.app (.bvar 1) (.bvar 0)) (recR (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))
      (.app (.app (.bvar 1) (.bvar 0)) (recR (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))
      (.app (.bvar 3) (.app SR (.bvar 0))) := by
  have hsn := TypedDefEq.appDF (v4s (Γ := Γ)) (v4n (Γ := Γ))
  exact TypedDefEq.appDF hsn tyRecN

/-- The local context `n, s, z, m` of the computation rule at `N.succ`. -/
abbrev ΔS : List RawLocalDecl := C4 []

/-- A closed four-binder telescope applied to the four locals reduces to its body. -/
theorem beta4 {e T : RawExpr} (H : TD (C4 ΔS) e e T) :
    TD ΔS (.app (.app (.app (.app
        (.lam an motR (.lam an minZR (.lam an minSR (.lam an NR e biD) biD) biD) biD)
        (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))
      ((((e.inst1 (.bvar 3) 3).inst1 (.bvar 2) 2).inst1 (.bvar 1) 1).inst1 (.bvar 0) 0)
      ((((T.inst1 (.bvar 3) 3).inst1 (.bvar 2) 2).inst1 (.bvar 1) 1).inst1 (.bvar 0) 0) := by
  have H4 : TD (C3 ΔS) (.lam an NR e biD) (.lam an NR e biD) (.forallE an NR T biD) := .lamDF tdN H
  have H3 : TD (.cdecl minZR :: .cdecl motR :: ΔS) (.lam an minSR (.lam an NR e biD) biD)
      (.lam an minSR (.lam an NR e biD) biD) (.forallE an minSR (.forallE an NR T biD) biD) :=
    .lamDF fmMinS H4
  have H2 : TD (.cdecl motR :: ΔS) (.lam an minZR (.lam an minSR (.lam an NR e biD) biD) biD)
      (.lam an minZR (.lam an minSR (.lam an NR e biD) biD) biD)
      (.forallE an minZR (.forallE an minSR (.forallE an NR T biD) biD) biD) := .lamDF fmMinZ H3
  have b1 := TypedDefEq.beta (n := an) (bi := biD) H2 (v4m (Γ := []))
  have b2 := TypedDefEq.beta (n := an) (bi := biD)
    (TypedDefEq.instN envClosed (d₀ := .cdecl motR) (v4m (Γ := [])) H3 (.succ .zero))
    (v4z (Γ := []))
  have b3 := TypedDefEq.beta (n := an) (bi := biD)
    (TypedDefEq.instN envClosed (d₀ := .cdecl (minZR.inst1 (.bvar 3) 0)) (v4z (Γ := []))
      (TypedDefEq.instN envClosed (d₀ := .cdecl motR) (v4m (Γ := [])) H4 (.succ (.succ .zero)))
      (.succ .zero))
    (v4s (Γ := []))
  have b4 := TypedDefEq.beta (n := an) (bi := biD)
    (TypedDefEq.instN envClosed (d₀ := .cdecl ((minSR.inst1 (.bvar 3) 1).inst1 (.bvar 2) 0))
      (v4s (Γ := []))
      (TypedDefEq.instN envClosed (d₀ := .cdecl (minZR.inst1 (.bvar 3) 0)) (v4z (Γ := []))
        (TypedDefEq.instN envClosed (d₀ := .cdecl motR) (v4m (Γ := [])) H
          (.succ (.succ (.succ .zero))))
        (.succ (.succ .zero)))
      (.succ .zero))
    (v4n (Γ := []))
  have e1 := TypedDefEq.trans (TypedDefEq.appDF b1 (v4z (Γ := []))) b2
  have e2 := TypedDefEq.trans (TypedDefEq.appDF e1 (v4s (Γ := []))) b3
  exact TypedDefEq.trans (TypedDefEq.appDF e2 (v4n (Γ := []))) b4

/-- **The computation rule at `N.succ`, pointwise**: in the context `m : N → Type`,
`z : m N.zero`, `s : (n : N) → m n → m (N.succ n)`, `n : N`,
`N.rec m z s (N.succ n) ≡ s n (N.rec m z s n) : m (N.succ n)`, from the published equation the
kernel derives by `cv/extra` (`succ_typed`). -/
theorem succ_pointwise :
    TD ΔS (recR (.bvar 3) (.bvar 2) (.bvar 1) (.app SR (.bvar 0)))
      (.app (.app (.bvar 1) (.bvar 0)) (recR (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))
      (.app (.bvar 3) (.app SR (.bvar 0))) := by
  have c0 : TD ΔS LS RS TS :=
    TypedDefEq.weak envClosed (.cdecl NR) (TypedDefEq.weak envClosed (.cdecl minSR)
      (TypedDefEq.weak envClosed (.cdecl minZR)
        (TypedDefEq.weak envClosed (.cdecl motR) succ_typed)))
  have c1 := TypedDefEq.appDF (TypedDefEq.appDF (TypedDefEq.appDF (TypedDefEq.appDF c0
    (v4m (Γ := []))) (v4z (Γ := []))) (v4s (Γ := []))) (v4n (Γ := []))
  exact .trans (.symm (beta4 tyRecS)) (.trans c1 (beta4 tyRhsS))

end IotaCtl

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConvExtra
