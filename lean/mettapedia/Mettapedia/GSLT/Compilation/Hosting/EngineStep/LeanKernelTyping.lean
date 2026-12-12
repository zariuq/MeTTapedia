module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPolyInst
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader

/-!
# The Typed Typing Rules of `LeanKernel.tcalc`: Soundness for `TypedHasType`

Part 4d of `LeanKernel.tcalc` derives the typing judgments `(infer e A)` and `(check-ty e A)` with
algorithmic premises: `(defeq A B)` in `ty/conv`, `(whnf T (Pi ...))` in `ty/app`, and `whnf`
inside `ensure-sort` and the projection typing of 4f. This module states the typed variant, in
which every such premise is a premise of the declarative typed conversion `(conv t s A)` of §4g
(`LeanKernelConv`), and proves it sound.

* **The typed text.** `typingKernelText` is Part 4d in the kernel's own syntax, one rule per
  syntactic form plus conversion, with the names of 4d: `(defeq A B)` becomes
  `(conv A B (Sort u))`, `(whnf T (Pi ...))` becomes `(conv T (Pi ...) (Sort u))`, and
  `(ensure-sort A u)` becomes `(check-ty A (Sort u))`. Projection typing (4f) is restated in the
  same way, with the maybe-Prop restriction as `(check-ty T (Sort l-zero))`. The kernel's reader
  decodes the text to `typingRules` (build-time `#guard`); the rules without an algorithmic premise
  in 4d decode to exactly the kernel's own rules (`tySort_eq_kernel`, ...).
* **The typed theory.** `TypingTheory` is the kernel's rule list with the eleven rules of 4d
  removed, extended by §4g and by typed rules. Every judgment whose derivation cannot reach a
  typing judgment has the same derivations as in the conversion theory
  (`typing_conservative`), so helper premises are read through their proved meanings.
* **Soundness.** For the typed rules that map to `TypedDefEq` (`typingCoreRules`: sorts,
  variables, constants, application, abstraction, products, `let` and conversion), every derived
  `(infer e A)` and `(check-ty e A)` means `TypedHasType` (extended judgment) of the translated
  terms, given `PolyInstConv` (`typingCoreRules_sound`), and for environments that lean4lean
  reads back, with no further hypothesis on instantiation (`typingCoreRules_sound_wf`). One
  induction (`typing_sound_if`) serves every rule set whose rules are sound for a property of
  the subjects that passes to premises (`SubjectClosed`).
* **Literals.** `ty/nat` and `ty/str` require only that `Nat` (resp. `String`, `Char.ofNat`,
  `String.ofList`) is declared, as Lean's kernel does, which trusts that these are the Prelude's.
  `PreludeLiterals` states that trust as a hypothesis on the environment, made of lookups; under
  it both rules are sound for the literals whose payload decodes (`typingLitRules_sound`,
  `litsOk`). Without the hypothesis the statement is false (`tyNat_gap_witness`), and so it is
  for a payload that does not decode (`malformed_literal_witness`).
* **Projections.** `ty/proj` with its typed helpers is stated but not proved: a
  universe-polymorphic structure needs more than `PolyInstConv`, and the store simulation does
  not read the kernel's inductive and constructor entries.
* **Controls.** Derivations through `ty/app` whose function type and argument type only convert
  (by unfolding) to the expected forms, with a local function and with a universe-polymorphic
  constant instantiated by `inst-lvls`, carried through soundness (`ctl_typedHasType`,
  `ctl_typedHasType_poly`); the theory without typed rules derives no typing judgment; a literal
  has no typing derivation in the core fragment; literals carried through soundness in an
  environment that satisfies `PreludeLiterals` (`lit_typedHasType`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTyping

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

/-! ## 1. The typed text and its decoded rules -/

/-- The notations of `LeanKernel.tcalc` that the typed text uses, verbatim from its notation
block. -/
def typingNotationText : String :=
"(notation nm-Nat            (nm-str nm-anon \"Nat\"))
(notation nm-Char-ofNat     (nm-str (nm-str nm-anon \"Char\") \"ofNat\"))
(notation nm-String         (nm-str nm-anon \"String\"))
(notation nm-String-ofList  (nm-str (nm-str nm-anon \"String\") \"ofList\"))
(notation e-Nat             (Const nm-Nat nil))
(notation e-String          (Const nm-String nil))
"

/-- Part 4d of `LeanKernel.tcalc` with every algorithmic premise replaced by a premise of the
typed conversion of §4g, and the projection typing of 4f restated in the same way (not yet
installed in the kernel file). -/
def typingKernelText : String :=
";; 4d (typed). Carneiro's core typing rules, one per syntactic form plus conversion. Every
;;     algorithmic premise of 4d is a premise of the declarative typed conversion of 4g:
;;     (defeq A B) becomes (conv A B (Sort u)), (whnf T (Pi ...)) becomes (conv T (Pi ...) (Sort u)),
;;     and (ensure-sort A u) becomes (check-ty A (Sort u)). The algorithm of 4d remains the
;;     strategy that finds these conv derivations.

(infer ty/sort
  (lvl-ok $u)
  -------------------------------------
  (infer (Sort $u) (Sort (l-succ $u))))

(infer ty/var
  (var-type $x $A)
  ----------------
  (infer $x $A))

(infer ty/const
  (const-sig $c (sig $ps $T $csaf))
  (cur-safety unit $saf)
  (safety-ok $csaf $saf)
  (same-len $us $ps tt)
  (lvls-ok $us)
  (inst-lvls $ps $us $T $T')
  ---------------------------------
  (infer (Const $c $us) $T'))

(infer ty/app
  (infer $f $ft)
  (conv $ft (Pi $A (x. ($B x))) (Sort $u))
  (check-ty $a $A)
  ----------------------------------------
  (infer (App $f $a) ($B $a)))

(infer ty/lam
  (check-ty $A (Sort $u))
  (fresh $x (with (Local $x (cdecl $A)) (infer ($b $x) ($B $x))))
  ---------------------------------------------------------------
  (infer (Lam $A (x. ($b x))) (Pi $A (x. ($B x)))))

(infer ty/pi
  (check-ty $A (Sort $u))
  (fresh $x (with (Local $x (cdecl $A)) (check-ty ($B $x) (Sort $v))))
  (lvl-norm (l-imax $u $v) $w)
  --------------------------------------------------------------------
  (infer (Pi $A (x. ($B x))) (Sort $w)))

(infer ty/let
  (check-ty $A (Sort $u))
  (check-ty $v $A)
  (fresh $x (with (Local $x (ldecl $A $v)) (infer ($b $x) ($B $x))))
  (apply1 (x. ($B x)) $v $R)
  ------------------------------------------------------------------
  (infer (Let $A $v (x. ($b x))) $R))

(infer ty/nat
  (env-tag nm-Nat $_)
  -------------------------
  (infer (NatLit $_) e-Nat))

(infer ty/str
  (env-tag nm-String $_)
  (env-tag nm-Char-ofNat $_)
  (env-tag nm-String-ofList $_)
  -----------------------------
  (infer (StrLit $_) e-String))

(infer ty/proj
  (infer $s $st)
  (proj-type-ty $I $i $s $st $T)
  ------------------------------
  (infer (Proj $I $i $s) $T))

(infer ty/conv
  (infer $e $A)
  (conv $A $B (Sort $u))
  ----------------------
  (check-ty $e $B))

;; 4f (typed). Single-constructor structure projection typing. Each whnf of 4f becomes a conv
;;     premise; the structure's sort comes from the conversion of its type, and is-prop becomes
;;     (check-ty T (Sort l-zero)). Maybe-Prop restriction: when the structure sort is not
;;     strictly nonzero, the projected field and every earlier dependent field must be a Prop.
(infer ptype-ty/go
  (conv $st $wt (Sort $su))
  (e-spine $wt nil (Const $I $us) $args)
  (env-ind $I (ind-entry (ihdr $I $ilps $_) (ind-counts $np $ni $_) (imeta $_ (cons $cnm nil) $_)))
  (same-len $us $ilps tt)
  (Nat.add $np $ni $tot) (list-len $args $tot)
  (lvl-is-nz $su $nz) (bool-not $nz $maybeProp)
  (list-take $np $args (some $params))
  (env-ctor $cnm (ctor-entry (ihdr $cnm $clps $cty) $I (cinfo 0 (pair $np $nf) $_)))
  (Nat.succ $idx $idx1) (Nat.ble $idx1 $nf tt)
  (inst-lvls $clps $us $cty $cty')
  (inst-pi-params-ty $cty' $params $fty)
  (proj-walk-ty $I $s $maybeProp 0 $idx $fty $out)
  ---
  (proj-type-ty $I $idx $s $st $out))

(infer ipip-ty/nil  --- (inst-pi-params-ty $ty nil $ty))
(infer ipip-ty/cons (conv $ty (Pi $d (x. ($cod x))) (Sort $l)) (inst-pi-params-ty ($cod $p) $ps $r)
                    --- (inst-pi-params-ty $ty (cons $p $ps) $r))

(infer pwalk-ty/hit-type
  (conv $ty (Pi $dom (x. ($cod x))) (Sort $l))
  --- (proj-walk-ty $_ $_ ff $i $i $ty $dom))
(infer pwalk-ty/hit-prop
  (conv $ty (Pi $dom (x. ($cod x))) (Sort $l)) (check-ty $dom (Sort l-zero))
  --- (proj-walk-ty $_ $_ tt $i $i $ty $dom))
(infer pwalk-ty/step-type
  (check (/= $cur $tgt))
  (conv $ty (Pi $dom (x. ($cod x))) (Sort $l))
  (Nat.succ $cur $cur1)
  (proj-walk-ty $I $s ff $cur1 $tgt ($cod (Proj $I $cur $s)) $out)
  --- (proj-walk-ty $I $s ff $cur $tgt $ty $out))
(infer pwalk-ty/step-prop-ndep
  (check (/= $cur $tgt))
  (conv $ty (Pi $dom (x. ($cod x))) (Sort $l))
  (lam-is-const (x. ($cod x)) (some $next))
  (Nat.succ $cur $cur1)
  (proj-walk-ty $I $s tt $cur1 $tgt $next $out)
  --- (proj-walk-ty $I $s tt $cur $tgt $ty $out))
(infer pwalk-ty/step-prop-dep
  (check (/= $cur $tgt))
  (conv $ty (Pi $dom (x. ($cod x))) (Sort $l))
  (lam-is-const (x. ($cod x)) none)
  (check-ty $dom (Sort l-zero))
  (Nat.succ $cur $cur1)
  (proj-walk-ty $I $s tt $cur1 $tgt ($cod (Proj $I $cur $s)) $out)
  --- (proj-walk-ty $I $s tt $cur $tgt $ty $out))
"

def tySort : PaperRule :=
  { kind := .infer, name := "ty/sort", localNames := ["$u"],
    prems := [.atom "lvl-ok" [(.loc 0)]],
    concls := [(.app "infer" [(.app "Sort" [(.loc 0)]), (.app "Sort" [(.app "l-succ" [(.loc 0)])])])] }

def tyVar : PaperRule :=
  { kind := .infer, name := "ty/var", localNames := ["$x", "$A"],
    prems := [.atom "var-type" [(.loc 0), (.loc 1)]],
    concls := [(.app "infer" [(.loc 0), (.loc 1)])] }

def tyConst : PaperRule :=
  { kind := .infer, name := "ty/const", localNames := ["$c", "$ps", "$T", "$csaf", "$saf", "$us", "$T'"],
    prems := [.atom "const-sig" [(.loc 0), (.app "sig" [(.loc 1), (.loc 2), (.loc 3)])],
      .atom "cur-safety" [(.app "unit" []), (.loc 4)], .atom "safety-ok" [(.loc 3), (.loc 4)],
      .atom "same-len" [(.loc 5), (.loc 1), (.app "tt" [])], .atom "lvls-ok" [(.loc 5)],
      .atom "inst-lvls" [(.loc 1), (.loc 5), (.loc 2), (.loc 6)]],
    concls := [(.app "infer" [(.app "Const" [(.loc 0), (.loc 5)]), (.loc 6)])] }

def tyApp : PaperRule :=
  { kind := .infer, name := "ty/app", localNames := ["$f", "$ft", "$A", "$B", "$u", "$a"],
    prems := [.atom "infer" [(.loc 0), (.loc 1)],
      .atom "conv" [(.loc 1), (.app "Pi" [(.loc 2), (.lam (.app "@apply" [(.loc 3), (.bvar 0)]))]),
        (.app "Sort" [(.loc 4)])],
      .atom "check-ty" [(.loc 5), (.loc 2)]],
    concls := [(.app "infer" [(.app "App" [(.loc 0), (.loc 5)]), (.app "@apply" [(.loc 3), (.loc 5)])])] }

def tyLam : PaperRule :=
  { kind := .infer, name := "ty/lam", localNames := ["$A", "$u", "", "$b", "$B"],
    prems := [.atom "check-ty" [(.loc 0), (.app "Sort" [(.loc 1)])],
      .fresh 2 [.withAssump "Local" [(.loc 2), (.app "cdecl" [(.loc 0)])]
        [.atom "infer" [(.app "@apply" [(.loc 3), (.loc 2)]), (.app "@apply" [(.loc 4), (.loc 2)])]]]],
    concls := [(.app "infer" [(.app "Lam" [(.loc 0), (.lam (.app "@apply" [(.loc 3), (.bvar 0)]))]),
      (.app "Pi" [(.loc 0), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))])])] }

def tyPi : PaperRule :=
  { kind := .infer, name := "ty/pi", localNames := ["$A", "$u", "", "$B", "$v", "$w"],
    prems := [.atom "check-ty" [(.loc 0), (.app "Sort" [(.loc 1)])],
      .fresh 2 [.withAssump "Local" [(.loc 2), (.app "cdecl" [(.loc 0)])]
        [.atom "check-ty" [(.app "@apply" [(.loc 3), (.loc 2)]), (.app "Sort" [(.loc 4)])]]],
      .atom "lvl-norm" [(.app "l-imax" [(.loc 1), (.loc 4)]), (.loc 5)]],
    concls := [(.app "infer" [(.app "Pi" [(.loc 0), (.lam (.app "@apply" [(.loc 3), (.bvar 0)]))]),
      (.app "Sort" [(.loc 5)])])] }

def tyLet : PaperRule :=
  { kind := .infer, name := "ty/let", localNames := ["$A", "$u", "$v", "", "$b", "$B", "$R"],
    prems := [.atom "check-ty" [(.loc 0), (.app "Sort" [(.loc 1)])], .atom "check-ty" [(.loc 2), (.loc 0)],
      .fresh 3 [.withAssump "Local" [(.loc 3), (.app "ldecl" [(.loc 0), (.loc 2)])]
        [.atom "infer" [(.app "@apply" [(.loc 4), (.loc 3)]), (.app "@apply" [(.loc 5), (.loc 3)])]]],
      .atom "apply1" [(.lam (.app "@apply" [(.loc 5), (.bvar 0)])), (.loc 2), (.loc 6)]],
    concls := [(.app "infer" [(.app "Let" [(.loc 0), (.loc 2), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))]),
      (.loc 6)])] }

def tyNat : PaperRule :=
  { kind := .infer, name := "ty/nat", localNames := ["$_", "$_"],
    prems := [.atom "env-tag" [(.app "nm-str" [(.app "nm-anon" []), (.str "Nat")]), (.loc 0)]],
    concls := [(.app "infer" [(.app "NatLit" [(.loc 1)]),
      (.app "Const" [(.app "nm-str" [(.app "nm-anon" []), (.str "Nat")]), (.app "nil" [])])])] }

def tyStr : PaperRule :=
  { kind := .infer, name := "ty/str", localNames := ["$_", "$_", "$_", "$_"],
    prems := [.atom "env-tag" [(.app "nm-str" [(.app "nm-anon" []), (.str "String")]), (.loc 0)],
      .atom "env-tag" [(.app "nm-str" [(.app "nm-str" [(.app "nm-anon" []), (.str "Char")]),
        (.str "ofNat")]), (.loc 1)],
      .atom "env-tag" [(.app "nm-str" [(.app "nm-str" [(.app "nm-anon" []), (.str "String")]),
        (.str "ofList")]), (.loc 2)]],
    concls := [(.app "infer" [(.app "StrLit" [(.loc 3)]),
      (.app "Const" [(.app "nm-str" [(.app "nm-anon" []), (.str "String")]), (.app "nil" [])])])] }

def tyProj : PaperRule :=
  { kind := .infer, name := "ty/proj", localNames := ["$s", "$st", "$I", "$i", "$T"],
    prems := [.atom "infer" [(.loc 0), (.loc 1)],
      .atom "proj-type-ty" [(.loc 2), (.loc 3), (.loc 0), (.loc 1), (.loc 4)]],
    concls := [(.app "infer" [(.app "Proj" [(.loc 2), (.loc 3), (.loc 0)]), (.loc 4)])] }

def tyConv : PaperRule :=
  { kind := .infer, name := "ty/conv", localNames := ["$e", "$A", "$B", "$u"],
    prems := [.atom "infer" [(.loc 0), (.loc 1)],
      .atom "conv" [(.loc 1), (.loc 2), (.app "Sort" [(.loc 3)])]],
    concls := [(.app "check-ty" [(.loc 0), (.loc 2)])] }

def ptypeTyGo : PaperRule :=
  { kind := .infer, name := "ptype-ty/go",
    localNames := ["$st", "$wt", "$su", "$I", "$us", "$args", "$ilps", "$_", "$np", "$ni", "$_", "$_",
      "$cnm", "$_", "$tot", "$nz", "$maybeProp", "$params", "$clps", "$cty", "$nf", "$_", "$idx",
      "$idx1", "$cty'", "$fty", "$s", "$out"],
    prems := [.atom "conv" [(.loc 0), (.loc 1), (.app "Sort" [(.loc 2)])],
      .atom "e-spine" [(.loc 1), (.app "nil" []), (.app "Const" [(.loc 3), (.loc 4)]), (.loc 5)],
      .atom "env-ind" [(.loc 3), (.app "ind-entry" [(.app "ihdr" [(.loc 3), (.loc 6), (.loc 7)]),
        (.app "ind-counts" [(.loc 8), (.loc 9), (.loc 10)]),
        (.app "imeta" [(.loc 11), (.app "cons" [(.loc 12), (.app "nil" [])]), (.loc 13)])])],
      .atom "same-len" [(.loc 4), (.loc 6), (.app "tt" [])],
      .atom "Nat.add" [(.loc 8), (.loc 9), (.loc 14)], .atom "list-len" [(.loc 5), (.loc 14)],
      .atom "lvl-is-nz" [(.loc 2), (.loc 15)], .atom "bool-not" [(.loc 15), (.loc 16)],
      .atom "list-take" [(.loc 8), (.loc 5), (.app "some" [(.loc 17)])],
      .atom "env-ctor" [(.loc 12), (.app "ctor-entry" [(.app "ihdr" [(.loc 12), (.loc 18), (.loc 19)]),
        (.loc 3), (.app "cinfo" [(.code 0), (.app "pair" [(.loc 8), (.loc 20)]), (.loc 21)])])],
      .atom "Nat.succ" [(.loc 22), (.loc 23)], .atom "Nat.ble" [(.loc 23), (.loc 20), (.app "tt" [])],
      .atom "inst-lvls" [(.loc 18), (.loc 4), (.loc 19), (.loc 24)],
      .atom "inst-pi-params-ty" [(.loc 24), (.loc 17), (.loc 25)],
      .atom "proj-walk-ty" [(.loc 3), (.loc 26), (.loc 16), (.code 0), (.loc 22), (.loc 25), (.loc 27)]],
    concls := [(.app "proj-type-ty" [(.loc 3), (.loc 22), (.loc 26), (.loc 0), (.loc 27)])] }

def ipipTyNil : PaperRule :=
  { kind := .infer, name := "ipip-ty/nil", localNames := ["$ty"],
    prems := [],
    concls := [(.app "inst-pi-params-ty" [(.loc 0), (.app "nil" []), (.loc 0)])] }

def ipipTyCons : PaperRule :=
  { kind := .infer, name := "ipip-ty/cons", localNames := ["$ty", "$d", "$cod", "$l", "$p", "$ps", "$r"],
    prems := [.atom "conv" [(.loc 0), (.app "Pi" [(.loc 1), (.lam (.app "@apply" [(.loc 2), (.bvar 0)]))]),
        (.app "Sort" [(.loc 3)])],
      .atom "inst-pi-params-ty" [(.app "@apply" [(.loc 2), (.loc 4)]), (.loc 5), (.loc 6)]],
    concls := [(.app "inst-pi-params-ty" [(.loc 0), (.app "cons" [(.loc 4), (.loc 5)]), (.loc 6)])] }

def pwalkTyHitType : PaperRule :=
  { kind := .infer, name := "pwalk-ty/hit-type", localNames := ["$ty", "$dom", "$cod", "$l", "$_", "$_", "$i"],
    prems := [.atom "conv" [(.loc 0), (.app "Pi" [(.loc 1), (.lam (.app "@apply" [(.loc 2), (.bvar 0)]))]),
      (.app "Sort" [(.loc 3)])]],
    concls := [(.app "proj-walk-ty" [(.loc 4), (.loc 5), (.app "ff" []), (.loc 6), (.loc 6), (.loc 0),
      (.loc 1)])] }

def pwalkTyHitProp : PaperRule :=
  { kind := .infer, name := "pwalk-ty/hit-prop", localNames := ["$ty", "$dom", "$cod", "$l", "$_", "$_", "$i"],
    prems := [.atom "conv" [(.loc 0), (.app "Pi" [(.loc 1), (.lam (.app "@apply" [(.loc 2), (.bvar 0)]))]),
        (.app "Sort" [(.loc 3)])],
      .atom "check-ty" [(.loc 1), (.app "Sort" [(.app "l-zero" [])])]],
    concls := [(.app "proj-walk-ty" [(.loc 4), (.loc 5), (.app "tt" []), (.loc 6), (.loc 6), (.loc 0),
      (.loc 1)])] }

def pwalkTyStepType : PaperRule :=
  { kind := .infer, name := "pwalk-ty/step-type",
    localNames := ["$cur", "$tgt", "$ty", "$dom", "$cod", "$l", "$cur1", "$I", "$s", "$out"],
    prems := [.neq (.loc 0) (.loc 1),
      .atom "conv" [(.loc 2), (.app "Pi" [(.loc 3), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))]),
        (.app "Sort" [(.loc 5)])],
      .atom "Nat.succ" [(.loc 0), (.loc 6)],
      .atom "proj-walk-ty" [(.loc 7), (.loc 8), (.app "ff" []), (.loc 6), (.loc 1),
        (.app "@apply" [(.loc 4), (.app "Proj" [(.loc 7), (.loc 0), (.loc 8)])]), (.loc 9)]],
    concls := [(.app "proj-walk-ty" [(.loc 7), (.loc 8), (.app "ff" []), (.loc 0), (.loc 1), (.loc 2),
      (.loc 9)])] }

def pwalkTyStepPropNdep : PaperRule :=
  { kind := .infer, name := "pwalk-ty/step-prop-ndep",
    localNames := ["$cur", "$tgt", "$ty", "$dom", "$cod", "$l", "$next", "$cur1", "$I", "$s", "$out"],
    prems := [.neq (.loc 0) (.loc 1),
      .atom "conv" [(.loc 2), (.app "Pi" [(.loc 3), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))]),
        (.app "Sort" [(.loc 5)])],
      .atom "lam-is-const" [(.lam (.app "@apply" [(.loc 4), (.bvar 0)])), (.app "some" [(.loc 6)])],
      .atom "Nat.succ" [(.loc 0), (.loc 7)],
      .atom "proj-walk-ty" [(.loc 8), (.loc 9), (.app "tt" []), (.loc 7), (.loc 1), (.loc 6), (.loc 10)]],
    concls := [(.app "proj-walk-ty" [(.loc 8), (.loc 9), (.app "tt" []), (.loc 0), (.loc 1), (.loc 2),
      (.loc 10)])] }

def pwalkTyStepPropDep : PaperRule :=
  { kind := .infer, name := "pwalk-ty/step-prop-dep",
    localNames := ["$cur", "$tgt", "$ty", "$dom", "$cod", "$l", "$cur1", "$I", "$s", "$out"],
    prems := [.neq (.loc 0) (.loc 1),
      .atom "conv" [(.loc 2), (.app "Pi" [(.loc 3), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))]),
        (.app "Sort" [(.loc 5)])],
      .atom "lam-is-const" [(.lam (.app "@apply" [(.loc 4), (.bvar 0)])), (.app "none" [])],
      .atom "check-ty" [(.loc 3), (.app "Sort" [(.app "l-zero" [])])],
      .atom "Nat.succ" [(.loc 0), (.loc 6)],
      .atom "proj-walk-ty" [(.loc 7), (.loc 8), (.app "tt" []), (.loc 6), (.loc 1),
        (.app "@apply" [(.loc 4), (.app "Proj" [(.loc 7), (.loc 0), (.loc 8)])]), (.loc 9)]],
    concls := [(.app "proj-walk-ty" [(.loc 7), (.loc 8), (.app "tt" []), (.loc 0), (.loc 1), (.loc 2),
      (.loc 9)])] }

/-- The nineteen decoded rules of the typed text, in the order of the text: the eleven typing
rules and the eight rules of typed projection typing. -/
def typingRules : List PaperRule :=
  [tySort, tyVar, tyConst, tyApp, tyLam, tyPi, tyLet, tyNat, tyStr, tyProj, tyConv,
   ptypeTyGo, ipipTyNil, ipipTyCons, pwalkTyHitType, pwalkTyHitProp, pwalkTyStepType,
   pwalkTyStepPropNdep, pwalkTyStepPropDep]

/-- The typed rules whose soundness for `TypedHasType` is proved for every environment. `ty/nat`
and `ty/str` are sound under the Prelude hypothesis (`typingLitRules`); `ty/proj` (with its
helpers) is not proved. -/
def typingCoreRules : List PaperRule :=
  [tySort, tyVar, tyConst, tyApp, tyLam, tyPi, tyLet, tyConv]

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

-- Build-time check (evaluation): the kernel's reader decodes the embedded text, read under the
-- kernel's notations, to `typingRules`.
#guard match readFile (typingNotationText ++ typingKernelText) with
  | .ok es =>
      match decodeRules (.spine "cons" "nil") es with
      | some rs => es.length == 25 && rs.length == 19 && ruleListBeq rs typingRules
      | none => false
  | .error _ => false

/-- Kernel-checked counts of the decoded rules. -/
theorem typingRules_counts :
    typingRules.length = 19 ∧ typingCoreRules.length = 8 ∧
    (typingRules.filter (·.kind == .infer)).length = 19 := by
  decide

/-! The rules of 4d without an algorithmic premise decode to exactly the kernel's own rules. -/

theorem tySort_eq_kernel : lpRulesPart4[29]? = some tySort := rfl
theorem tyVar_eq_kernel : lpRulesPart4[30]? = some tyVar := rfl
theorem tyConst_eq_kernel : lpRulesPart4[31]? = some tyConst := rfl
theorem tyNat_eq_kernel : lpRulesPart4[36]? = some tyNat := rfl
theorem tyStr_eq_kernel : lpRulesPart4[37]? = some tyStr := rfl

/-! ## 2. The typed theory and its conservativity over the conversion theory -/

/-- The rule concludes a typing judgment `(infer e A)` or `(check-ty e A)`. -/
def concludesTyping (r : PaperRule) : Bool :=
  match r.concls with
  | [.app "infer" _] | [.app "check-ty" _] => true
  | _ => false

/-- The kernel's rules without the eleven typing rules of 4d. -/
def lpRulesUntyped : List PaperRule := lpRules.filter (fun r => !concludesTyping r)

theorem lpRulesUntyped_length : lpRulesUntyped.length = 830 := by decide

/-- The kernel with Part 4d replaced by the typed rules `ts` and §4g installed. -/
abbrev TypingTheory (maxNat : Nat) (store : TTerm → Prop) (ts : List PaperRule) :=
  PaperTheory (withNatHostRels maxNat store) lpFamHead (lpRulesUntyped ++ convRules ++ ts)

/-- The judgments whose derivations can pass through a typing judgment: `infer`, `check-ty`, every
judgment of the kernel one of whose rules has a premise among them, and the judgments of typed
projection typing. -/
def typingDependentHeads : List String :=
  ["infer", "check-ty", "ensure-sort", "check-def-in", "chk-ctor-list", "chk-rr-list",
   "chk-rr-flds", "chk-nested-apps", "check-type-in", "chk-all-sorts", "with-tmp-sigs",
   "chk-all-ctors", "chk-ctor-body", "ile-walk", "chk-rr-in-lps", "chk-rr-pfx",
   "check-mutual-in", "ind-peel-params", "ile-if", "chk-rec-tys", "chk-rec-rules-all",
   "check-ind-block", "ind-elim-flags", "with-ctor-sigs", "with-rec-sigs", "with-ind-sigs",
   "check-recursors", "proj-type-ty", "inst-pi-params-ty", "proj-walk-ty"]

mutual
/-- No atom of the premise has a head in `T`. -/
def premHeadsAvoid (T : List String) : PaperPrem → Bool
  | .atom p _ => !T.contains p
  | .equal .. | .neq .. | .absent _ | .empty _ => true
  | .fresh _ body => premsHeadsAvoid T body
  | .each _ _ _ body => premHeadsAvoid T body
  | .withAssump _ _ body => premsHeadsAvoid T body
  | .reset _ body => premsHeadsAvoid T body

/-- No atom of the premises has a head in `T`. -/
def premsHeadsAvoid (T : List String) : List PaperPrem → Bool
  | [] => true
  | p :: ps => premHeadsAvoid T p && premsHeadsAvoid T ps
end

/-- An `infer` rule whose conclusion has a head outside `T` has no premise with a head in `T`. -/
def closedUnder (T : List String) (r : PaperRule) : Bool :=
  r.kind != .infer ||
    match r.concls with
    | [.app h _] => h != "@apply" && (T.contains h || premsHeadsAvoid T r.prems)
    | _ => false

theorem lpRules_closedUnder : lpRules.all (closedUnder typingDependentHeads) = true := by
  simp only [lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

theorem convRules_avoid : convRules.all (fun r => premsHeadsAvoid typingDependentHeads r.prems) = true := by
  decide

/-- The rule list concludes only judgments in `typingDependentHeads`. -/
def ConcludesTyping (ts : List PaperRule) : Prop :=
  ∀ r ∈ ts, ∃ h args, r.concls = [.app h args] ∧ h ∈ typingDependentHeads

theorem typingRules_concludeTyping : ConcludesTyping typingRules := by
  intro r hr
  simp only [typingRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem typingCoreRules_sub : ∀ r ∈ typingCoreRules, r ∈ typingRules := by
  intro r h
  simp only [typingCoreRules, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [typingRules, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

theorem ConcludesTyping.sublist {ts ts' : List PaperRule} (h : ConcludesTyping ts')
    (hsub : ∀ r ∈ ts, r ∈ ts') : ConcludesTyping ts :=
  fun r hr => h r (hsub r hr)

/-- Every judgment a scoped premise asks for has a head outside `T` (cofinitely under `all`). -/
def LeavesAvoidAll (T : List String) : ScopedPrem String TTerm → Prop
  | .req j => ∀ h args, j = .app h args → h ∉ T
  | .withAssump _ _ p => LeavesAvoidAll T p
  | .reset _ p => LeavesAvoidAll T p
  | .empty _ => True
  | .all p => ∃ L : List Nat, ∀ x, x ∉ L → LeavesAvoidAll T (p x)

theorem contains_false_of {T : List String} {h : String} (hc : T.contains h = false) : h ∉ T := by
  intro hm
  have : T.contains h = true := List.contains_iff_mem.mpr hm
  rw [hc] at this; cases this

mutual
theorem premInst_leavesAll {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool}
    {T : List String} :
    ∀ {bound : Nat} {τ : HOSolution} {p : PaperPrem} {ips : List (ScopedPrem String TTerm)},
      PremInst st fh wild bound τ p ips → premHeadsAvoid T p = true → ∀ q ∈ ips, LeavesAvoidAll T q
  | _, _, _, _, .atom, hp, q, hq => by
      simp only [List.mem_singleton] at hq; subst hq
      simp only [premHeadsAvoid, Bool.not_eq_true'] at hp
      intro h args heq
      rw [(Term.app.inj heq).1] at hp
      exact contains_false_of hp
  | _, _, _, _, .equal _, _, _, hq => (List.not_mem_nil hq).elim
  | _, _, _, _, .neq _, _, _, hq => (List.not_mem_nil hq).elim
  | _, _, _, _, .absent _, _, _, hq => (List.not_mem_nil hq).elim
  | bound, _, _, _, .fresh (children := children) opened, hp, q, hq => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      refine ⟨List.range bound, fun k hk => ?_⟩
      have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_range.mpr hlt)
      exact premListInst_leavesAll (opened k hbk) hp _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  | _, _, _, _, .each _ heach, hp, q, hq => eachPremInst_leavesAll heach hp q hq
  | _, _, _, _, .withAssump hbody, hp, q, hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact premListInst_leavesAll hbody hp q' hq'
  | _, _, _, _, .reset hbody, hp, q, hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact premListInst_leavesAll hbody hp q' hq'
  | _, _, _, _, .empty, _, q, hq => by
      simp only [List.mem_singleton] at hq; subst hq; trivial

theorem eachPremInst_leavesAll {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool}
    {T : List String} :
    ∀ {bound : Nat} {τ : HOSolution} {e : Nat} {body : PaperPrem} {ms : List TTerm}
      {ips : List (ScopedPrem String TTerm)},
      EachPremInst st fh wild bound τ e body ms ips → premHeadsAvoid T body = true →
        ∀ q ∈ ips, LeavesAvoidAll T q
  | _, _, _, _, _, _, .nil, _, _, hq => (List.not_mem_nil hq).elim
  | _, _, _, _, _, _, .cons hm hms, hb, q, hq => by
      rcases List.mem_append.mp hq with h1 | h2
      · exact premInst_leavesAll hm hb q h1
      · exact eachPremInst_leavesAll hms hb q h2

theorem premListInst_leavesAll {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool}
    {T : List String} :
    ∀ {bound : Nat} {τ : HOSolution} {ps : List PaperPrem} {ips : List (ScopedPrem String TTerm)},
      PremListInst st fh wild bound τ ps ips → premsHeadsAvoid T ps = true →
        ∀ q ∈ ips, LeavesAvoidAll T q
  | _, _, _, _, .nil, _, _, hq => (List.not_mem_nil hq).elim
  | _, _, _, _, .cons hp hps, hall, q, hq => by
      simp only [premsHeadsAvoid, Bool.and_eq_true] at hall
      rcases List.mem_append.mp hq with h1 | h2
      · exact premInst_leavesAll hp hall.1 q h1
      · exact premListInst_leavesAll hps hall.2 q h2
end

theorem sprem_of_holdsAll {R : ScopedInst String TTerm → Prop} {M : TCtx → TTerm → Prop}
    {T : List String} (hM : ∀ Γ j, M Γ j → (∀ h args, j = .app h args → h ∉ T) → SDerivable R Γ j) :
    ∀ {Γ : TCtx} {p : ScopedPrem String TTerm},
      PremHoldsCtx M Γ p → LeavesAvoidAll T p → SPremDerivable R Γ p
  | _, .req _, hm, ha => .req (hM _ _ hm ha)
  | _, .withAssump _ _ _, hm, ha => .withAssump (sprem_of_holdsAll hM hm ha)
  | _, .reset _ _, hm, ha => .reset (sprem_of_holdsAll hM hm ha)
  | _, .empty _, hm, _ => .empty hm
  | _, .all _, ⟨L₁, hm⟩, ⟨L₂, ha⟩ =>
      .all (L₁ ++ L₂) fun x hx =>
        sprem_of_holdsAll hM (hm x fun h₁ => hx (List.mem_append_left _ h₁))
          (ha x fun h₂ => hx (List.mem_append_right _ h₂))

/-- A rule instance whose rule concludes `.app h cargs` (with `h ≠ "@apply"`) concludes a judgment
headed by `h`. -/
theorem inst_head_of_concl {st : TTerm → Prop} {fh : String → String} {r : PaperRule}
    {inst : ScopedInst String TTerm} (hi : InferInst st fh r inst) {h h' : String}
    {cargs args : List TTerm} (hc : r.concls = [.app h cargs]) (hne : h ≠ "@apply")
    (hj : inst.concl = .app h' args) : h' = h := by
  obtain ⟨c, τ, _, _, hcs, _, _, hce⟩ := hi
  rw [hc] at hcs
  cases hcs
  rw [hj, hoSW_app_of_ne hne] at hce
  exact (Term.app.inj hce).1

/-- **Conservativity.** A judgment whose head cannot depend on a typing judgment has the same
derivations in the typed theory as in the conversion theory. -/
theorem typing_conservative {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hts : ConcludesTyping ts) {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (TypingTheory maxNat store ts) Γ j)
    (hj : ∀ h args, j = .app h args → h ∉ typingDependentHeads) :
    SDerivable (ConvTheory maxNat store convRules) Γ j := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    (∀ h args, j = .app h args → h ∉ typingDependentHeads) →
      SDerivable (ConvTheory maxNat store convRules) Γ j
  have hall : M Γ j := sderivable_ind_ctx (M := M)
    (fun _ _ _ hm _ => .assumption hm)
    (fun Γ' inst hr _ hhold hconc => by
      cases hr with
      | storeFact hs => exact .rule (.storeFact hs) (fun _ hp => (List.not_mem_nil hp).elim)
      | @inferRule r _ hmem hi =>
          have hlift : ∀ {r : PaperRule}, premsHeadsAvoid typingDependentHeads r.prems = true →
              InferInst (withNatHostRels maxNat store) lpFamHead r inst →
              ∀ p ∈ inst.prems, SPremDerivable (ConvTheory maxNat store convRules) Γ' p := by
            intro r hav hi' p hp
            obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi'
            exact sprem_of_holdsAll (M := M) (fun _ _ hm ha => hm ha) (hhold p hp)
              (premListInst_leavesAll hpi hav p hp)
          rcases List.mem_append.mp hmem with hlc | hts'
          · rcases List.mem_append.mp hlc with hlp | hcv
            · have hlp' : r ∈ lpRules := (List.mem_filter.mp hlp).1
              have hcl := List.all_eq_true.mp lpRules_closedUnder _ hlp'
              have hav : premsHeadsAvoid typingDependentHeads r.prems = true := by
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
              exact .rule (.inferRule (List.mem_append_left _ hlp') hi) (hlift hav hi)
            · exact .rule (.inferRule (List.mem_append_right _ hcv) hi)
                (hlift (List.all_eq_true.mp convRules_avoid _ hcv) hi)
          · exfalso
            obtain ⟨h, args, hcs, hin⟩ := hts _ hts'
            have hne : h ≠ "@apply" := by
              intro he; subst he; simp [typingDependentHeads] at hin
            obtain ⟨c, τ, _, _, hcs', _, _, hce⟩ := hi
            rw [hcs] at hcs'; cases hcs'
            rw [hoSW_app_of_ne hne] at hce
            exact hconc h _ hce hin)
    hd
  exact hall hj

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

/-- A premise of a typed rule whose head cannot depend on typing is derived in the conversion
theory. -/
theorem sprem_typing_conv {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hts : ConcludesTyping ts) {Γ : TCtx} {head : String} {args : List TTerm}
    (hne : head ∉ typingDependentHeads)
    (h : SPremDerivable (TypingTheory maxNat store ts) Γ (.req (.app head args))) :
    SDerivable (ConvTheory maxNat store convRules) Γ (.app head args) :=
  typing_conservative hts (sprem_req h) (fun _ _ he => (Term.app.inj he).1 ▸ hne)

/-- A helper premise of a typed rule is derived in the kernel's own theory. -/
theorem sprem_typing_lean {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hts : ConcludesTyping ts) {Γ : TCtx} {head : String} {args : List TTerm}
    (hne : head ∉ typingDependentHeads) (hnc : head ≠ "conv")
    (h : SPremDerivable (TypingTheory maxNat store ts) Γ (.req (.app head args))) :
    SDerivable (LeanTheory maxNat store) Γ (.app head args) :=
  conv_conservative convRules_concludeConv (sprem_typing_conv hts hne h)
    (fun _ he => hnc (Term.app.inj he).1)

/-! ## 3. `apply1` -/

/-- **`apply1`** (its only rule is `apply1/go`) applies a binder body to an argument. -/
theorem apply1_sound {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {f v r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "apply1" [f, v, r])) :
    ∃ b, f = .lam b ∧ r = openLam b v := by
  obtain ⟨rl, hrM, inst, hi, hceq, _⟩ := inv_part9 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [1]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hrM; subst hrM
  dsimp only [ruleAt, lpRulesPart9] at hi
  obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hceq] at hce
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  obtain ⟨rfl, rfl, rfl⟩ := hce
  exact ⟨_, rfl, (openLam_hoSW_eta_arg τ 0 (.loc 1)).symm⟩

/-! ## 4. What a derived typing judgment means -/

/-- What a derived typing judgment `(infer e A)` or `(check-ty e A)` in the scoped context `Γ`
means: over any translation of the context's local declarations, `e` and `A` translate, are scoped
by the universe parameters `kps`, and `e` has type `A` in the extended typed judgment. -/
def TypingMeaning (pg : ProjGuardPolicy) (E : RawEnv) (eqs : RawDefEq → Prop) (kps : List KName)
    (safety : Safety) (Γ : TCtx) (e A : TTerm) : Prop :=
  ∀ (ns : List Nat) (Δ : List RawLocalDecl), LocalsTr true kps (ctxLocals Γ) ns Δ →
    ∃ e' A', trTm ns 0 e = some e' ∧ trTm ns 0 A = some A' ∧
      exprLevelsInScope kps e' = true ∧ exprLevelsInScope kps A' = true ∧
      TypedHasType true pg E eqs kps safety Δ e' A'

/-- The induction motive over derivations: typing judgments in a conversion context mean
`TypingMeaning`. -/
def TypingMotive (pg : ProjGuardPolicy) (E : RawEnv) (eqs : RawDefEq → Prop) (kps : List KName)
    (safety : Safety) (Γ : TCtx) (j : TTerm) : Prop :=
  ConvCtx E kps safety Γ →
  match j with
  | .app "infer" [e, A] => TypingMeaning pg E eqs kps safety Γ e A
  | .app "check-ty" [e, A] => TypingMeaning pg E eqs kps safety Γ e A
  | _ => True

/-- The motive restricted to the typing judgments whose subject satisfies `G`. -/
def TypingMotiveIf (G : TTerm → Prop) (pg : ProjGuardPolicy) (E : RawEnv)
    (eqs : RawDefEq → Prop) (kps : List KName) (safety : Safety) (Γ : TCtx) (j : TTerm) : Prop :=
  ConvCtx E kps safety Γ →
  match j with
  | .app "infer" [e, A] => G e → TypingMeaning pg E eqs kps safety Γ e A
  | .app "check-ty" [e, A] => G e → TypingMeaning pg E eqs kps safety Γ e A
  | _ => True

/-- A property of subjects that passes to the subjects of the typing premises of 4d: the
function and the argument of an application, and the domain, the opened body and the bound value
of an abstraction, a product and a `let`. -/
structure SubjectClosed (G : TTerm → Prop) : Prop where
  app : ∀ {f a : TTerm}, G (.app "App" [f, a]) → G f ∧ G a
  lam : ∀ {A b : TTerm}, G (.app "Lam" [A, .lam b]) → G A ∧ ∀ k, G (openLam b (freshAtom k))
  pi : ∀ {A B : TTerm}, G (.app "Pi" [A, .lam B]) → G A ∧ ∀ k, G (openLam B (freshAtom k))
  letE : ∀ {A v b : TTerm}, G (.app "Let" [A, v, .lam b]) →
    G A ∧ G v ∧ ∀ k, G (openLam b (freshAtom k))

theorem subjectClosed_true : SubjectClosed (fun _ => True) :=
  ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, fun _ => trivial⟩,
    fun _ => ⟨trivial, fun _ => trivial⟩, fun _ => ⟨trivial, trivial, fun _ => trivial⟩⟩

/-! ## 5. Soundness, rule by rule -/

section RuleCases

variable {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
  {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}

/-- The conversion premise of a typed rule means `TypedDefEq`. -/
theorem conv_prem_sound (hts : ConcludesTyping ts) (hS : StoreHeadsOnly store)
    (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (h : SPremDerivable (TypingTheory maxNat store ts) Γ (.req (.app "conv" [t, s, A]))) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A :=
  convRules_sound hS hst hpoly hΓ (sprem_typing_conv hts (by decide) h)

theorem tySort_sound (hts : ConcludesTyping ts) (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tySort inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
  rw [inv_prem_nil hnil] at hps1; rw [hps1] at hp
  have h1 := sprem_typing_lean hts (by decide) (by decide) (hp _ List.mem_cons_self)
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1
  obtain ⟨rfl, rfl⟩ := hce
  obtain ⟨ku, hku, hsu⟩ := lvl_ok_sound hS hΓ.fam hΓ.lparams h1
  intro ns Δ _
  refine ⟨.sort ku, .sort (.succ ku), by simp [trTm, hku], by simp [trTm, toKLevel?, hku],
    by simpa [exprLevelsInScope] using hsu,
    by simpa [exprLevelsInScope, Level.paramsInScope] using hsu, .sortDF hsu hsu (fun _ => rfl)⟩

theorem tyVar_sound (hts : ConcludesTyping ts) (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyVar inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
  rw [inv_prem_nil hnil] at hps1; rw [hps1] at hp
  have h1 := sprem_typing_lean hts (by decide) (by decide) (hp _ List.mem_cons_self)
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1
  obtain ⟨rfl, rfl⟩ := hce
  have hmem := var_type_sound hS hΓ.fam h1
  intro ns Δ hloc
  have hm' : (hoSWKey τ 0 (.vLocal 0), .app "cdecl" [hoSWKey τ 0 (.vLocal 1)]) ∈ ctxLocals Γ ∨
      ∃ v, (hoSWKey τ 0 (.vLocal 0), .app "ldecl" [hoSWKey τ 0 (.vLocal 1), v]) ∈ ctxLocals Γ := by
    rcases hmem with ⟨f, hf⟩ | ⟨f, v, hf⟩
    · exact .inl (mem_ctxLocals hf)
    · exact .inr ⟨v, mem_ctxLocals hf⟩
  obtain ⟨k, i, R, hx, hix, hA, hlk, hsR⟩ := hloc.lookup_ty hm'
  have ht : trTm ns 0 (hoSWKey τ 0 (.vLocal 0)) = some (.bvar i) := by
    rw [hx]; simp [trTm_freshAtom, hix]
  exact ⟨.bvar i, R, ht, hA, rfl, hsR, .bvar hlk⟩

theorem tyConst_sound (hts : ConcludesTyping ts) (hS : StoreHeadsOnly store)
    (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyConst inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hp5⟩ := inv_prem_atom hp4
  obtain ⟨ps6, hps6, hnil⟩ := inv_prem_atom hp5
  rw [inv_prem_nil hnil] at hps6; rw [hps6] at hps5; rw [hps5] at hps4
  rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp
  have h1 := sprem_typing_lean hts (by decide) (by decide) (hp _ List.mem_cons_self)
  have h2 := sprem_typing_lean hts (by decide) (by decide)
    (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := sprem_typing_lean hts (by decide) (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h4 := sprem_typing_lean hts (by decide) (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_self))
  have h5 := sprem_typing_lean hts (by decide) (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h6 := sprem_typing_lean hts (by decide) (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2 h3 h4 h5 h6
  obtain ⟨rfl, rfl⟩ := hce
  obtain ⟨kc, ci, ps, T, csaf, hkc, hci, hsg, hps, hT, hTs, hu, hpar⟩ :=
    sigSim_of_const_sig hS hst hΓ h1
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hsg
  obtain ⟨rfl, rfl, rfl⟩ := hsg
  obtain ⟨f, hf⟩ := cur_safety_sound hS h2
  have hall := constAllowed_of hu hpar (safety_ok_sound hS hΓ.fam h3) (hΓ.safety hf)
  obtain ⟨kus, hkus, hsus⟩ := lvls_ok_sound hS hΓ.fam hΓ.lparams h5
  have hlen := len_of_same_len hS hΓ.fam hkus hps h4
  intro ns Δ _
  have hcd : TypedDefEq true pg E eqs kps safety Δ (.const kc kus) (.const kc kus)
      (substLevelsRaw ci.levelParams kus ci.type) :=
    .constDF hci hall hTs hsus hsus hlen (LevelListSemEq.refl kus)
  have htc : trTm ns 0 (.app "Const" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 5)]) =
      some (.const kc kus) := by simp [trTm, hkc, hkus]
  have hsc : exprLevelsInScope kps (.const kc kus) = true := by
    simp only [exprLevelsInScope, List.all_eq_true]; exact hsus
  have hTns := trTm_nil_any (ns := ns) 0 _ _ hT
  by_cases hmono : ci.levelParams = []
  · rw [hmono] at hps hlen hcd
    have hnil := toKNameList?_eq_nil hps
    rw [hnil] at h6
    have he := inst_lvls_nil hS hΓ.fam h6
    have hk0 : kus = [] := List.eq_nil_of_length_eq_zero hlen
    subst hk0
    rw [substLevelsRaw_nil] at hcd
    rw [he]
    refine ⟨_, ci.type, htc, hTns, hsc, ?_, hcd⟩
    rw [hmono] at hTs
    exact exprLevelsInScope_mono (fun _ h => (List.not_mem_nil h).elim) hTs
  · obtain ⟨T', hT', hal, hsT'⟩ := inst_lvls_tr hS hΓ.fam hlen hsus hps hkus h6 hTns hTs
    obtain ⟨u, hu⟩ := hpoly.type (Γ := Δ) hci hall hmono hsus hlen hal hsT'
    exact ⟨_, T', htc, hT', hsc, hsT', .defeqDF hu hcd⟩

theorem tyApp_sound {G : TTerm → Prop} (hG : SubjectClosed G) (hts : ConcludesTyping ts)
    (hS : StoreHeadsOnly store)
    (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyApp inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (TypingMotiveIf G pg E eqs kps safety) Γ p)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    G e → TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  rw [hps1] at hp hhold
  have ih1 := hhold _ List.mem_cons_self
  have hconv := conv_prem_sound hts hS hst hpoly hΓ
    (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ih3 := hhold _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [PremHoldsCtx, TypingMotiveIf, List.map_cons, List.map_nil] at ih1 ih3
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih3 hconv
  obtain ⟨rfl, rfl⟩ := hce
  intro hGe ns Δ hloc
  obtain ⟨hGf, hGa⟩ := hG.app hGe
  obtain ⟨F, FT, hF, hFT, hsF, _, hdF⟩ := ih1 hΓ hGf _ _ hloc
  obtain ⟨FT', P, S, hFT', hP, hS', _, hsP, _, hdc⟩ := hconv _ _ hloc
  rw [hFT] at hFT'; cases hFT'
  obtain ⟨a, A3, ha, hA3, hsa, _, hda⟩ := ih3 hΓ hGa _ _ hloc
  obtain ⟨ku, _, rfl⟩ := trTm_sort hS'
  simp only [trTm] at hP
  cases hA2 : trTm ns 0 (hoSW τ 0 (.loc 2)) with
  | none => simp [hA2] at hP
  | some RA =>
      cases hB : trTm ns (0 + 1) (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0])) with
      | none => simp [hA2, hB] at hP
      | some RB =>
          simp only [hA2, hB, bind, Option.bind, pure, Option.some.injEq] at hP
          subst hP
          rw [hA2] at hA3; cases hA3
          simp only [exprLevelsInScope, Bool.and_eq_true] at hsP
          have hsub := trTm_subst_open ha (solWf_closed hwf (i := 5) (by decide)) hB
          rw [openLam_hoSW_eta_arg] at hsub
          have hfun := TypedDefEq.defeqDF hdc hdF
          refine ⟨.app F a, RB.inst1 a 0, by simp [trTm, hF, ha], hsub,
            by simp [exprLevelsInScope, hsF, hsa], exprLevelsInScope_inst1 hsa RB 0 hsP.2,
            .appDF hfun hda⟩

theorem tyLam_sound {G : TTerm → Prop} (hG : SubjectClosed G) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyLam inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (TypingMotiveIf G pg E eqs kps safety) Γ p)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    G e → TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with hp1
    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
  simp only [PremHoldsCtx, TypingMotiveIf, List.map_cons, List.map_nil] at ih1
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1
  obtain ⟨rfl, rfl⟩ := hce
  intro hGe ns Δ hloc
  obtain ⟨hGA, hGb⟩ := hG.lam hGe
  obtain ⟨RA, S, hA, hS', hsA, _, hdA⟩ := ih1 hΓ hGA _ _ hloc
  obtain ⟨ku, _, rfl⟩ := trTm_sort hS'
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
  have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
  have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
  have hb := hL k hbk hkL'
  simp only [TypingMotiveIf, List.map_cons, List.map_nil, lpFamHead_local] at hb
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
  rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 2),
    ← openLam_hoSW_eta_updLoc τ (by decide : (3 : Nat) ≠ 2),
    ← openLam_hoSW_eta_updLoc τ (by decide : (4 : Nat) ≠ 2)] at hb
  have hΓ' := hΓ.push_local (freshAtom k) (.app "cdecl" [hoSW τ 0 (.loc 0)])
  have hloc' : LocalsTr true kps (ctxLocals (("Local", .app "local-decl"
      [freshAtom k, .app "cdecl" [hoSW τ 0 (.loc 0)]]) :: Γ)) (k :: ns) (.cdecl RA :: Δ) := by
    rw [ctxLocals_cons_local]; exact .cdecl hloc hkns hA hsA
  obtain ⟨Rb, RB, hb1, hB, hsb, hsB, hdb⟩ := hb hΓ' (hGb k) _ _ hloc'
  have e1 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 3) (by decide) hbk) hkns).mp hb1
  have e3 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 4) (by decide) hbk) hkns).mp hB
  refine ⟨.lam an RA Rb biD, .forallE an RA RB biD, ?_, ?_, ?_, ?_, .lamDF hdA hdb⟩
  · simp [trTm, hA, e1]
  · simp [trTm, hA, e3]
  · simp [exprLevelsInScope, hsA, hsb]
  · simp [exprLevelsInScope, hsA, hsB]

theorem tyPi_sound {G : TTerm → Prop} (hG : SubjectClosed G) (hts : ConcludesTyping ts)
    (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyPi inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (TypingMotiveIf G pg E eqs kps safety) Γ p)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    G e → TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
  obtain ⟨⟨L, hL⟩, ps', hrest, hmem⟩ := inv_prem_fresh_with hp1
    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hrest
  rw [inv_prem_nil hnil] at hps3
  have hlvl := sprem_typing_lean hts (by decide) (by decide)
    (hp _ (hps1 ▸ List.mem_cons_of_mem _ (hmem _ (hps3 ▸ List.mem_cons_self))))
  simp only [PremHoldsCtx, TypingMotiveIf, List.map_cons, List.map_nil] at ih1
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 hlvl
  obtain ⟨rfl, rfl⟩ := hce
  intro hGe ns Δ hloc
  obtain ⟨hGA, hGb⟩ := hG.pi hGe
  obtain ⟨RA, S, hA, hS', hsA, hsS, hdA⟩ := ih1 hΓ hGA _ _ hloc
  obtain ⟨ku, hku, rfl⟩ := trTm_sort hS'
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
  have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
  have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
  have hb := hL k hbk hkL'
  simp only [TypingMotiveIf, List.map_cons, List.map_nil, lpFamHead_local] at hb
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
  rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 2),
    hoSW_updLoc_ne (by decide : (4 : Nat) ≠ 2),
    ← openLam_hoSW_eta_updLoc τ (by decide : (3 : Nat) ≠ 2)] at hb
  have hΓ' := hΓ.push_local (freshAtom k) (.app "cdecl" [hoSW τ 0 (.loc 0)])
  have hloc' : LocalsTr true kps (ctxLocals (("Local", .app "local-decl"
      [freshAtom k, .app "cdecl" [hoSW τ 0 (.loc 0)]]) :: Γ)) (k :: ns) (.cdecl RA :: Δ) := by
    rw [ctxLocals_cons_local]; exact .cdecl hloc hkns hA hsA
  obtain ⟨RB, S2, hB, hS2, hsB, hsS2, hdB⟩ := hb hΓ' (hGb k) _ _ hloc'
  obtain ⟨kv, hkv, rfl⟩ := trTm_sort hS2
  have e1 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 3) (by decide) hbk) hkns).mp hB
  simp only [exprLevelsInScope] at hsS hsS2
  have hsimax : Level.paramsInScope kps (.imax ku kv) = true := by
    simp [Level.paramsInScope, hsS, hsS2]
  obtain ⟨kw, hkw, hsem, _⟩ := lvl_norm_sound hS hΓ.fam (ku := .imax ku kv)
    (by simp [toKLevel?, hku, hkv]) hlvl
  obtain ⟨kw', hkw', hsw⟩ := lvl_norm_scope hS hΓ.fam hlvl
    (lvlOk_imax_iff.mpr ⟨⟨ku, hku, hsS⟩, ⟨kv, hkv, hsS2⟩⟩)
  rw [hkw] at hkw'; cases hkw'
  have hpi : TypedDefEq true pg E eqs kps safety Δ (.forallE an RA RB biD) (.forallE an RA RB biD)
      (.sort (.imax ku kv)) := .forallEDF hdA hdB
  have hsortc : TypedDefEq true pg E eqs kps safety Δ (.sort (.imax ku kv)) (.sort kw)
      (.sort (.succ (.imax ku kv))) := .sortDF hsimax hsw (fun ρ => (hsem ρ).symm)
  refine ⟨.forallE an RA RB biD, .sort kw, ?_, ?_, ?_, hsw, .defeqDF hsortc hpi⟩
  · simp [trTm, hA, e1]
  · simp [trTm, hkw]
  · simp [exprLevelsInScope, hsA, hsB]

theorem tyLet_sound {G : TTerm → Prop} (hG : SubjectClosed G) (hts : ConcludesTyping ts)
    (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyLet inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (TypingMotiveIf G pg E eqs kps safety) Γ p)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    G e → TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_self))
  obtain ⟨⟨L, hL⟩, ps', hrest, hmem⟩ := inv_prem_fresh_with hp2
    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_of_mem _ hq)))
  obtain ⟨ps4, hps4, hnil⟩ := inv_prem_atom hrest
  rw [inv_prem_nil hnil] at hps4
  have hap := sprem_typing_lean hts (by decide) (by decide)
    (hp _ (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_of_mem _
      (hmem _ (hps4 ▸ List.mem_cons_self)))))
  simp only [PremHoldsCtx, TypingMotiveIf, List.map_cons, List.map_nil] at ih1 ih2
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hap
  obtain ⟨rfl, rfl⟩ := hce
  obtain ⟨bB, hbB, hR⟩ := apply1_sound hS hΓ.fam hap
  cases hbB
  rw [openLam_hoSW_eta_arg] at hR
  rw [hR]
  intro hGe ns Δ hloc
  obtain ⟨hGA, hGv, hGb⟩ := hG.letE hGe
  obtain ⟨RA, S, hA, hS', hsA, _, hdA⟩ := ih1 hΓ hGA _ _ hloc
  obtain ⟨ku, _, rfl⟩ := trTm_sort hS'
  obtain ⟨V, RA2, hv, hA2, hsv, _, hdv⟩ := ih2 hΓ hGv _ _ hloc
  rw [hA] at hA2; cases hA2
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
  have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
  have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
  have hb := hL k hbk hkL'
  simp only [TypingMotiveIf, List.map_cons, List.map_nil, lpFamHead_local] at hb
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
  rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3),
    hoSW_updLoc_ne (by decide : (2 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (4 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (5 : Nat) ≠ 3)] at hb
  have hΓ' := hΓ.push_local (freshAtom k) (.app "ldecl" [hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 2)])
  have hloc' : LocalsTr true kps (ctxLocals (("Local", .app "local-decl"
      [freshAtom k, .app "ldecl" [hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 2)]]) :: Γ)) (k :: ns)
      (.ldecl RA V :: Δ) := by
    rw [ctxLocals_cons_local]; exact .ldecl rfl hloc hkns hA hv hsA hsv
  obtain ⟨Rb, RB, hb1, hB, hsb, hsB, hdb⟩ := hb hΓ' (hGb k) _ _ hloc'
  have e1 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 4) (by decide) hbk) hkns).mp hb1
  have e3 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 5) (by decide) hbk) hkns).mp hB
  have hT := trTm_subst_open hv (solWf_closed hwf (i := 2) (by decide)) e3
  rw [openLam_hoSW_eta_arg] at hT
  refine ⟨.letE an RA V Rb false, RB.inst1 V 0, ?_, hT, ?_,
    exprLevelsInScope_inst1 hsv RB 0 hsB, .letDF rfl hdA hdv hdb⟩
  · simp [trTm, hA, hv, e1]
  · simp [exprLevelsInScope, hsA, hsv, hsb]

theorem tyConv_sound {G : TTerm → Prop} (hts : ConcludesTyping ts) (hS : StoreHeadsOnly store)
    (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyConv inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (TypingMotiveIf G pg E eqs kps safety) Γ p)
    {e A : TTerm} (hc : inst.concl = .app "check-ty" [e, A]) :
    G e → TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1; rw [hps1] at hp hhold
  have ih1 := hhold _ List.mem_cons_self
  have hconv := conv_prem_sound hts hS hst hpoly hΓ
    (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [PremHoldsCtx, TypingMotiveIf, List.map_cons, List.map_nil] at ih1
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 hconv
  obtain ⟨rfl, rfl⟩ := hce
  intro hGe ns Δ hloc
  obtain ⟨E', A', he, hA, hse, _, hd1⟩ := ih1 hΓ hGe _ _ hloc
  obtain ⟨A2, B', S, hA2, hB, hS', _, hsB, _, hd2⟩ := hconv _ _ hloc
  rw [hA] at hA2; cases hA2
  obtain ⟨ku, _, rfl⟩ := trTm_sort hS'
  exact ⟨E', B', he, hB, hse, hsB, .defeqDF hd2 hd1⟩

end RuleCases

/-! ## 6. Soundness of the typed rules -/

/-- The rule that concludes a derived typing judgment is a typed rule: the kernel's own rules no
longer conclude typing judgments, and §4g concludes only conversions. -/
theorem typing_rule_of_concl {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hS : StoreHeadsOnly store) {inst : ScopedInst String TTerm}
    (hr : TypingTheory maxNat store ts inst) {h : String} {args : List TTerm}
    (hh : h = "infer" ∨ h = "check-ty") (hc : inst.concl = .app h args) :
    ∃ r ∈ ts, InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  have hns : h ∉ lpStoreHeads := by rcases hh with rfl | rfl <;> decide
  have hnn : NatOp.ofName? h = none := by rcases hh with rfl | rfl <;> decide
  cases hr with
  | storeFact hs =>
      dsimp only at hc; rw [hc] at hs
      rcases hs with h' | h'
      · exact (not_store_of_head hS hns h').elim
      · exact (not_natHostRel_of_head hnn h').elim
  | @inferRule r _ hmem hi =>
      rcases List.mem_append.mp hmem with hlc | hts'
      · exfalso
        rcases List.mem_append.mp hlc with hlp | hcv
        · obtain ⟨hlp', hnt⟩ := List.mem_filter.mp hlp
          have hcl := List.all_eq_true.mp lpRules_closedUnder _ hlp'
          obtain ⟨c, τ, bound, hk, hcs, _, _, hce⟩ := hi
          unfold closedUnder at hcl
          rw [hk, hcs] at hcl
          cases c with
          | app ch cargs =>
              simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne,
                ne_eq] at hcl
              rw [hc, hoSW_app_of_ne hcl.1] at hce
              have hch : h = ch := (Term.app.inj hce).1
              subst hch
              rcases hh with rfl | rfl <;> simp [concludesTyping, hcs] at hnt
          | _ => simp at hcl
        · obtain ⟨args', hargs⟩ := convRules_concludeConv _ hcv
          have := inst_head_of_concl hi hargs (by decide) hc
          rcases hh with rfl | rfl <;> simp at this
      · exact ⟨r, hts', hi⟩

/-- A typed rule is sound for the subjects that satisfy `G`: an instance whose premises are
derived, and mean what they should, concludes a typing judgment that means `TypingMeaning` when
its subject satisfies `G`. -/
def RuleSoundIf (G : TTerm → Prop) (maxNat : Nat) (store : TTerm → Prop) (ts : List PaperRule)
    (pg : ProjGuardPolicy) (E : RawEnv) (eqs : RawDefEq → Prop) (kps : List KName)
    (safety : Safety) (r : PaperRule) : Prop :=
  ∀ {Γ : TCtx} {inst : ScopedInst String TTerm},
    InferInst (withNatHostRels maxNat store) lpFamHead r inst →
    (∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p) →
    (∀ p ∈ inst.prems, PremHoldsCtx (TypingMotiveIf G pg E eqs kps safety) Γ p) →
    ConvCtx E kps safety Γ →
    ∀ {h : String} {e A : TTerm}, (h = "infer" ∨ h = "check-ty") →
      inst.concl = .app h [e, A] → G e → TypingMeaning pg E eqs kps safety Γ e A

/-- A rule concluding `infer` is sound once its `infer` conclusions are. -/
theorem RuleSoundIf.of_infer {G : TTerm → Prop} {maxNat : Nat} {store : TTerm → Prop}
    {ts : List PaperRule} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {r : PaperRule} {cargs : List TTerm}
    (hr : r.concls = [.app "infer" cargs])
    (h : ∀ {Γ : TCtx} {inst : ScopedInst String TTerm},
      InferInst (withNatHostRels maxNat store) lpFamHead r inst →
      (∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p) →
      (∀ p ∈ inst.prems, PremHoldsCtx (TypingMotiveIf G pg E eqs kps safety) Γ p) →
      ConvCtx E kps safety Γ → ∀ {e A : TTerm}, inst.concl = .app "infer" [e, A] →
      G e → TypingMeaning pg E eqs kps safety Γ e A) :
    RuleSoundIf G maxNat store ts pg E eqs kps safety r := by
  intro Γ inst hi hp hhold hΓ h' e A hh hc
  rcases hh with rfl | rfl
  · exact h hi hp hhold hΓ hc
  · exact absurd (inst_head_of_concl hi hr (by decide) hc) (by decide)

/-- A rule concluding `check-ty` is sound once its `check-ty` conclusions are. -/
theorem RuleSoundIf.of_check {G : TTerm → Prop} {maxNat : Nat} {store : TTerm → Prop}
    {ts : List PaperRule} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {r : PaperRule} {cargs : List TTerm}
    (hr : r.concls = [.app "check-ty" cargs])
    (h : ∀ {Γ : TCtx} {inst : ScopedInst String TTerm},
      InferInst (withNatHostRels maxNat store) lpFamHead r inst →
      (∀ p ∈ inst.prems, SPremDerivable (TypingTheory maxNat store ts) Γ p) →
      (∀ p ∈ inst.prems, PremHoldsCtx (TypingMotiveIf G pg E eqs kps safety) Γ p) →
      ConvCtx E kps safety Γ → ∀ {e A : TTerm}, inst.concl = .app "check-ty" [e, A] →
      G e → TypingMeaning pg E eqs kps safety Γ e A) :
    RuleSoundIf G maxNat store ts pg E eqs kps safety r := by
  intro Γ inst hi hp hhold hΓ h' e A hh hc
  rcases hh with rfl | rfl
  · exact absurd (inst_head_of_concl hi hr (by decide) hc) (by decide)
  · exact h hi hp hhold hΓ hc

/-- **Soundness of sound rules.** If every rule of `ts` is sound for the subjects that satisfy
`G`, every typing judgment derived in the kernel with Part 4d replaced by `ts` and §4g installed,
whose subject satisfies `G`, means `TypedHasType`. -/
theorem typing_sound_if {G : TTerm → Prop} {maxNat : Nat} {store : TTerm → Prop}
    {ts : List PaperRule} (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hrules : ∀ r ∈ ts, RuleSoundIf G maxNat store ts pg E eqs kps safety r)
    {Γ : TCtx} {j : TTerm} (hd : SDerivable (TypingTheory maxNat store ts) Γ j) :
    TypingMotiveIf G pg E eqs kps safety Γ j :=
  sderivable_ind_ctx (M := TypingMotiveIf G pg E eqs kps safety)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hinf : h = "infer"
          · subst hinf; exact (not_mem_ctx_of_head hΓ'.fam (by decide) hm).elim
          · by_cases hchk : h = "check-ty"
            · subst hchk; exact (not_mem_ctx_of_head hΓ'.fam (by decide) hm).elim
            · simp [hinf, hchk]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hinf : h = "infer"
          · subst hinf
            match args with
            | [e, A] =>
                show G e → TypingMeaning pg E eqs kps safety Γ' e A
                obtain ⟨r, hrm, hi⟩ := typing_rule_of_concl hS hr (.inl rfl) hcj
                exact hrules r hrm hi hp hhold hΓ' (.inl rfl) hcj
            | [] | [_] | _ :: _ :: _ :: _ => trivial
          · by_cases hchk : h = "check-ty"
            · subst hchk
              match args with
              | [e, A] =>
                  show G e → TypingMeaning pg E eqs kps safety Γ' e A
                  obtain ⟨r, hrm, hi⟩ := typing_rule_of_concl hS hr (.inr rfl) hcj
                  exact hrules r hrm hi hp hhold hΓ' (.inr rfl) hcj
              | [] | [_] | _ :: _ :: _ :: _ => trivial
            · simp [hinf, hchk]
      | _ => trivial)
    hd

/-- The unrestricted motive is the restricted one for the trivial guard. -/
theorem typingMotive_of_if {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {Γ : TCtx} {j : TTerm}
    (h : TypingMotiveIf (fun _ => True) pg E eqs kps safety Γ j) :
    TypingMotive pg E eqs kps safety Γ j := by
  intro hΓ
  have h' := h hΓ
  cases j with
  | app hd args =>
      by_cases hinf : hd = "infer"
      · subst hinf
        match args, h' with
        | [e, A], h' => exact h' trivial
        | [], _ | [_], _ | _ :: _ :: _ :: _, _ => trivial
      · by_cases hchk : hd = "check-ty"
        · subst hchk
          match args, h' with
          | [e, A], h' => exact h' trivial
          | [], _ | [_], _ | _ :: _ :: _ :: _, _ => trivial
        · simp [hinf, hchk]
  | _ => trivial

/-- The eight typed rules of `typingCoreRules` are sound for every subject property that passes
to premises. -/
theorem coreRules_soundIf {G : TTerm → Prop} (hG : SubjectClosed G) {maxNat : Nat}
    {store : TTerm → Prop} {ts : List PaperRule} (hts : ConcludesTyping ts)
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} (hst : StoreSim store E)
    (hpoly : PolyInstConv true pg E eqs kps safety) :
    ∀ r ∈ typingCoreRules, RuleSoundIf G maxNat store ts pg E eqs kps safety r := by
  intro r hr
  simp only [typingCoreRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RuleSoundIf.of_infer rfl fun hi hp _ hΓ _ _ hc _ => tySort_sound hts hS hΓ hi hp hc
  · exact RuleSoundIf.of_infer rfl fun hi hp _ hΓ _ _ hc _ => tyVar_sound hts hS hΓ hi hp hc
  · exact RuleSoundIf.of_infer rfl fun hi hp _ hΓ _ _ hc _ =>
      tyConst_sound hts hS hst hpoly hΓ hi hp hc
  · exact RuleSoundIf.of_infer rfl fun hi hp hhold hΓ _ _ hc =>
      tyApp_sound hG hts hS hst hpoly hΓ hi hp hhold hc
  · exact RuleSoundIf.of_infer rfl fun hi _ hhold hΓ _ _ hc => tyLam_sound hG hΓ hi hhold hc
  · exact RuleSoundIf.of_infer rfl fun hi hp hhold hΓ _ _ hc =>
      tyPi_sound hG hts hS hΓ hi hp hhold hc
  · exact RuleSoundIf.of_infer rfl fun hi hp hhold hΓ _ _ hc =>
      tyLet_sound hG hts hS hΓ hi hp hhold hc
  · exact RuleSoundIf.of_check rfl fun hi hp hhold hΓ _ _ hc =>
      tyConv_sound hts hS hst hpoly hΓ hi hp hhold hc

/-- **Soundness of the typed rules.** In the kernel with Part 4d replaced by typed rules `ts` drawn
from `typingCoreRules` and §4g installed, every derived typing judgment in a conversion context
means `TypedHasType`, given that the store's signatures and definitions are those of `E`
(`StoreSim`) and that level-equivalent instantiations of universe-polymorphic constants convert
(`PolyInstConv`). -/
theorem typing_sound {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hts : ∀ r ∈ ts, r ∈ typingCoreRules) (hS : StoreHeadsOnly store)
    {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety)
    {Γ : TCtx} {j : TTerm} (hd : SDerivable (TypingTheory maxNat store ts) Γ j) :
    TypingMotive pg E eqs kps safety Γ j := by
  have hct : ConcludesTyping ts :=
    typingRules_concludeTyping.sublist (fun r h => typingCoreRules_sub r (hts r h))
  exact typingMotive_of_if (typing_sound_if hS
    (fun r hr => coreRules_soundIf subjectClosed_true hct hS hst hpoly r (hts r hr)) hd)

/-- **Soundness of the typed typing rules, `infer`.** Every derived `(infer e A)` in the kernel
with the typed rules of `typingCoreRules` and §4g means `TypedHasType` (extended judgment) of the
translated terms. -/
theorem typingCoreRules_sound {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {e A : TTerm}
    (hd : SDerivable (TypingTheory maxNat store typingCoreRules) Γ (.app "infer" [e, A])) :
    TypingMeaning pg E eqs kps safety Γ e A :=
  typing_sound (fun _ h => h) hS hst hpoly hd hΓ

/-- **Soundness of the typed typing rules, `check-ty`.** -/
theorem typingCoreRules_sound_check {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} (hst : StoreSim store E)
    (hpoly : PolyInstConv true pg E eqs kps safety) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {e A : TTerm}
    (hd : SDerivable (TypingTheory maxNat store typingCoreRules) Γ (.app "check-ty" [e, A])) :
    TypingMeaning pg E eqs kps safety Γ e A :=
  typing_sound (fun _ h => h) hS hst hpoly hd hΓ

/-- **Soundness in well-formed environments.** For an environment that lean4lean reads back
(`venv.Ordered`, `EnvSim`, `EnvReadBack`: signatures without `let`, literals or projections), the
typed typing rules are sound with no hypothesis on instantiation. The terms being typed may use
`let`, literals and projections. -/
theorem typingCoreRules_sound_wf {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {venv : Lean4Lean.VEnv} (hst : StoreSim store E)
    (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : LeanKernelPolyInst.EnvReadBack E eqs safety venv)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {e A : TTerm}
    (hd : SDerivable (TypingTheory maxNat store typingCoreRules) Γ (.app "infer" [e, A])) :
    TypingMeaning pg E eqs kps safety Γ e A :=
  typingCoreRules_sound hS hst (LeanKernelPolyInst.polyInstConv_of_wellFormed henv hsim hback) hΓ hd

/-- The same for `check-ty`, in well-formed environments. -/
theorem typingCoreRules_sound_check_wf {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {venv : Lean4Lean.VEnv} (hst : StoreSim store E)
    (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : LeanKernelPolyInst.EnvReadBack E eqs safety venv)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {e A : TTerm}
    (hd : SDerivable (TypingTheory maxNat store typingCoreRules) Γ (.app "check-ty" [e, A])) :
    TypingMeaning pg E eqs kps safety Γ e A :=
  typingCoreRules_sound_check hS hst
    (LeanKernelPolyInst.polyInstConv_of_wellFormed henv hsim hback) hΓ hd

/-! ## 7. Literals

`ty/nat` and `ty/str` type a literal once `Nat` (resp. `String`, `Char.ofNat`, `String.ofList`)
is declared, as Lean's kernel does: the kernel trusts that the environment's `Nat`, `Char` and
`String` are the Prelude's. `PreludeLiterals` states that trust as a hypothesis on the environment,
made of lookups: the entries the rules `natLitDF` and `strLitDF` use. Under it both kernel rules
are sound for the literals whose payload the translation decodes (`litsOk`). -/

/-- `c` is declared in `E`, usable under `safety`, with universe parameters `lps` and type `T`. -/
def DeclaredAs (E : RawEnv) (safety : Safety) (c : KName) (lps : List KName) (T : RawExpr) :
    Prop :=
  ∃ ci, E.lookup c = some ci ∧ constAllowed safety ci ∧ ci.levelParams = lps ∧ ci.type = T

/-- The Prelude's `Nat`, the inductive type `natLitDF` asks for. -/
def natPreludeInfo : RawConstInfo :=
  .inductInfo KName.natName [] (.sort (.succ .zero)) 0 0 0 [KName.natName]
    [KName.natZeroName, KName.natSuccName] true false false

/-- `List Char`, the type of a string literal's characters. -/
def listCharTy : RawExpr := .app (.const KName.listName [.zero]) (.const KName.charName [])

/-- **The environment's literal types are the Prelude's.** `Nat` is the Prelude's inductive
type, and the constants a literal expands to are declared with their Prelude signatures (binder
names and binder information are free): `Nat.zero`, `Nat.succ`, `Char`, `Char.ofNat`,
`List.nil`, `List.cons` and `String.ofList`; `String` is declared. Lean's kernel assumes this
without checking; each field is a lookup in `E`. -/
structure PreludeLiterals (E : RawEnv) (safety : Safety) : Prop where
  nat : E.lookup KName.natName = some natPreludeInfo
  natZero : DeclaredAs E safety KName.natZeroName [] (.const KName.natName [])
  natSucc : ∃ n bi, DeclaredAs E safety KName.natSuccName []
    (.forallE n (.const KName.natName []) (.const KName.natName []) bi)
  char : DeclaredAs E safety KName.charName [] (.sort (.succ .zero))
  charOfNat : ∃ n bi, DeclaredAs E safety KName.charOfNat []
    (.forallE n (.const KName.natName []) (.const KName.charName []) bi)
  listNil : ∃ u n bi, DeclaredAs E safety KName.listNilName [u]
    (.forallE n (.sort (.succ (.param u))) (.app (.const KName.listName [.param u]) (.bvar 0)) bi)
  listCons : ∃ u n₁ n₂ n₃ bi₁ bi₂ bi₃, DeclaredAs E safety KName.listConsName [u]
    (.forallE n₁ (.sort (.succ (.param u)))
      (.forallE n₂ (.bvar 0)
        (.forallE n₃ (.app (.const KName.listName [.param u]) (.bvar 1))
          (.app (.const KName.listName [.param u]) (.bvar 2)) bi₃) bi₂) bi₁)
  string : ∃ ci, E.lookup KName.stringName = some ci ∧ constAllowed safety ci
  stringOfList : ∃ n bi, DeclaredAs E safety KName.stringOfList []
    (.forallE n listCharTy (.const KName.stringName []) bi)

section LiteralTyping

variable {E : RawEnv} {safety : Safety} {pg : ProjGuardPolicy} {eqs : RawDefEq → Prop}
  {kps : List KName} {Γ : List RawLocalDecl}

/-- A declared constant without universe parameters has its declared type. -/
theorem DeclaredAs.typed {c : KName} {T : RawExpr} (h : DeclaredAs E safety c [] T)
    (hT : exprLevelsInScope [] T = true) :
    TypedHasType true pg E eqs kps safety Γ (.const c []) T := by
  obtain ⟨ci, hlk, hall, hlps, hty⟩ := h
  have hcd := TypedDefEq.constDF (ext := true) (pg := pg) (eqs := eqs) (ps := kps) (Γ := Γ)
    (ls := []) (ls' := []) hlk hall (by rw [hlps, hty]; exact hT)
    (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
    (by simp [hlps]) .nil
  rwa [hlps, hty, substLevelsRaw_nil] at hcd

/-- A declared constant with one universe parameter, at universe `0`. -/
theorem DeclaredAs.typed_zero {c u : KName} {T : RawExpr} (h : DeclaredAs E safety c [u] T)
    (hT : exprLevelsInScope [u] T = true) :
    TypedHasType true pg E eqs kps safety Γ (.const c [.zero]) (substLevelsRaw [u] [.zero] T) := by
  obtain ⟨ci, hlk, hall, hlps, hty⟩ := h
  have hcd := TypedDefEq.constDF (ext := true) (pg := pg) (eqs := eqs) (ps := kps) (Γ := Γ)
    (ls := [.zero]) (ls' := [.zero]) hlk hall (by rw [hlps, hty]; exact hT)
    (by simp [Level.paramsInScope]) (by simp [Level.paramsInScope]) (by simp [hlps])
    (LevelListSemEq.refl _)
  rwa [hlps, hty] at hcd

/-- Under the Prelude hypothesis every natural-number literal, and its expansion into
constructors, has type `Nat`. -/
theorem PreludeLiterals.natLit_typed (hlit : PreludeLiterals E safety) :
    ∀ n : Nat,
      TypedHasType true pg E eqs kps safety Γ (natLitToRaw n) (.const KName.natName []) ∧
      TypedHasType true pg E eqs kps safety Γ (.natLit n) (.const KName.natName [])
  | 0 => by
      have h0 : TypedHasType true pg E eqs kps safety Γ (natLitToRaw 0)
          (.const KName.natName []) := hlit.natZero.typed rfl
      have h := TypedDefEq.natLitDF rfl hlit.nat h0
      exact ⟨h0, .trans h (.symm h)⟩
  | k + 1 => by
      obtain ⟨n, bi, hs⟩ := hlit.natSucc
      have hk := (PreludeLiterals.natLit_typed hlit k).2
      have h1 : TypedHasType true pg E eqs kps safety Γ (natLitToRaw (k + 1))
          (.const KName.natName []) := .appDF (hs.typed rfl) hk
      have h := TypedDefEq.natLitDF rfl hlit.nat h1
      exact ⟨h1, .trans h (.symm h)⟩

/-- The characters of a string literal's expansion form a `List Char`. -/
theorem PreludeLiterals.charList_typed (hlit : PreludeLiterals E safety) :
    ∀ cs : List Char,
      TypedHasType true pg E eqs kps safety Γ
        (cs.foldr (fun c acc =>
          .app (.app (.app (.const KName.listConsName [.zero]) (.const KName.charName []))
            (.app (.const KName.charOfNat []) (.natLit c.toNat))) acc)
          (.app (.const KName.listNilName [.zero]) (.const KName.charName [])))
        listCharTy
  | [] => by
      obtain ⟨u, n, bi, hn⟩ := hlit.listNil
      have hnil := hn.typed_zero (pg := pg) (eqs := eqs) (kps := kps) (Γ := Γ)
        (by simp [exprLevelsInScope, Level.paramsInScope])
      simp only [substLevelsRaw, substLevelRaw, Level.lookupParam, beq_self_eq_true, ↓reduceIte,
        Option.getD_some, List.map_cons, List.map_nil] at hnil
      exact .appDF hnil (hlit.char.typed rfl)
  | c :: cs => by
      obtain ⟨u, n₁, n₂, n₃, bi₁, bi₂, bi₃, hc⟩ := hlit.listCons
      obtain ⟨m, bim, ho⟩ := hlit.charOfNat
      have hcons := hc.typed_zero (pg := pg) (eqs := eqs) (kps := kps) (Γ := Γ)
        (by simp [exprLevelsInScope, Level.paramsInScope])
      simp only [substLevelsRaw, substLevelRaw, Level.lookupParam, beq_self_eq_true, ↓reduceIte,
        Option.getD_some, List.map_cons, List.map_nil] at hcons
      have hchar : TypedHasType true pg E eqs kps safety Γ
          (.app (.const KName.charOfNat []) (.natLit c.toNat)) (.const KName.charName []) :=
        .appDF (ho.typed rfl) (hlit.natLit_typed c.toNat).2
      exact .appDF (.appDF (.appDF hcons (hlit.char.typed rfl)) hchar)
        (PreludeLiterals.charList_typed hlit cs)

/-- Under the Prelude hypothesis every string literal, and its expansion, has type `String`. -/
theorem PreludeLiterals.strLit_typed (hlit : PreludeLiterals E safety) (s : String) :
    TypedHasType true pg E eqs kps safety Γ (strLitToRaw s) (.const KName.stringName []) ∧
    TypedHasType true pg E eqs kps safety Γ (.strLit s) (.const KName.stringName []) := by
  obtain ⟨n, bi, ho⟩ := hlit.stringOfList
  have h1 : TypedHasType true pg E eqs kps safety Γ (strLitToRaw s) (.const KName.stringName []) :=
    .appDF (ho.typed rfl) (hlit.charList_typed s.toList)
  have h := TypedDefEq.strLitDF rfl hlit.string h1
  exact ⟨h1, .trans h (.symm h)⟩

end LiteralTyping

/-- The payload of a literal node decodes: a numeral under `NatLit`, a list of code points under
`StrLit`. Other nodes are unconstrained. -/
def litPayloadOk (f : String) : List TTerm → Bool
  | [x] =>
      if f = "NatLit" then (toNat? x).isSome
      else if f = "StrLit" then (toCharList? x).isSome
      else true
  | _ => true

mutual
/-- Every literal of the kernel term carries a payload that decodes. A literal whose payload
does not decode has no translation. -/
def litsOk : TTerm → Bool
  | .app f args => litPayloadOk f args && litsOkList args
  | .lam b => litsOk b
  | _ => true

/-- `litsOk` for every term of a list. -/
def litsOkList : List TTerm → Bool
  | [] => true
  | t :: ts => litsOk t && litsOkList ts
end

theorem litsOk_natLit {x : TTerm} (h : litsOk (.app "NatLit" [x]) = true) :
    ∃ n, toNat? x = some n := by
  simp only [litsOk, litsOkList, litPayloadOk, ↓reduceIte, Bool.and_eq_true,
    Option.isSome_iff_exists] at h
  exact h.1

theorem litsOk_strLit {x : TTerm} (h : litsOk (.app "StrLit" [x]) = true) :
    ∃ l, toCharList? x = some l := by
  simp only [litsOk, litsOkList, litPayloadOk, String.reduceEq, ↓reduceIte, Bool.and_eq_true,
    Option.isSome_iff_exists] at h
  exact h.1

/-! ### The reader's outputs satisfy `litsOk`

The literal rules leave the payload free, so soundness for them assumes `litsOk` of the subject.
Every term the reader decodes satisfies it: the data decoders accept no literal node, and a
decoded literal has a decodable payload. -/

/-- A node whose head is not a literal head constrains nothing beyond its arguments. -/
theorem litsOk_app_of_ne {f : String} {args : List TTerm} (hn : f ≠ "NatLit")
    (hs : f ≠ "StrLit") (h : litsOkList args = true) : litsOk (.app f args) = true := by
  simp only [litsOk, Bool.and_eq_true]
  refine ⟨?_, h⟩
  unfold litPayloadOk
  split
  · simp [hn, hs]
  · rfl

theorem litsOk_of_toNat? {x : TTerm} {n : Nat} (h : toNat? x = some n) : litsOk x = true := by
  cases x <;> simp_all [toNat?, litsOk]

theorem litsOk_of_toCharList? {x : TTerm} {l : List Char} (h : toCharList? x = some l) :
    litsOk x = true := by
  revert l h
  fun_induction toCharList? x <;> intro l h
  all_goals first
    | (simp at h; done)
    | (simp [litsOk, litsOkList, litPayloadOk]; done)
    | skip
  rename_i c rest h1 u h2 ih1
  obtain ⟨l', hl', -⟩ := Option.map_eq_some_iff.mp h
  have hr := ih1 hl'
  simp [litsOk, litsOkList, litPayloadOk, hr]

theorem litsOk_of_toKName? {x : TTerm} {n : KName} (h : toKName? x = some n) :
    litsOk x = true := by
  revert n h
  fun_induction toKName? x <;> intro n h
  all_goals first
    | (simp at h; done)
    | (simp [litsOk, litsOkList, litPayloadOk]; done)
    | skip
  · rename_i pre s ih1
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h
    simp [litsOk, litsOkList, litPayloadOk, ih1 ha]
  · rename_i pre k hk ih1
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h
    simp [litsOk, litsOkList, litPayloadOk, ih1 ha]

theorem litsOk_of_toKLevel? {x : TTerm} {u : KLevel} (h : toKLevel? x = some u) :
    litsOk x = true := by
  revert u h
  fun_induction toKLevel? x <;> intro u h
  all_goals first
    | (simp at h; done)
    | (simp [litsOk, litsOkList, litPayloadOk]; done)
    | skip
  · rename_i v ih1
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h
    simp [litsOk, litsOkList, litPayloadOk, ih1 ha]
  · rename_i u1 v1 a b hb ha ih2 ih1
    simp [litsOk, litsOkList, litPayloadOk, ih2 ha, ih1 hb]
  · rename_i u1 v1 a b hb ha ih2 ih1
    simp [litsOk, litsOkList, litPayloadOk, ih2 ha, ih1 hb]
  · rename_i q
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h
    simp [litsOk, litsOkList, litPayloadOk, litsOk_of_toKName? ha]

theorem litsOk_of_toKLevelList? {x : TTerm} {us : List KLevel} (h : toKLevelList? x = some us) :
    litsOk x = true := by
  revert us h
  fun_induction toKLevelList? x <;> intro us h
  all_goals first
    | (simp at h; done)
    | (simp [litsOk, litsOkList, litPayloadOk]; done)
    | skip
  rename_i y ys l ls hys hy ih1
  simp [litsOk, litsOkList, litPayloadOk, litsOk_of_toKLevel? hy, ih1 hys]

/-- Every kernel term that the reader decodes to a `RawExpr` carries only literals whose payload
decodes, so the hypothesis `litsOk` holds for every real input. -/
theorem litsOk_of_trTm {ns : List Nat} {d : Nat} {t : TTerm} {r : RawExpr}
    (h : trTm ns d t = some r) : litsOk t = true := by
  revert r h
  fun_induction trTm ns d t <;> intro r h
  all_goals first
    | (simp at h; done)
    | (simp [litsOk, litsOkList, litPayloadOk]; done)
    | skip
  · rename_i d u
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h
    simp [litsOk, litsOkList, litPayloadOk, litsOk_of_toKLevel? ha]
  · rename_i d c us
    cases hc : toKName? c <;> cases hus : toKLevelList? us <;> simp [hc, hus] at h
    simp [litsOk, litsOkList, litPayloadOk, litsOk_of_toKName? hc, litsOk_of_toKLevelList? hus]
  · rename_i d f a ih2 ih1
    cases hf : trTm ns d f <;> cases ha : trTm ns d a <;> simp [hf, ha] at h
    simp [litsOk, litsOkList, litPayloadOk, ih2 hf, ih1 ha]
  · rename_i d A b ih2 ih1
    cases hA : trTm ns d A <;> cases hb : trTm ns (d + 1) b <;> simp [hA, hb] at h
    simp [litsOk, litsOkList, litPayloadOk, ih2 hA, ih1 hb]
  · rename_i d A b ih2 ih1
    cases hA : trTm ns d A <;> cases hb : trTm ns (d + 1) b <;> simp [hA, hb] at h
    simp [litsOk, litsOkList, litPayloadOk, ih2 hA, ih1 hb]
  · rename_i d A v b ih3 ih2 ih1
    cases hA : trTm ns d A <;> cases hv : trTm ns d v <;> cases hb : trTm ns (d + 1) b <;>
      simp [hA, hv, hb] at h
    simp [litsOk, litsOkList, litPayloadOk, ih3 hA, ih2 hv, ih1 hb]
  · rename_i d n
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h
    simp [litsOk, litsOkList, litPayloadOk, ha, litsOk_of_toNat? ha]
  · rename_i d cs
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h
    simp [litsOk, litsOkList, litPayloadOk, ha, litsOk_of_toCharList? ha]
  · rename_i d I i s ih1
    cases hI : toKName? I <;> cases hi : toNat? i <;> cases hs : trTm ns d s <;>
      simp [hI, hi, hs] at h
    simp [litsOk, litsOkList, litPayloadOk, litsOk_of_toKName? hI, litsOk_of_toNat? hi, ih1 hs]

/-- Substitutions that map every index to an index or to an eigenvariable. -/
def AtomSubst (S : Nat → TTerm) : Prop :=
  ∀ i, (∃ j, S i = .bvar j) ∨ (∃ k, S i = freshAtom k)

theorem AtomSubst.up {S : Nat → TTerm} (h : AtomSubst S) : AtomSubst (hoUpS S) := by
  intro i
  cases i with
  | zero => exact .inl ⟨0, rfl⟩
  | succ i =>
      rcases h i with ⟨j, hj⟩ | ⟨k, hk⟩
      · exact .inl ⟨j + 1, by simp [hoUpS, hj, hoRen]⟩
      · exact .inr ⟨k, by simp [hoUpS, hk, freshAtom, hoRen, hoRenList]⟩

theorem atomSubst_open (k : Nat) : AtomSubst (hoBetaMap 0 [freshAtom k]) := by
  intro i
  cases i with
  | zero => exact .inr ⟨k, by simp⟩
  | succ j => exact .inl ⟨j, by simp⟩

/-- A payload that decodes is data, so no substitution changes it. -/
theorem litPayloadOk_hoSubst (S : Nat → TTerm) {f : String} {args : List TTerm}
    (h : litPayloadOk f args = true) : litPayloadOk f (hoSubstList S args) = true := by
  match args, h with
  | [x], h =>
      simp only [hoSubstList, litPayloadOk] at h ⊢
      by_cases h1 : f = "NatLit"
      · simp only [h1, ↓reduceIte, Option.isSome_iff_exists] at h ⊢
        obtain ⟨n, hn⟩ := h
        rw [hoSubst_of_closed 0 x (fun _ hi => absurd hi (Nat.not_lt_zero _))
          (dataTm_of_toNat? hn).1]
        exact ⟨n, hn⟩
      · by_cases h2 : f = "StrLit"
        · simp only [h2, String.reduceEq, ↓reduceIte, Option.isSome_iff_exists] at h ⊢
          obtain ⟨l, hl⟩ := h
          rw [hoSubst_of_closed 0 x (fun _ hi => absurd hi (Nat.not_lt_zero _))
            (dataTm_of_toCharList? hl).1]
          exact ⟨l, hl⟩
        · simp [h1, h2]
  | [], _ => rfl
  | _ :: _ :: _, _ => rfl

mutual
/-- Substituting indices and eigenvariables keeps the literals' payloads decodable. -/
theorem litsOk_hoSubst :
    ∀ (S : Nat → TTerm), AtomSubst S → ∀ (t : TTerm), litsOk t = true →
      litsOk (hoSubst S t) = true
  | S, hS, .bvar i, _ => by
      rcases hS i with ⟨j, hj⟩ | ⟨k, hk⟩
      · simp [hoSubst, hj, litsOk]
      · simp [hoSubst, hk, freshAtom, litsOk, litsOkList, litPayloadOk]
  | S, hS, .lam b, h => by
      simp only [hoSubst, litsOk] at h ⊢
      exact litsOk_hoSubst (hoUpS S) hS.up b h
  | S, hS, .app f args, h => by
      simp only [litsOk, Bool.and_eq_true] at h
      simp only [hoSubst, litsOk, Bool.and_eq_true]
      exact ⟨litPayloadOk_hoSubst S h.1, litsOkList_hoSubst S hS args h.2⟩
  | _, _, .code _, h | _, _, .str _, h | _, _, .name _, h | _, _, .var _, h | _, _, .loc _, h
  | _, _, .fresh _, h => h

theorem litsOkList_hoSubst : ∀ (S : Nat → TTerm), AtomSubst S → ∀ (ts : List TTerm),
    litsOkList ts = true → litsOkList (hoSubstList S ts) = true
  | _, _, [], _ => rfl
  | S, hS, t :: ts, h => by
      simp only [litsOkList, Bool.and_eq_true] at h
      simp only [hoSubstList, litsOkList, Bool.and_eq_true]
      exact ⟨litsOk_hoSubst S hS t h.1, litsOkList_hoSubst S hS ts h.2⟩
end

/-- Decodable literals pass from a term to the subjects of the typing premises of 4d. -/
theorem subjectClosed_litsOk : SubjectClosed (fun e => litsOk e = true) where
  app := by
    intro f a h
    simp only [litsOk, litsOkList, litPayloadOk, Bool.and_eq_true, Bool.true_and,
      Bool.and_true] at h
    exact h
  lam := by
    intro A b h
    simp only [litsOk, litsOkList, litPayloadOk, Bool.and_eq_true, Bool.true_and,
      Bool.and_true] at h
    exact ⟨h.1, fun k => litsOk_hoSubst _ (atomSubst_open k) b h.2⟩
  pi := by
    intro A B h
    simp only [litsOk, litsOkList, litPayloadOk, Bool.and_eq_true, Bool.true_and,
      Bool.and_true] at h
    exact ⟨h.1, fun k => litsOk_hoSubst _ (atomSubst_open k) B h.2⟩
  letE := by
    intro A v b h
    simp only [litsOk, litsOkList, litPayloadOk, Bool.and_eq_true, Bool.true_and,
      Bool.and_true] at h
    exact ⟨h.1, h.2.1, fun k => litsOk_hoSubst _ (atomSubst_open k) b h.2.2⟩

/-- **`ty/nat` is sound under the Prelude hypothesis**, for a literal whose payload is a
numeral. -/
theorem tyNat_sound {maxNat : Nat} {store : TTerm → Prop} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hlit : PreludeLiterals E safety) {Γ : TCtx} {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyNat inst)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    litsOk e = true → TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
  cases hcs; rw [hc] at hce
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  obtain ⟨rfl, rfl⟩ := hce
  intro hok ns Δ _
  obtain ⟨n, hn⟩ := litsOk_natLit hok
  exact ⟨.natLit n, .const KName.natName [], by simp [trTm, hn],
    by simp [trTm, toKName?, toKLevelList?, KName.natName, KName.mkSimple], rfl, rfl,
    (hlit.natLit_typed n).2⟩

/-- **`ty/str` is sound under the Prelude hypothesis**, for a literal whose payload is a list of
code points. -/
theorem tyStr_sound {maxNat : Nat} {store : TTerm → Prop} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hlit : PreludeLiterals E safety) {Γ : TCtx} {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead tyStr inst)
    {e A : TTerm} (hc : inst.concl = .app "infer" [e, A]) :
    litsOk e = true → TypingMeaning pg E eqs kps safety Γ e A := by
  obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
  cases hcs; rw [hc] at hce
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
  obtain ⟨rfl, rfl⟩ := hce
  intro hok ns Δ _
  obtain ⟨l, hl⟩ := litsOk_strLit hok
  exact ⟨.strLit (String.ofList l), .const KName.stringName [], by simp [trTm, hl],
    by simp [trTm, toKName?, toKLevelList?, KName.stringName, KName.mkSimple], rfl, rfl,
    (hlit.strLit_typed (String.ofList l)).2⟩

/-- The typed rules with the literal rules: `typingCoreRules`, `ty/nat` and `ty/str`. -/
def typingLitRules : List PaperRule := typingCoreRules ++ [tyNat, tyStr]

theorem typingLitRules_sub : ∀ r ∈ typingLitRules, r ∈ typingRules := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · exact typingCoreRules_sub r h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [typingRules, List.mem_cons, List.not_mem_nil, or_false]
    rcases h with h | h <;> simp [h]

/-- Under the Prelude hypothesis the ten rules of `typingLitRules` are sound for the subjects
whose literals decode. -/
theorem litRules_soundIf {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hts : ConcludesTyping ts) (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety} (hst : StoreSim store E)
    (hpoly : PolyInstConv true pg E eqs kps safety) (hlit : PreludeLiterals E safety) :
    ∀ r ∈ typingLitRules,
      RuleSoundIf (fun e => litsOk e = true) maxNat store ts pg E eqs kps safety r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact coreRules_soundIf subjectClosed_litsOk hts hS hst hpoly r hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact RuleSoundIf.of_infer rfl fun hi _ _ _ _ _ hc => tyNat_sound hlit hi hc
    · exact RuleSoundIf.of_infer rfl fun hi _ _ _ _ _ hc => tyStr_sound hlit hi hc

/-- **Soundness of the typed rules with literals.** Under the Prelude hypothesis, in the kernel
with Part 4d replaced by typed rules `ts` drawn from `typingLitRules` and §4g installed, every
derived typing judgment whose literals carry decodable payloads means `TypedHasType`. -/
theorem typing_sound_lits {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hts : ∀ r ∈ ts, r ∈ typingLitRules) (hS : StoreHeadsOnly store)
    {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety)
    (hlit : PreludeLiterals E safety) {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (TypingTheory maxNat store ts) Γ j) :
    TypingMotiveIf (fun e => litsOk e = true) pg E eqs kps safety Γ j := by
  have hct : ConcludesTyping ts :=
    typingRules_concludeTyping.sublist (fun r h => typingLitRules_sub r (hts r h))
  exact typing_sound_if hS (fun r hr => litRules_soundIf hct hS hst hpoly hlit r (hts r hr)) hd

/-- **Soundness with literals, `infer`.** -/
theorem typingLitRules_sound {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety)
    (hlit : PreludeLiterals E safety) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {e A : TTerm}
    (hd : SDerivable (TypingTheory maxNat store typingLitRules) Γ (.app "infer" [e, A]))
    (hok : litsOk e = true) :
    TypingMeaning pg E eqs kps safety Γ e A :=
  typing_sound_lits (fun _ h => h) hS hst hpoly hlit hd hΓ hok

/-- **Soundness with literals, `check-ty`.** -/
theorem typingLitRules_sound_check {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} (hst : StoreSim store E)
    (hpoly : PolyInstConv true pg E eqs kps safety) (hlit : PreludeLiterals E safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {e A : TTerm}
    (hd : SDerivable (TypingTheory maxNat store typingLitRules) Γ (.app "check-ty" [e, A]))
    (hok : litsOk e = true) :
    TypingMeaning pg E eqs kps safety Γ e A :=
  typing_sound_lits (fun _ h => h) hS hst hpoly hlit hd hΓ hok

/-- **Soundness with literals in well-formed environments**, `infer`. -/
theorem typingLitRules_sound_wf {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {venv : Lean4Lean.VEnv} (hst : StoreSim store E)
    (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : LeanKernelPolyInst.EnvReadBack E eqs safety venv) (hlit : PreludeLiterals E safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {e A : TTerm}
    (hd : SDerivable (TypingTheory maxNat store typingLitRules) Γ (.app "infer" [e, A]))
    (hok : litsOk e = true) :
    TypingMeaning pg E eqs kps safety Γ e A :=
  typingLitRules_sound hS hst (LeanKernelPolyInst.polyInstConv_of_wellFormed henv hsim hback)
    hlit hΓ hd hok

/-- **Soundness with literals in well-formed environments**, `check-ty`. -/
theorem typingLitRules_sound_check_wf {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {venv : Lean4Lean.VEnv} (hst : StoreSim store E)
    (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv)
    (hback : LeanKernelPolyInst.EnvReadBack E eqs safety venv) (hlit : PreludeLiterals E safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {e A : TTerm}
    (hd : SDerivable (TypingTheory maxNat store typingLitRules) Γ (.app "check-ty" [e, A]))
    (hok : litsOk e = true) :
    TypingMeaning pg E eqs kps safety Γ e A :=
  typingLitRules_sound_check hS hst
    (LeanKernelPolyInst.polyInstConv_of_wellFormed henv hsim hback) hlit hΓ hd hok

/-! ## 8. Controls

Concrete derivations are built rule instance by rule instance, under a solution read from a list
of values (`tauOf`). -/

section Controls

/-- A solution read from a list of values. -/
def tauOf (vs : List TTerm) : HOSolution
  | .vLocal i => vs[i]?
  | .vFrame _ => none

/-- A value a rule's local may take below the name bound `bound`. -/
def goodVal (bound : Nat) (v : TTerm) : Bool :=
  locallyClosed 0 v && noMeta v && (namesOf v).all (· < bound) && hoIsNormal v && !hoHasText v

theorem solWf_tauOf {n bound : Nat} {vs : List TTerm} (hn : n ≤ vs.length)
    (hg : vs.all (goodVal bound) = true) : solWf n bound (tauOf vs) := by
  intro i hi
  have hiv : i < vs.length := by omega
  refine ⟨vs[i], by simp [tauOf, hiv], ?_⟩
  have := List.all_eq_true.mp hg _ (List.getElem_mem hiv)
  simp only [goodVal, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, fun k hk => h3 k hk, h4, h5⟩

def nmT (s : String) : TTerm := .app "nm-str" [.app "nm-anon" [], .str s]
def cT (s : String) : TTerm := .app "Const" [nmT s, .app "nil" []]
def tNil : TTerm := .app "nil" []
def tZero : TTerm := .app "l-zero" []
def tProp : TTerm := .app "Sort" [tZero]
def tSafe : TTerm := .app "s-safe" []
def tHint : TTerm := .app "rh-abbrev" []
def tPiPP : TTerm := .app "Pi" [cT "P", .lam (cT "P")]
def fvF : TTerm := freshAtom 0
def fvH : TTerm := freshAtom 1


/-! Kernel rules the controls use, verbatim from `lpRules`. -/

def vtyCdecl : PaperRule :=
  { kind := .infer, name := "vty/cdecl", localNames := ["$x", "$T"],
    prems := [.atom "local-decl" [(.loc 0), (.app "cdecl" [(.loc 1)])]],
    concls := [(.app "var-type" [(.loc 0), (.loc 1)])] }
def csigEnv : PaperRule :=
  { kind := .infer, name := "csig/env", localNames := ["$c", "$s"],
    prems := [.atom "env-sig" [(.loc 0), (.loc 1)]],
    concls := [(.app "const-sig" [(.loc 0), (.loc 1)])] }
def safSafe : PaperRule :=
  { kind := .infer, name := "saf/safe", localNames := ["$_"],
    prems := [],
    concls := [(.app "safety-ok" [(.app "s-safe" []), (.loc 0)])] }
def ilvlNil : PaperRule :=
  { kind := .infer, name := "ilvl/nil", localNames := ["$e"],
    prems := [],
    concls := [(.app "inst-lvls" [(.app "nil" []), (.app "nil" []), (.loc 0), (.loc 0)])] }
def lsokNil : PaperRule :=
  { kind := .infer, name := "lsok/nil", localNames := [],
    prems := [],
    concls := [(.app "lvls-ok" [(.app "nil" [])])] }
def eqbT : PaperRule :=
  { kind := .infer, name := "eqb/t", localNames := ["$a"],
    prems := [],
    concls := [(.app "eq-b" [(.loc 0), (.loc 0), (.app "tt" [])])] }
def slenGo : PaperRule :=
  { kind := .infer, name := "slen/go", localNames := ["$xs", "$nx", "$ys", "$ny", "$r"],
    prems := [.atom "list-len" [(.loc 0), (.loc 1)], .atom "list-len" [(.loc 2), (.loc 3)],
      .atom "eq-b" [(.loc 1), (.loc 3), (.loc 4)]],
    concls := [(.app "same-len" [(.loc 0), (.loc 2), (.loc 4)])] }
def llenNil : PaperRule :=
  { kind := .infer, name := "llen/nil", localNames := [],
    prems := [],
    concls := [(.app "list-len" [(.app "nil" []), (.code 0)])] }

def llenCons : PaperRule :=
  { kind := .infer, name := "llen/cons", localNames := ["$xs", "$n", "$n1", "$_"],
    prems := [.atom "list-len" [(.loc 0), (.loc 1)], .atom "Nat.succ" [(.loc 1), (.loc 2)]],
    concls := [(.app "list-len" [(.app "cons" [(.loc 3), (.loc 0)]), (.loc 2)])] }
def lokZero : PaperRule :=
  { kind := .infer, name := "lok/zero", localNames := [],
    prems := [],
    concls := [(.app "lvl-ok" [(.app "l-zero" [])])] }
def lsokCons : PaperRule :=
  { kind := .infer, name := "lsok/cons", localNames := ["$u", "$us"],
    prems := [.atom "lvl-ok" [(.loc 0)], .atom "lvls-ok" [(.loc 1)]],
    concls := [(.app "lvls-ok" [(.app "cons" [(.loc 0), (.loc 1)])])] }
def lssubNil : PaperRule :=
  { kind := .infer, name := "lssub/nil", localNames := ["$_", "$_"],
    prems := [],
    concls := [(.app "lvls-subst" [(.loc 0), (.loc 1), (.app "nil" []), (.app "nil" [])])] }
def ilvlCnst : PaperRule :=
  { kind := .infer, name := "ilvl/cnst", localNames := ["$ps", "$us", "$ls", "$ls'", "$c"],
    prems := [.neq (.loc 0) (.app "nil" []), .atom "lvls-subst" [(.loc 0), (.loc 1), (.loc 2), (.loc 3)]],
    concls := [(.app "inst-lvls" [(.loc 0), (.loc 1), (.app "Const" [(.loc 4), (.loc 2)]),
      (.app "Const" [(.loc 4), (.loc 3)])])] }

theorem vtyCdecl_eq : lpRulesPart4[19]? = some vtyCdecl := rfl
theorem csigEnv_eq : lpRulesPart4[21]? = some csigEnv := rfl
theorem safSafe_eq : lpRulesPart4[23]? = some safSafe := rfl
theorem ilvlNil_eq : lpRulesPart4[0]? = some ilvlNil := rfl
theorem lsokNil_eq : lpRulesPart3[5]? = some lsokNil := rfl
theorem eqbT_eq : lpRulesPart9[12]? = some eqbT := rfl
theorem slenGo_eq : lpRulesPart9[71]? = some slenGo := rfl
theorem llenNil_eq : lpRulesPart9[72]? = some llenNil := rfl
theorem llenCons_eq : lpRulesPart9[73]? = some llenCons := rfl
theorem lokZero_eq : lpRulesPart3[0]? = some lokZero := rfl
theorem lsokCons_eq : lpRulesPart3[6]? = some lsokCons := rfl
theorem lssubNil_eq : lpRulesPart3[41]? = some lssubNil := rfl
theorem ilvlCnst_eq : lpRulesPart4[2]? = some ilvlCnst := rfl

theorem mem_lpRules_of_part3 {r : PaperRule} {i : Nat} (h : lpRulesPart3[i]? = some r) : r ∈ lpRules := by
  simp only [lpRules, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (List.mem_of_getElem? h))))))))
theorem mem_lpRules_of_part4 {r : PaperRule} {i : Nat} (h : lpRulesPart4[i]? = some r) : r ∈ lpRules := by
  simp only [lpRules, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (List.mem_of_getElem? h)))))))
theorem mem_lpRules_of_part9 {r : PaperRule} {i : Nat} (h : lpRulesPart9[i]? = some r) : r ∈ lpRules := by
  simp only [lpRules, List.mem_append]; exact .inr (List.mem_of_getElem? h)

theorem mem_typing_lp {ts : List PaperRule} {r : PaperRule} (h : r ∈ lpRules)
    (hn : concludesTyping r = false) : r ∈ lpRulesUntyped ++ convRules ++ ts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hn]⟩))
theorem mem_typing_conv {ts : List PaperRule} {r : PaperRule} (h : r ∈ convRules) :
    r ∈ lpRulesUntyped ++ convRules ++ ts :=
  List.mem_append_left _ (List.mem_append_right _ h)
theorem mem_typing_ty {ts : List PaperRule} {r : PaperRule} (h : r ∈ ts) :
    r ∈ lpRulesUntyped ++ convRules ++ ts :=
  List.mem_append_right _ h

/-- One rule instance under a solution read from a list of values. -/
theorem typing_step {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule} {Γ : TCtx}
    {r : PaperRule} (hr : r ∈ lpRulesUntyped ++ convRules ++ ts) {vs : List TTerm} {bound : Nat}
    {c : TTerm} {ips : List (ScopedPrem String TTerm)} (hk : r.kind = .infer) (hc : r.concls = [c])
    (hwf : solWf r.nlocals bound (tauOf vs))
    (hpl : PremListInst (withNatHostRels maxNat store) lpFamHead r.isWild bound (tauOf vs) r.prems ips)
    (hp : ∀ p ∈ ips, SPremDerivable (TypingTheory maxNat store ts) Γ p) {j : TTerm}
    (hj : hoSW (tauOf vs) 0 c = j) :
    SDerivable (TypingTheory maxNat store ts) Γ j := by
  subst hj
  exact SDerivable.rule (r := (⟨ips, hoSW (tauOf vs) 0 c⟩ : ScopedInst String TTerm))
    (PaperTheory.inferRule hr ⟨c, tauOf vs, bound, hk, hc, hwf, hpl, rfl⟩) hp

theorem prems_nil {R : ScopedInst String TTerm → Prop} {Γ : TCtx} :
    ∀ p ∈ ([] : List (ScopedPrem String TTerm)), SPremDerivable R Γ p :=
  fun _ h => (List.not_mem_nil h).elim

theorem prems_cons {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {q : ScopedPrem String TTerm}
    {ps : List (ScopedPrem String TTerm)} (h : SPremDerivable R Γ q)
    (hs : ∀ p ∈ ps, SPremDerivable R Γ p) : ∀ p ∈ [q] ++ ps, SPremDerivable R Γ p := by
  intro p hp
  rcases List.mem_append.mp hp with h1 | h2
  · rw [List.mem_singleton] at h1; subst h1; exact h
  · exact hs p h2

/-! The control environment: an axiom `P : Prop`, definitions `Q := P` and `F := P → P`, and a
universe-polymorphic axiom `g.{u} : F`. -/

def kN (s : String) : KName := .str .anonymous s

def ctlEnv : RawEnv where
  lookup n :=
    if n = kN "P" then some (.axiomInfo (kN "P") [] (.sort .zero) false)
    else if n = kN "Q" then some (.defnInfo (kN "Q") [] (.sort .zero) (.const (kN "P") []) .safe)
    else if n = kN "F" then
      some (.defnInfo (kN "F") [] (.sort .zero)
        (.forallE an (.const (kN "P") []) (.const (kN "P") []) biD) .safe)
    else if n = kN "g" then some (.axiomInfo (kN "g") [kN "u"] (.const (kN "F") []) false)
    else none
  quotInit := false

def tConsU : TTerm := .app "cons" [nmT "u", tNil]
def tConsZ : TTerm := .app "cons" [tZero, tNil]
/-- `g.{0}`. -/
def tG0 : TTerm := .app "Const" [nmT "g", tConsZ]

def sigT (s : String) : TTerm := .app "env-sig" [nmT s, .app "sig" [tNil, tProp, tSafe]]
def sigG : TTerm := .app "env-sig" [nmT "g", .app "sig" [tConsU, cT "F", tSafe]]
def defQ : TTerm := .app "env-def" [nmT "Q", .app "def-info" [tNil, cT "P", tHint]]
def defF : TTerm := .app "env-def" [nmT "F", .app "def-info" [tNil, tPiPP, tHint]]

/-- The control store: the signatures of `P`, `Q`, `F`, `g` and the definitions of `Q`, `F`. -/
def ctlStore (a : TTerm) : Prop :=
  a = sigT "P" ∨ a = sigT "Q" ∨ a = defQ ∨ a = sigT "F" ∨ a = defF ∨ a = sigG

/-- The control context: `h : Q`, `f : F`, checked under safe safety. -/
def ctlCtx : TCtx :=
  [("Local", .app "local-decl" [fvH, .app "cdecl" [cT "Q"]]),
   ("Local", .app "local-decl" [fvF, .app "cdecl" [cT "F"]]),
   ("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

abbrev CtlTheory := TypingTheory 8 ctlStore typingCoreRules

theorem ctl_store_fact {a : TTerm} (h : ctlStore a) : SDerivable CtlTheory ctlCtx a :=
  SDerivable.rule (R := CtlTheory) (r := (⟨[], a⟩ : ScopedInst String TTerm))
    (PaperTheory.storeFact (Or.inl h)) prems_nil

theorem ctl_nat_succ_zero : SDerivable CtlTheory ctlCtx (.app "Nat.succ" [.code 0, .code 1]) :=
  SDerivable.rule (R := CtlTheory)
    (r := (⟨[], .app "Nat.succ" [.code 0, .code 1]⟩ : ScopedInst String TTerm))
    (PaperTheory.storeFact (Or.inr (by simp [natHostRel, compute]; decide))) prems_nil

theorem ctl_var_type (x T : TTerm) (hm : ("Local", Term.app "local-decl" [x, .app "cdecl" [T]]) ∈ ctlCtx)
    (hg : [x, T].all (goodVal 2) = true) :
    SDerivable CtlTheory ctlCtx (.app "var-type" [x, T]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 vtyCdecl_eq) rfl) (vs := [x, T]) (bound := 2)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil)
    (prems_cons (.req (.assumption hm)) prems_nil) rfl

theorem ctl_infer_var (x T : TTerm) (hm : ("Local", Term.app "local-decl" [x, .app "cdecl" [T]]) ∈ ctlCtx)
    (hg : [x, T].all (goodVal 2) = true) :
    SDerivable CtlTheory ctlCtx (.app "infer" [x, T]) :=
  typing_step (mem_typing_ty (by simp [typingCoreRules])) (r := tyVar) (vs := [x, T]) (bound := 2)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil)
    (prems_cons (.req (ctl_var_type x T hm hg)) prems_nil) rfl

theorem ctl_const_sig (c sg : TTerm) (hs : ctlStore (.app "env-sig" [c, sg]))
    (hg : [c, sg].all (goodVal 2) = true) :
    SDerivable CtlTheory ctlCtx (.app "const-sig" [c, sg]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 csigEnv_eq) rfl) (vs := [c, sg])
    (bound := 2) rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil)
    (prems_cons (.req (ctl_store_fact hs)) prems_nil) rfl

theorem ctl_cur_safety : SDerivable CtlTheory ctlCtx (.app "cur-safety" [.app "unit" [], tSafe]) :=
  .assumption (f := "CtxSafety") (by simp [ctlCtx])

theorem ctl_safety_ok : SDerivable CtlTheory ctlCtx (.app "safety-ok" [tSafe, tSafe]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 safSafe_eq) rfl) (vs := [tSafe]) (bound := 2)
    rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem ctl_inst_nil (e : TTerm) (hg : [e].all (goodVal 2) = true) :
    SDerivable CtlTheory ctlCtx (.app "inst-lvls" [tNil, tNil, e, e]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 ilvlNil_eq) rfl) (vs := [e]) (bound := 2)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) .nil prems_nil rfl

theorem ctl_lvls_ok_nil : SDerivable CtlTheory ctlCtx (.app "lvls-ok" [tNil]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 lsokNil_eq) rfl) (vs := []) (bound := 2)
    rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem ctl_lvl_ok_zero : SDerivable CtlTheory ctlCtx (.app "lvl-ok" [tZero]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 lokZero_eq) rfl) (vs := []) (bound := 2)
    rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem ctl_lvls_ok_zero : SDerivable CtlTheory ctlCtx (.app "lvls-ok" [tConsZ]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 lsokCons_eq) rfl) (vs := [tZero, tNil])
    (bound := 2) rfl rfl (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req ctl_lvl_ok_zero) (prems_cons (.req ctl_lvls_ok_nil) prems_nil)) rfl

theorem ctl_list_len_nil : SDerivable CtlTheory ctlCtx (.app "list-len" [tNil, .code 0]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 llenNil_eq) rfl) (vs := []) (bound := 2)
    rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem ctl_list_len_one (x : TTerm) (hg : [tNil, .code 0, .code 1, x].all (goodVal 2) = true) :
    SDerivable CtlTheory ctlCtx (.app "list-len" [.app "cons" [x, tNil], .code 1]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 llenCons_eq) rfl)
    (vs := [tNil, .code 0, .code 1, x]) (bound := 2) rfl rfl (solWf_tauOf (Nat.le_refl _) hg)
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req ctl_list_len_nil) (prems_cons (.req ctl_nat_succ_zero) prems_nil)) rfl

theorem ctl_eq_b (n : Int) (hg : [Term.code n].all (goodVal 2) = true) :
    SDerivable CtlTheory ctlCtx (.app "eq-b" [.code n, .code n, .app "tt" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 eqbT_eq) rfl) (vs := [.code n]) (bound := 2)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) .nil prems_nil rfl

theorem ctl_same_len_nil : SDerivable CtlTheory ctlCtx (.app "same-len" [tNil, tNil, .app "tt" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 slenGo_eq) rfl)
    (vs := [tNil, .code 0, tNil, .code 0, .app "tt" []]) (bound := 2)
    rfl rfl (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req ctl_list_len_nil) (prems_cons (.req ctl_list_len_nil)
      (prems_cons (.req (ctl_eq_b 0 (by decide))) prems_nil))) rfl

theorem ctl_same_len_one :
    SDerivable CtlTheory ctlCtx (.app "same-len" [tConsZ, tConsU, .app "tt" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 slenGo_eq) rfl)
    (vs := [tConsZ, .code 1, tConsU, .code 1, .app "tt" []]) (bound := 2)
    rfl rfl (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (ctl_list_len_one tZero (by decide)))
      (prems_cons (.req (ctl_list_len_one (nmT "u") (by decide)))
      (prems_cons (.req (ctl_eq_b 1 (by decide))) prems_nil))) rfl

/-- `inst-lvls` with a universe parameter, on a type that mentions none. -/
theorem ctl_inst_cnst :
    SDerivable CtlTheory ctlCtx (.app "inst-lvls" [tConsU, tConsZ, cT "F", cT "F"]) := by
  have hsub : SDerivable CtlTheory ctlCtx (.app "lvls-subst" [tConsU, tConsZ, tNil, tNil]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part3 lssubNil_eq) rfl) (vs := [tConsU, tConsZ])
      (bound := 2) rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl
  exact typing_step (mem_typing_lp (mem_lpRules_of_part4 ilvlCnst_eq) rfl)
    (vs := [tConsU, tConsZ, tNil, tNil, nmT "F"]) (bound := 2) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons (.neq (by decide)) (.cons .atom .nil))
    (prems_cons (.req hsub) prems_nil) rfl

/-- `g.{0} : F`, by `ty/const` with the instantiation of a universe parameter. -/
theorem ctl_infer_g : SDerivable CtlTheory ctlCtx (.app "infer" [tG0, cT "F"]) :=
  typing_step (mem_typing_ty (by simp [typingCoreRules])) (r := tyConst)
    (vs := [nmT "g", tConsU, cT "F", tSafe, tSafe, tConsZ, cT "F"]) (bound := 2) rfl rfl
    (solWf_tauOf (by decide) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))))))
    (prems_cons (.req (ctl_const_sig (nmT "g") (.app "sig" [tConsU, cT "F", tSafe])
        (by simp [ctlStore, sigG]) (by decide)))
      (prems_cons (.req ctl_cur_safety)
      (prems_cons (.req ctl_safety_ok)
      (prems_cons (.req ctl_same_len_one)
      (prems_cons (.req ctl_lvls_ok_zero)
      (prems_cons (.req ctl_inst_cnst) prems_nil)))))) rfl

/-- `(conv (Const c nil) val Prop)` by unfolding the definition `c := val`. -/
theorem ctl_delta (s : String) (val : TTerm) (hsig : ctlStore (sigT s))
    (hdef : ctlStore (.app "env-def" [nmT s, .app "def-info" [tNil, val, tHint]]))
    (hg : [nmT s, tNil, val, tHint, tProp, tSafe, tSafe, tNil, val, tProp].all (goodVal 2) = true)
    (hgs : [nmT s, Term.app "sig" [tNil, tProp, tSafe]].all (goodVal 2) = true)
    (hgv : [val].all (goodVal 2) = true) :
    SDerivable CtlTheory ctlCtx (.app "conv" [cT s, val, tProp]) :=
  typing_step (mem_typing_conv (by simp [convRules])) (r := cvDelta)
    (vs := [nmT s, tNil, val, tHint, tProp, tSafe, tSafe, tNil, val, tProp]) (bound := 2)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg)
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom .nil))))))))
    (prems_cons (.req (ctl_store_fact hdef))
      (prems_cons (.req (ctl_const_sig (nmT s) _ hsig hgs))
      (prems_cons (.req ctl_cur_safety)
      (prems_cons (.req ctl_safety_ok)
      (prems_cons (.req ctl_same_len_nil)
      (prems_cons (.req ctl_lvls_ok_nil)
      (prems_cons (.req (ctl_inst_nil val hgv))
      (prems_cons (.req (ctl_inst_nil tProp (by decide))) prems_nil)))))))) rfl

/-- `(check-ty h P)`: the type `Q` of `h` converts to `P` by unfolding. -/
theorem ctl_check_h : SDerivable CtlTheory ctlCtx (.app "check-ty" [fvH, cT "P"]) :=
  typing_step (mem_typing_ty (by simp [typingCoreRules])) (r := tyConv)
    (vs := [fvH, cT "Q", cT "P", tZero]) (bound := 2) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (ctl_infer_var fvH (cT "Q") (by simp [ctlCtx]) (by decide)))
      (prems_cons (.req (ctl_delta "Q" (cT "P") (by simp [ctlStore]) (by simp [ctlStore, defQ])
        (by decide) (by decide) (by decide))) prems_nil)) rfl

/-- `(conv F (P → P) Prop)` by unfolding `F`. -/
theorem ctl_conv_F : SDerivable CtlTheory ctlCtx (.app "conv" [cT "F", tPiPP, tProp]) :=
  ctl_delta "F" tPiPP (by simp [ctlStore]) (by simp [ctlStore, defF]) (by decide) (by decide)
    (by decide)

/-- **Positive control derivation.** `f h : P` in the context `h : Q`, `f : F`: the type of `f`
converts to `P → P` and the type of `h` converts to `P` only by unfolding. -/
theorem ctl_derive : SDerivable CtlTheory ctlCtx (.app "infer" [.app "App" [fvF, fvH], cT "P"]) :=
  typing_step (mem_typing_ty (by simp [typingCoreRules])) (r := tyApp)
    (vs := [fvF, cT "F", cT "P", .lam (cT "P"), tZero, fvH]) (bound := 2) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (ctl_infer_var fvF (cT "F") (by simp [ctlCtx]) (by decide)))
      (prems_cons (.req ctl_conv_F) (prems_cons (.req ctl_check_h) prems_nil))) rfl

/-- **Positive control derivation, universe-polymorphic head.** `g.{0} h : P`: the head is a
universe-polymorphic constant instantiated by `inst-lvls`, its type converts to `P → P`, and the
type of the argument converts to `P`. -/
theorem ctl_derive_poly : SDerivable CtlTheory ctlCtx (.app "infer" [.app "App" [tG0, fvH], cT "P"]) :=
  typing_step (mem_typing_ty (by simp [typingCoreRules])) (r := tyApp)
    (vs := [tG0, cT "F", cT "P", .lam (cT "P"), tZero, fvH]) (bound := 2) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req ctl_infer_g)
      (prems_cons (.req ctl_conv_F) (prems_cons (.req ctl_check_h) prems_nil))) rfl

theorem ctlStore_heads : StoreHeadsOnly ctlStore := by
  intro a ha
  simp only [ctlStore, sigT, sigG, defQ, defF] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem ctlEnv_P : ctlEnv.lookup (kN "P") = some (.axiomInfo (kN "P") [] (.sort .zero) false) := by
  simp [ctlEnv]
theorem ctlEnv_Q : ctlEnv.lookup (kN "Q") =
    some (.defnInfo (kN "Q") [] (.sort .zero) (.const (kN "P") []) .safe) := by
  simp [ctlEnv, kN]
theorem ctlEnv_F : ctlEnv.lookup (kN "F") = some (.defnInfo (kN "F") [] (.sort .zero)
    (.forallE an (.const (kN "P") []) (.const (kN "P") []) biD) .safe) := by
  simp [ctlEnv, kN]
theorem ctlEnv_g : ctlEnv.lookup (kN "g") =
    some (.axiomInfo (kN "g") [kN "u"] (.const (kN "F") []) false) := by
  simp [ctlEnv, kN]

theorem ctlEnv_lookup {c : KName} {ci : RawConstInfo} (h : ctlEnv.lookup c = some ci) :
    ci = .axiomInfo (kN "P") [] (.sort .zero) false ∨
    ci = .defnInfo (kN "Q") [] (.sort .zero) (.const (kN "P") []) .safe ∨
    ci = .defnInfo (kN "F") [] (.sort .zero)
      (.forallE an (.const (kN "P") []) (.const (kN "P") []) biD) .safe ∨
    ci = .axiomInfo (kN "g") [kN "u"] (.const (kN "F") []) false := by
  simp only [ctlEnv] at h
  split at h
  · cases h; exact .inl rfl
  · split at h
    · cases h; exact .inr (.inl rfl)
    · split at h
      · cases h; exact .inr (.inr (.inl rfl))
      · split at h
        · cases h; exact .inr (.inr (.inr rfl))
        · cases h

theorem ctlStoreSim : StoreSim ctlStore ctlEnv where
  sig := by
    intro c sg h
    simp only [ctlStore, sigT, sigG, defQ, defF, Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨kN "P", _, tNil, tProp, tSafe, rfl, ctlEnv_P, rfl, rfl, rfl, rfl,
        by simp [RawConstInfo.isUnsafe], by simp [RawConstInfo.isPartial]⟩
    · exact ⟨kN "Q", _, tNil, tProp, tSafe, rfl, ctlEnv_Q, rfl, rfl, rfl, rfl,
        by simp [RawConstInfo.isUnsafe], by simp [RawConstInfo.isPartial]⟩
    · exact absurd h (by decide)
    · exact ⟨kN "F", _, tNil, tProp, tSafe, rfl, ctlEnv_F, rfl, rfl, rfl, rfl,
        by simp [RawConstInfo.isUnsafe], by simp [RawConstInfo.isPartial]⟩
    · exact absurd h (by decide)
    · exact ⟨kN "g", _, tConsU, cT "F", tSafe, rfl, ctlEnv_g, rfl, rfl, rfl, rfl,
        by simp [RawConstInfo.isUnsafe], by simp [RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [ctlStore, sigT, sigG, defQ, defF, Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨kN "Q", _, tNil, cT "P", tHint, _, rfl, ctlEnv_Q, rfl, rfl, rfl, rfl⟩
    · exact absurd h (by decide)
    · exact ⟨kN "F", _, tNil, tPiPP, tHint, _, rfl, ctlEnv_F, rfl, rfl, rfl, rfl⟩
    · exact absurd h (by decide)

theorem ctlConvCtx : ConvCtx ctlEnv [] .safe ctlCtx where
  fam := ctxOnlyFamHeads_cons (fam := "Local") (ctxOnlyFamHeads_cons (fam := "Local")
    (ctxOnlyFamHeads_cons (fam := "CtxSafety") ctxOnlyFamHeads_nil (by decide)) (by decide))
    (by decide)
  lparams := ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_cons_other (by decide)
    (ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_nil [])))
  safety := by
    intro f sv hm
    simp only [ctlCtx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, rfl, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rfl
  tmpSig := by
    intro f c sg hm
    simp only [ctlCtx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact absurd h (by decide)

/-- `PolyInstConv` holds in the control environment: its only universe-polymorphic constant,
`g.{u} : F`, has a type that mentions no universe, and `F : Prop`. -/
theorem ctlEnv_polyInstConv (pg : ProjGuardPolicy) :
    PolyInstConv true pg ctlEnv (fun _ => False) [] .safe where
  type := by
    intro Γ c ci ls T hc _ hne _ _ hal _
    rcases ctlEnv_lookup hc with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · simp only [RawConstInfo.type, RawConstInfo.levelParams, substLevelsRaw, List.map_nil] at hal ⊢
      cases hal with
      | const _ us _ hus =>
          cases hus
          refine ⟨.zero, ?_⟩
          have hF := TypedDefEq.constDF (ext := true) (pg := pg) (eqs := fun _ => False) (ps := [])
            (safety := .safe) (Γ := Γ) (ls := []) (ls' := []) ctlEnv_F
            ⟨fun h => by simp [RawConstInfo.isUnsafe] at h, fun h => by simp [RawConstInfo.isPartial] at h⟩
            rfl (by simp) (by simp) rfl .nil
          exact hF
  value := by
    intro Γ c ci val ls V hc _ hne hdv
    rcases ctlEnv_lookup hc with rfl | rfl | rfl | rfl
    · cases hdv
    · exact absurd rfl hne
    · exact absurd rfl hne
    · cases hdv

/-- The control context's local declarations read as `h : Q`, `f : F` (innermost first). -/
theorem ctlLocals : LocalsTr true [] (ctxLocals ctlCtx) [1, 0]
    [.cdecl (.const (kN "Q") []), .cdecl (.const (kN "F") [])] := by
  have h0 : LocalsTr true [] [(fvF, .app "cdecl" [cT "F"])] [0] [.cdecl (.const (kN "F") [])] :=
    .cdecl .nil (by simp) (by simp [cT, nmT, trTm, toKName?, toKLevelList?, kN]) rfl
  have h1 := LocalsTr.cdecl (k := 1) (A := cT "Q") (R := .const (kN "Q") []) h0 (by simp)
    (by simp [cT, nmT, trTm, toKName?, toKLevelList?, kN]) rfl
  simpa [ctlCtx, ctxLocals, localEntry?, fvH, fvF] using h1

/-- **Positive control, carried through soundness.** The kernel derivation `ctl_derive` of
`(infer (App f h) P)` means, in the context `h : Q`, `f : F` with `Q := P` and `F := P → P`, that
`f h : P` in `TypedHasType`. -/
theorem ctl_typedHasType (pg : ProjGuardPolicy) :
    TypedHasType true pg ctlEnv (fun _ => False) [] .safe
      [.cdecl (.const (kN "Q") []), .cdecl (.const (kN "F") [])]
      (.app (.bvar 1) (.bvar 0)) (.const (kN "P") []) := by
  obtain ⟨e', A', he, hA, _, _, hd⟩ :=
    typingCoreRules_sound (pg := pg) (eqs := fun _ => False) ctlStore_heads ctlStoreSim
      (ctlEnv_polyInstConv pg) ctlConvCtx ctl_derive _ _ ctlLocals
  have h1 : trTm [1, 0] 0 (.app "App" [fvF, fvH]) = some (.app (.bvar 1) (.bvar 0)) := by
    simp [trTm, fvF, fvH, freshAtom, List.idxOf?_cons]
  have h2 : trTm [1, 0] 0 (cT "P") = some (.const (kN "P") []) := by
    simp [cT, nmT, trTm, toKName?, toKLevelList?, kN]
  rw [h1] at he; rw [h2] at hA
  cases he; cases hA
  exact hd

/-- **Positive control with a universe-polymorphic head, carried through soundness.** The kernel
derivation `ctl_derive_poly` of `(infer (App g.{0} h) P)` means `g.{0} h : P` in `TypedHasType`.
The instantiation of `g`'s universe parameter goes through `PolyInstConv`. -/
theorem ctl_typedHasType_poly (pg : ProjGuardPolicy) :
    TypedHasType true pg ctlEnv (fun _ => False) [] .safe
      [.cdecl (.const (kN "Q") []), .cdecl (.const (kN "F") [])]
      (.app (.const (kN "g") [.zero]) (.bvar 0)) (.const (kN "P") []) := by
  obtain ⟨e', A', he, hA, _, _, hd⟩ :=
    typingCoreRules_sound (pg := pg) (eqs := fun _ => False) ctlStore_heads ctlStoreSim
      (ctlEnv_polyInstConv pg) ctlConvCtx ctl_derive_poly _ _ ctlLocals
  have h1 : trTm [1, 0] 0 (.app "App" [tG0, fvH]) =
      some (.app (.const (kN "g") [.zero]) (.bvar 0)) := by
    simp [trTm, tG0, tConsZ, tZero, tNil, nmT, fvH, freshAtom, List.idxOf?_cons, toKName?,
      toKLevelList?, toKLevel?, kN]
  have h2 : trTm [1, 0] 0 (cT "P") = some (.const (kN "P") []) := by
    simp [cT, nmT, trTm, toKName?, toKLevelList?, kN]
  rw [h1] at he; rw [h2] at hA
  cases he; cases hA
  exact hd

/-! Negative controls. -/

/-- Negative control: without typed rules the theory derives no typing judgment, so the
algorithmic rules of 4d are not part of it. -/
theorem no_typing_without_typed_rules {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {h : String}
    {args : List TTerm} (hh : h = "infer" ∨ h = "check-ty") :
    ¬ SDerivable (TypingTheory maxNat store []) Γ (.app h args) := by
  intro hd
  generalize hj : Term.app h args = j at hd
  cases hd with
  | assumption hm =>
      subst hj
      rcases hh with rfl | rfl <;> exact not_mem_ctx_of_head hΓ (by decide) hm
  | rule hr _ =>
      obtain ⟨r, hr', _⟩ := typing_rule_of_concl hS hr hh hj.symm
      exact List.not_mem_nil hr'

/-- The judgments that carry an algorithmic premise in 4d and 4f. -/
def algorithmicHeads : List String :=
  ["whnf", "defeq", "ensure-sort", "ensure-sort-only", "infer-only", "is-prop", "proj-type",
   "inst-pi-params", "proj-walk"]

/-- Which typing rules of 4d have an algorithmic premise (kernel-checked), and none of the typed
rules has one. -/
theorem algorithmic_premises :
    (lpRulesPart4.filter concludesTyping).map (fun r => (r.name, premsHeadsAvoid algorithmicHeads r.prems)) =
      [("ty/sort", true), ("ty/var", true), ("ty/const", true), ("ty/app", false),
       ("ty/lam", false), ("ty/pi", false), ("ty/let", false), ("ty/nat", true), ("ty/str", true),
       ("ty/proj", false), ("ty/conv", false)] ∧
    typingRules.all (fun r => premsHeadsAvoid algorithmicHeads r.prems) = true := by
  decide

/-- Negative control: in the proved fragment a literal has no type in the empty context
(`ty/nat` is not among `typingCoreRules`). -/
theorem no_literal_typing_in_core {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {n A : TTerm} :
    ¬ SDerivable (TypingTheory maxNat store typingCoreRules) [] (.app "infer" [.app "NatLit" [n], A]) := by
  intro hd
  generalize hj : Term.app "infer" [.app "NatLit" [n], A] = j at hd
  cases hd with
  | assumption hm => exact List.not_mem_nil hm
  | rule hr hp =>
      obtain ⟨r, hrm, hi⟩ := typing_rule_of_concl hS hr (.inl rfl) hj.symm
      simp only [typingCoreRules, List.mem_cons, List.not_mem_nil, or_false] at hrm
      obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hcs; rw [← hj] at hce
      · simp [hoSW, hoSWAppFrom, hoSWList] at hce
      · obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
        rw [inv_prem_nil hnil] at hps1
        have h1 := sprem_typing_lean (typingRules_concludeTyping.sublist typingCoreRules_sub)
          (by decide) (by decide) (hp _ (hps1 ▸ List.mem_cons_self))
        simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1
        rw [← hce.1, ← hce.2] at h1
        rcases var_type_sound hS ctxOnlyFamHeads_nil h1 with ⟨_, hm⟩ | ⟨_, _, hm⟩ <;>
          exact List.not_mem_nil hm
      · simp [hoSW, hoSWAppFrom, hoSWList] at hce
      · simp [hoSW, hoSWAppFrom, hoSWList] at hce
      · simp [hoSW, hoSWAppFrom, hoSWList] at hce
      · simp [hoSW, hoSWAppFrom, hoSWList] at hce
      · simp [hoSW, hoSWAppFrom, hoSWList] at hce
      · simp [hoSW, hoSWAppFrom, hoSWList] at hce

/-! ## The Prelude hypothesis is necessary: literal typing without it -/

/-- An environment with an axiom `Nat : Type` in place of the inductive. -/
def natEnv : RawEnv where
  lookup n := if n = kN "Nat" then some (.axiomInfo (kN "Nat") [] (.sort (.succ .zero)) false) else none
  quotInit := false

def tagNat : TTerm := .app "env-tag" [nmT "Nat", .app "tag-axiom" []]
def sigNat : TTerm :=
  .app "env-sig" [nmT "Nat", .app "sig" [tNil, .app "Sort" [.app "l-succ" [tZero]], tSafe]]

/-- The store of `natEnv`: `Nat` is tagged and has its signature. -/
def natStore (a : TTerm) : Prop := a = tagNat ∨ a = sigNat

/-- No literal occurs in the term. -/
def noLit : RawExpr → Bool
  | .natLit _ | .strLit _ => false
  | .app f a => noLit f && noLit a
  | .lam _ t b _ | .forallE _ t b _ => noLit t && noLit b
  | .letE _ t v b _ => noLit t && noLit v && noLit b
  | .proj _ _ s => noLit s
  | _ => true

theorem noLit_lift : ∀ (e : RawExpr) (n c : Nat), noLit (e.lift n c) = noLit e
  | .bvar i, n, c => by simp only [RawExpr.lift]; split <;> rfl
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, n, c => by simp [RawExpr.lift, noLit, noLit_lift f, noLit_lift a]
  | .lam _ t b _, n, c => by simp [RawExpr.lift, noLit, noLit_lift t, noLit_lift b]
  | .forallE _ t b _, n, c => by simp [RawExpr.lift, noLit, noLit_lift t, noLit_lift b]
  | .letE _ t v b _, n, c => by
      simp [RawExpr.lift, noLit, noLit_lift t, noLit_lift v, noLit_lift b]
  | .proj _ _ s, n, c => by simp [RawExpr.lift, noLit, noLit_lift s]

theorem noLit_inst1 {u : RawExpr} (hu : noLit u = true) :
    ∀ (e : RawExpr) (c : Nat), noLit e = true → noLit (e.inst1 u c) = true
  | .bvar i, c, _ => by
      rw [RawExpr.inst1_bvar]
      split
      · rfl
      · split
        · split
          · rw [noLit_lift]; exact hu
          · exact hu
        · rfl
  | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => h
  | .app f a, c, h => by
      simp only [noLit, Bool.and_eq_true] at h
      have e1 := noLit_inst1 hu f c h.1
      have e2 := noLit_inst1 hu a c h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, noLit, e1, e2]
  | .lam _ t b _, c, h => by
      simp only [noLit, Bool.and_eq_true] at h
      have e1 := noLit_inst1 hu t c h.1
      have e2 := noLit_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, noLit, e1, e2]
  | .forallE _ t b _, c, h => by
      simp only [noLit, Bool.and_eq_true] at h
      have e1 := noLit_inst1 hu t c h.1
      have e2 := noLit_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, noLit, e1, e2]
  | .letE _ t v b _, c, h => by
      simp only [noLit, Bool.and_eq_true] at h
      have e1 := noLit_inst1 hu t c h.1.1
      have e2 := noLit_inst1 hu v c h.1.2
      have e3 := noLit_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2 e3
      simp [RawExpr.inst1, RawExpr.instRev, noLit, e1, e2, e3]
  | .proj _ _ s, c, h => by
      simp only [noLit] at h
      have e1 := noLit_inst1 hu s c h
      simp only [RawExpr.inst1] at e1
      simp [RawExpr.inst1, RawExpr.instRev, noLit, e1]

theorem noLit_substLevelsRaw (ps : List KName) (ls : List KLevel) :
    ∀ e : RawExpr, noLit (substLevelsRaw ps ls e) = noLit e
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => by simp [substLevelsRaw, noLit, noLit_substLevelsRaw ps ls f, noLit_substLevelsRaw ps ls a]
  | .lam _ t b _ => by simp [substLevelsRaw, noLit, noLit_substLevelsRaw ps ls t, noLit_substLevelsRaw ps ls b]
  | .forallE _ t b _ => by
      simp [substLevelsRaw, noLit, noLit_substLevelsRaw ps ls t, noLit_substLevelsRaw ps ls b]
  | .letE _ t v b _ => by
      simp [substLevelsRaw, noLit, noLit_substLevelsRaw ps ls t, noLit_substLevelsRaw ps ls v,
        noLit_substLevelsRaw ps ls b]
  | .proj _ _ s => by simp [substLevelsRaw, noLit, noLit_substLevelsRaw ps ls s]

/-- No literal occurs in the local declaration. -/
def declNoLit : RawLocalDecl → Bool
  | .cdecl t => noLit t
  | .ldecl t v => noLit t && noLit v

theorem lookupTy_noLit {Γ : List RawLocalDecl} {i : Nat} {A : RawExpr} (h : LocalTyLookup Γ i A) :
    Γ.all declNoLit = true → noLit A = true := by
  induction h with
  | zeroC => intro hΓ; simp only [List.all_cons, declNoLit, Bool.and_eq_true] at hΓ; rw [noLit_lift]; exact hΓ.1
  | zeroL => intro hΓ; simp only [List.all_cons, declNoLit, Bool.and_eq_true] at hΓ; rw [noLit_lift]; exact hΓ.1.1
  | succ _ ih => intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ; rw [noLit_lift]; exact ih hΓ.2

theorem lookupVal_noLit {Γ : List RawLocalDecl} {i : Nat} {v A : RawExpr}
    (h : LocalValLookup Γ i v A) : Γ.all declNoLit = true → noLit v = true ∧ noLit A = true := by
  induction h with
  | zero =>
      intro hΓ; simp only [List.all_cons, declNoLit, Bool.and_eq_true] at hΓ
      rw [noLit_lift, noLit_lift]; exact ⟨hΓ.1.2, hΓ.1.1⟩
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [noLit_lift, noLit_lift]; exact ih hΓ.2

theorem natEnv_lookup {c : KName} {ci : RawConstInfo} (h : natEnv.lookup c = some ci) :
    c = kN "Nat" ∧ ci = .axiomInfo (kN "Nat") [] (.sort (.succ .zero)) false := by
  simp only [natEnv] at h
  split at h
  · next hc => cases h; exact ⟨hc, rfl⟩
  · cases h

/-- In `natEnv` (no equations), no derivable judgment of `TypedDefEq` mentions a literal: every rule
that introduces one needs the canonical inductive `Nat` or `String`. -/
theorem natEnv_noLit {ext : Bool} {pg : ProjGuardPolicy} {ps : List KName} {safety : Safety}
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr}
    (H : TypedDefEq ext pg natEnv (fun _ => False) ps safety Γ e₁ e₂ A) :
    Γ.all declNoLit = true → noLit e₁ = true ∧ noLit e₂ = true ∧ noLit A = true := by
  induction H with
  | bvar hl => intro hΓ; exact ⟨rfl, rfl, lookupTy_noLit hl hΓ⟩
  | symm _ ih => intro hΓ; obtain ⟨a, b, c⟩ := ih hΓ; exact ⟨b, a, c⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | constDF hc =>
      intro _
      obtain ⟨-, rfl⟩ := natEnv_lookup hc
      exact ⟨rfl, rfl, by rw [noLit_substLevelsRaw]; rfl⟩
  | appDF _ _ ihf iha =>
      intro hΓ
      obtain ⟨hf, hf', hfa⟩ := ihf hΓ
      obtain ⟨ha, ha', _⟩ := iha hΓ
      simp only [noLit, Bool.and_eq_true] at hfa
      exact ⟨by simp [noLit, hf, ha], by simp [noLit, hf', ha'], noLit_inst1 ha _ 0 hfa.2⟩
  | lamDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, declNoLit, hA, hΓ])
      exact ⟨by simp [noLit, hA, hb], by simp [noLit, hA', hb'], by simp [noLit, hA, hB]⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', _⟩ := ihb (by simp [List.all_cons, declNoLit, hA, hΓ])
      exact ⟨by simp [noLit, hA, hb], by simp [noLit, hA', hb'], rfl⟩
  | defeqDF _ _ ihAB ihe => intro hΓ; exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe iha =>
      intro hΓ
      obtain ⟨ha, _, hA⟩ := iha hΓ
      obtain ⟨he, _, hB⟩ := ihe (by simp [List.all_cons, declNoLit, hA, hΓ])
      exact ⟨by simp [noLit, hA, he, ha], noLit_inst1 ha _ 0 he, noLit_inst1 ha _ 0 hB⟩
  | eta _ ih =>
      intro hΓ
      obtain ⟨he, _, hP⟩ := ih hΓ
      simp only [noLit, Bool.and_eq_true] at hP
      exact ⟨by simp [noLit, noLit_lift, hP.1, he], he, by simp [noLit, hP.1, hP.2]⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | delta hc _ hdv =>
      intro _
      obtain ⟨-, rfl⟩ := natEnv_lookup hc
      cases hdv
  | extra hdf => exact hdf.elim
  | bvarZeta _ hl => intro hΓ; exact ⟨rfl, (lookupVal_noLit hl hΓ).1, (lookupVal_noLit hl hΓ).2⟩
  | letDF _ _ _ _ ihA ihv ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hv, hv', _⟩ := ihv hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, declNoLit, hA, hv, hΓ])
      exact ⟨by simp [noLit, hA, hv, hb], by simp [noLit, hA', hv', hb'], noLit_inst1 hv _ 0 hB⟩
  | zeta _ _ _ ihv ihb =>
      intro hΓ
      obtain ⟨hv, _, hA⟩ := ihv hΓ
      obtain ⟨hb, _, hB⟩ := ihb (by simp [List.all_cons, declNoLit, hA, hv, hΓ])
      exact ⟨by simp [noLit, hA, hv, hb], noLit_inst1 hv _ 0 hb, noLit_inst1 hv _ 0 hB⟩
  | natLitDF _ hnat =>
      intro _
      have := (natEnv_lookup hnat).2
      cases this
  | strLitDF _ hstr =>
      intro _
      obtain ⟨_, hci, _⟩ := hstr
      have := (natEnv_lookup hci).1
      simp [KName.stringName, KName.mkSimple, kN] at this
  | quotLiftBeta _ hq => intro _; exact absurd hq.1 (by simp [natEnv])
  | projDF _ hl =>
      intro _
      have := (natEnv_lookup hl).2
      cases this
  | projBeta _ hl =>
      intro _
      have := (natEnv_lookup hl).2
      cases this
  | structEta _ hl =>
      intro _
      have := (natEnv_lookup hl).2
      cases this

theorem natStore_heads : StoreHeadsOnly natStore := by
  intro a ha
  simp only [natStore, tagNat, sigNat] at ha
  rcases ha with rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem natStoreSim : StoreSim natStore natEnv where
  sig := by
    intro c sg h
    simp only [natStore, tagNat, sigNat, Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    · exact absurd h (by decide)
    · exact ⟨kN "Nat", .axiomInfo (kN "Nat") [] (.sort (.succ .zero)) false, tNil,
        .app "Sort" [.app "l-succ" [tZero]], tSafe, rfl, by simp [natEnv], rfl, rfl, rfl, rfl,
        by simp [RawConstInfo.isUnsafe], by simp [RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [natStore, tagNat, sigNat, Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

theorem natEnv_mono : ∀ c ci, natEnv.lookup c = some ci → ci.levelParams = [] := by
  intro c ci h
  obtain ⟨-, rfl⟩ := natEnv_lookup h
  rfl

theorem natConvCtx : ConvCtx natEnv [] .safe [] :=
  ⟨ctxOnlyFamHeads_nil, ctxLParamsIn_nil [], fun h => (List.not_mem_nil h).elim,
    fun h => (List.not_mem_nil h).elim⟩

/-- With `ty/nat` installed, the kernel types the literal `0` at the axiom `Nat`. -/
theorem nat_derive :
    SDerivable (TypingTheory 0 natStore typingLitRules) []
      (.app "infer" [.app "NatLit" [.code 0], cT "Nat"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ List.mem_cons_self)) (r := tyNat)
    (vs := [.app "tag-axiom" [], .code 0]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil)
    (prems_cons (.req (SDerivable.rule (r := (⟨[], tagNat⟩ : ScopedInst String TTerm))
      (PaperTheory.storeFact (Or.inl (Or.inl rfl))) prems_nil)) prems_nil) rfl

/-- **Negative control: the Prelude hypothesis is necessary.** `natEnv` declares `Nat` as an
axiom, so `PreludeLiterals` fails there; every other hypothesis of `typingLitRules_sound` holds for
`natStore` and `natEnv`, the kernel derives `(infer (NatLit 0) e-Nat)` for a numeral payload, and
the literal has no type in `TypedDefEq`: `natLitDF` asks for the Prelude's inductive `Nat` where
`ty/nat` only asks for `Nat` to be declared. -/
theorem tyNat_gap_witness (pg : ProjGuardPolicy) :
    ¬ PreludeLiterals natEnv .safe ∧
    StoreHeadsOnly natStore ∧ StoreSim natStore natEnv ∧
    PolyInstConv true pg natEnv (fun _ => False) [] .safe ∧ ConvCtx natEnv [] .safe [] ∧
    SDerivable (TypingTheory 0 natStore typingLitRules) []
      (.app "infer" [.app "NatLit" [.code 0], cT "Nat"]) ∧
    litsOk (.app "NatLit" [.code 0]) = true ∧
    ¬ TypingMeaning pg natEnv (fun _ => False) [] .safe [] (.app "NatLit" [.code 0]) (cT "Nat") := by
  refine ⟨fun h => ?_, natStore_heads, natStoreSim, PolyInstConv.of_monomorphic natEnv_mono,
    natConvCtx, nat_derive, by decide, fun h => ?_⟩
  · have := h.nat
    simp [natEnv, natPreludeInfo, kN, KName.natName, KName.mkSimple] at this
  · obtain ⟨e', A', he, _, _, _, hd⟩ := h [] [] .nil
    have h0 : trTm [] 0 (.app "NatLit" [.code 0]) = some (.natLit 0) := by simp [trTm, toNat?]
    rw [h0] at he; cases he
    exact absurd (natEnv_noLit hd rfl).1 (by decide)

/-! ## Literals in an environment whose literal types are the Prelude's

`litEnv` declares `Nat` as the Prelude's inductive type with its two constructors, and `Char`,
`Char.ofNat`, `List`, `List.nil`, `List.cons`, `String` and `String.ofList` as axioms with their
Prelude signatures. It satisfies `PreludeLiterals` and `PolyInstConv`; its universe-polymorphic
constants are `List`, `List.nil` and `List.cons`. -/

def uL : KName := kN "u"

/-- `List.{u} : Type u → Type u`. -/
def listTyU : RawExpr :=
  .forallE (kN "α") (.sort (.succ (.param uL))) (.sort (.succ (.param uL))) .default

/-- `List.nil.{u} : {α : Type u} → List α`. -/
def listNilTyU : RawExpr :=
  .forallE (kN "α") (.sort (.succ (.param uL)))
    (.app (.const KName.listName [.param uL]) (.bvar 0)) .implicit

/-- `List.cons.{u} : {α : Type u} → α → List α → List α`. -/
def listConsTyU : RawExpr :=
  .forallE (kN "α") (.sort (.succ (.param uL)))
    (.forallE (kN "head") (.bvar 0)
      (.forallE (kN "tail") (.app (.const KName.listName [.param uL]) (.bvar 1))
        (.app (.const KName.listName [.param uL]) (.bvar 2)) .default) .default) .implicit

def natZeroInfo : RawConstInfo :=
  .ctorInfo KName.natZeroName [] (.const KName.natName []) KName.natName 0 0 0 false
def natSuccInfo : RawConstInfo :=
  .ctorInfo KName.natSuccName []
    (.forallE (kN "n") (.const KName.natName []) (.const KName.natName []) .default)
    KName.natName 1 0 1 false
def charInfo : RawConstInfo := .axiomInfo KName.charName [] (.sort (.succ .zero)) false
def charOfNatInfo : RawConstInfo :=
  .axiomInfo KName.charOfNat []
    (.forallE (kN "n") (.const KName.natName []) (.const KName.charName []) .default) false
def listInfo : RawConstInfo := .axiomInfo KName.listName [uL] listTyU false
def listNilInfo : RawConstInfo := .axiomInfo KName.listNilName [uL] listNilTyU false
def listConsInfo : RawConstInfo := .axiomInfo KName.listConsName [uL] listConsTyU false
def stringInfo : RawConstInfo := .axiomInfo KName.stringName [] (.sort (.succ .zero)) false
def stringOfListInfo : RawConstInfo :=
  .axiomInfo KName.stringOfList []
    (.forallE (kN "data") listCharTy (.const KName.stringName []) .default) false

def litEnv : RawEnv where
  lookup n :=
    if n = KName.natName then some natPreludeInfo
    else if n = KName.natZeroName then some natZeroInfo
    else if n = KName.natSuccName then some natSuccInfo
    else if n = KName.charName then some charInfo
    else if n = KName.charOfNat then some charOfNatInfo
    else if n = KName.listName then some listInfo
    else if n = KName.listNilName then some listNilInfo
    else if n = KName.listConsName then some listConsInfo
    else if n = KName.stringName then some stringInfo
    else if n = KName.stringOfList then some stringOfListInfo
    else none
  quotInit := false

theorem litEnv_lookup {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) :
    ci = natPreludeInfo ∨ ci = natZeroInfo ∨ ci = natSuccInfo ∨ ci = charInfo ∨
      ci = charOfNatInfo ∨ ci = listInfo ∨ ci = listNilInfo ∨ ci = listConsInfo ∨
      ci = stringInfo ∨ ci = stringOfListInfo := by
  simp only [litEnv] at h
  split at h
  · cases h; exact .inl rfl
  split at h
  · cases h; exact .inr (.inl rfl)
  split at h
  · cases h; exact .inr (.inr (.inl rfl))
  split at h
  · cases h; exact .inr (.inr (.inr (.inl rfl)))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr (.inl rfl))))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))
  cases h

/-- **Positive control for the hypothesis:** `litEnv` satisfies `PreludeLiterals`. -/
theorem litEnv_prelude : PreludeLiterals litEnv .safe where
  nat := rfl
  natZero := ⟨natZeroInfo, rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl⟩
  natSucc := ⟨kN "n", .default, natSuccInfo, rfl,
    ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl⟩
  char := ⟨charInfo, rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl⟩
  charOfNat := ⟨kN "n", .default, charOfNatInfo, rfl,
    ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl⟩
  listNil := ⟨uL, kN "α", .implicit, listNilInfo, rfl,
    ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl⟩
  listCons := ⟨uL, kN "α", kN "head", kN "tail", .implicit, .default, .default, listConsInfo,
    rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl⟩
  string := ⟨stringInfo, rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  stringOfList := ⟨kN "data", .default, stringOfListInfo, rfl,
    ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl⟩

/-- `List.{l} a : Type l` for `a : Type l`, at level-equivalent instantiations. -/
theorem litEnv_listApp (pg : ProjGuardPolicy) {Γ : List RawLocalDecl} {l l' : KLevel}
    {a a' : RawExpr} (hl : Level.paramsInScope [] l = true) (hl' : Level.paramsInScope [] l' = true)
    (hsem : Level.SemEq l l')
    (ha : TypedDefEq true pg litEnv (fun _ => False) [] .safe Γ a a' (.sort (.succ l))) :
    TypedDefEq true pg litEnv (fun _ => False) [] .safe Γ (.app (.const KName.listName [l]) a)
      (.app (.const KName.listName [l']) a') (.sort (.succ l)) := by
  have hc := TypedDefEq.constDF (ext := true) (pg := pg) (E := litEnv) (eqs := fun _ => False)
    (ps := []) (safety := .safe) (Γ := Γ) (ls := [l]) (ls' := [l']) (c := KName.listName)
    (ci := listInfo) rfl
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide) (by simpa using hl)
    (by simpa using hl') rfl (.cons hsem .nil)
  simp only [listInfo, RawConstInfo.levelParams, RawConstInfo.type, listTyU, substLevelsRaw,
    substLevelRaw, Level.lookupParam, beq_self_eq_true, ↓reduceIte, Option.getD_some] at hc
  exact .appDF hc ha

/-- `litEnv`'s universe-polymorphic constants convert at level-equivalent instantiations. -/
theorem litEnv_polyInstConv (pg : ProjGuardPolicy) :
    PolyInstConv true pg litEnv (fun _ => False) [] .safe where
  type := by
    intro Γ c ci ls T hc _ hne hls hlen hal hs
    rcases litEnv_lookup hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · match ls, hlen, hls, hal with
      | [l], _, hls, hal =>
        have hl : Level.paramsInScope [] l = true := hls l List.mem_cons_self
        have hsl : Level.paramsInScope [] (.succ l) = true := by
          simpa [Level.paramsInScope] using hl
        simp only [listInfo, RawConstInfo.levelParams, RawConstInfo.type, listTyU, substLevelsRaw,
          substLevelRaw, Level.lookupParam, beq_self_eq_true, ↓reduceIte,
          Option.getD_some] at hal ⊢
        cases hal with
        | forallE _ _ _ _ hdom hbody =>
          cases hdom with
          | sort _ _ h1 =>
            cases hbody with
            | sort _ _ h2 =>
              simp only [exprLevelsInScope, Bool.and_eq_true] at hs
              exact ⟨_, .forallEDF (.sortDF hsl hs.1 (fun ρ => (h1 ρ).symm))
                (.sortDF hsl hs.2 (fun ρ => (h2 ρ).symm))⟩
      | [], hlen, _, _ => simp [listInfo, RawConstInfo.levelParams] at hlen
      | _ :: _ :: _, hlen, _, _ => simp [listInfo, RawConstInfo.levelParams] at hlen
    · match ls, hlen, hls, hal with
      | [l], _, hls, hal =>
        have hl : Level.paramsInScope [] l = true := hls l List.mem_cons_self
        have hsl : Level.paramsInScope [] (.succ l) = true := by
          simpa [Level.paramsInScope] using hl
        simp only [listNilInfo, RawConstInfo.levelParams, RawConstInfo.type, listNilTyU,
          substLevelsRaw, substLevelRaw, Level.lookupParam, beq_self_eq_true, ↓reduceIte,
          Option.getD_some, List.map_cons, List.map_nil] at hal ⊢
        cases hal with
        | forallE _ _ _ _ hdom hbody =>
          cases hdom with
          | sort _ _ h1 =>
            cases hbody with
            | app hf ha =>
              cases hf with
              | const _ _ _ hus =>
                cases hus with
                | cons h2 hnil =>
                  cases hnil
                  cases ha
                  simp only [exprLevelsInScope, List.all_cons, List.all_nil, Bool.and_true,
                    Bool.and_eq_true] at hs
                  exact ⟨_, .forallEDF (.sortDF hsl hs.1 (fun ρ => (h1 ρ).symm))
                    (litEnv_listApp pg hl hs.2 (fun ρ => (h2 ρ).symm) (.bvar .zeroC))⟩
      | [], hlen, _, _ => simp [listNilInfo, RawConstInfo.levelParams] at hlen
      | _ :: _ :: _, hlen, _, _ => simp [listNilInfo, RawConstInfo.levelParams] at hlen
    · match ls, hlen, hls, hal with
      | [l], _, hls, hal =>
        have hl : Level.paramsInScope [] l = true := hls l List.mem_cons_self
        have hsl : Level.paramsInScope [] (.succ l) = true := by
          simpa [Level.paramsInScope] using hl
        simp only [listConsInfo, RawConstInfo.levelParams, RawConstInfo.type, listConsTyU,
          substLevelsRaw, substLevelRaw, Level.lookupParam, beq_self_eq_true, ↓reduceIte,
          Option.getD_some, List.map_cons, List.map_nil] at hal ⊢
        cases hal with
        | forallE _ _ _ _ hdom hb1 =>
          cases hdom with
          | sort _ _ h1 =>
            cases hb1 with
            | forallE _ _ _ _ hd2 hb2 =>
              cases hd2
              cases hb2 with
              | forallE _ _ _ _ hd3 hb3 =>
                cases hd3 with
                | app hf3 ha3 =>
                  cases hf3 with
                  | const _ _ _ hus3 =>
                    cases hus3 with
                    | cons h3 hn3 =>
                      cases hn3
                      cases ha3
                      cases hb3 with
                      | app hf4 ha4 =>
                        cases hf4 with
                        | const _ _ _ hus4 =>
                          cases hus4 with
                          | cons h4 hn4 =>
                            cases hn4
                            cases ha4
                            simp only [exprLevelsInScope, List.all_cons, List.all_nil,
                              Bool.and_true, Bool.true_and, Bool.and_eq_true] at hs
                            exact ⟨_, .forallEDF (.sortDF hsl hs.1 (fun ρ => (h1 ρ).symm))
                              (.forallEDF (.bvar .zeroC)
                                (.forallEDF
                                  (litEnv_listApp pg hl hs.2.1 (fun ρ => (h3 ρ).symm)
                                    (.bvar (.succ .zeroC)))
                                  (litEnv_listApp pg hl hs.2.2 (fun ρ => (h4 ρ).symm)
                                    (.bvar (.succ (.succ .zeroC))))))⟩
      | [], hlen, _, _ => simp [listConsInfo, RawConstInfo.levelParams] at hlen
      | _ :: _ :: _, hlen, _, _ => simp [listConsInfo, RawConstInfo.levelParams] at hlen
    · exact absurd rfl hne
    · exact absurd rfl hne
  value := by
    intro Γ c ci val ls V hc _ hne hdv
    rcases litEnv_lookup hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hdv

def tagAx : TTerm := .app "tag-axiom" []
def tagOf (nm : TTerm) : TTerm := .app "env-tag" [nm, tagAx]
def nmT2 (a b : String) : TTerm := .app "nm-str" [nmT a, .str b]

/-- The store of `litEnv`: the tags `ty/nat` and `ty/str` ask for. -/
def litStore (a : TTerm) : Prop :=
  a = tagOf (nmT "Nat") ∨ a = tagOf (nmT "String") ∨ a = tagOf (nmT2 "Char" "ofNat") ∨
    a = tagOf (nmT2 "String" "ofList")

abbrev LitTheory := TypingTheory 0 litStore typingLitRules

theorem litStore_heads : StoreHeadsOnly litStore := by
  intro a ha
  simp only [litStore, tagOf] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem litStoreSim : StoreSim litStore litEnv where
  sig := by
    intro c sg h
    simp [litStore, tagOf] at h
  defn := by
    intro c info h
    simp [litStore, tagOf] at h

theorem litConvCtx : ConvCtx litEnv [] .safe [] :=
  ⟨ctxOnlyFamHeads_nil, ctxLParamsIn_nil [], fun h => (List.not_mem_nil h).elim,
    fun h => (List.not_mem_nil h).elim⟩

theorem lit_store_fact {a : TTerm} (h : litStore a) : SDerivable LitTheory [] a :=
  SDerivable.rule (R := LitTheory) (r := (⟨[], a⟩ : ScopedInst String TTerm))
    (PaperTheory.storeFact (Or.inl h)) prems_nil

/-- `(infer (NatLit n) e-Nat)` by `ty/nat`, for every integer code `n`. -/
theorem lit_derive_nat (n : Int) :
    SDerivable LitTheory [] (.app "infer" [.app "NatLit" [.code n], cT "Nat"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ List.mem_cons_self)) (r := tyNat)
    (vs := [tagAx, .code n]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) rfl)
    (.cons .atom .nil) (prems_cons (.req (lit_store_fact (Or.inl rfl))) prems_nil) rfl

/-- `(infer (StrLit "a") e-String)` by `ty/str`. -/
theorem lit_derive_str :
    SDerivable LitTheory [] (.app "infer" [.app "StrLit" [mkCharList ['a']], cT "String"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (r := tyStr) (vs := [tagAx, tagAx, tagAx, mkCharList ['a']]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (lit_store_fact (Or.inr (Or.inl rfl))))
      (prems_cons (.req (lit_store_fact (Or.inr (Or.inr (Or.inl rfl)))))
        (prems_cons (.req (lit_store_fact (Or.inr (Or.inr (Or.inr rfl))))) prems_nil))) rfl

/-- **Positive control, carried through soundness.** The kernel's derivations of
`(infer (NatLit 2) e-Nat)` and `(infer (StrLit "a") e-String)` mean, in the empty context of
`litEnv`, that `2 : Nat` and `"a" : String` in `TypedHasType`. -/
theorem lit_typedHasType (pg : ProjGuardPolicy) :
    TypedHasType true pg litEnv (fun _ => False) [] .safe [] (.natLit 2)
      (.const KName.natName []) ∧
    TypedHasType true pg litEnv (fun _ => False) [] .safe [] (.strLit (String.ofList ['a']))
      (.const KName.stringName []) := by
  constructor
  · obtain ⟨e', A', he, hA, _, _, hd⟩ :=
      typingLitRules_sound (pg := pg) (eqs := fun _ => False) litStore_heads litStoreSim
        (litEnv_polyInstConv pg) litEnv_prelude litConvCtx (lit_derive_nat 2) (by decide)
        [] [] .nil
    have h1 : trTm [] 0 (.app "NatLit" [.code 2]) = some (.natLit 2) := by simp [trTm, toNat?]
    have h2 : trTm [] 0 (cT "Nat") = some (.const KName.natName []) := by
      simp [cT, nmT, trTm, toKName?, toKLevelList?, KName.natName, KName.mkSimple]
    rw [h1] at he; rw [h2] at hA
    cases he; cases hA
    exact hd
  · obtain ⟨e', A', he, hA, _, _, hd⟩ :=
      typingLitRules_sound (pg := pg) (eqs := fun _ => False) litStore_heads litStoreSim
        (litEnv_polyInstConv pg) litEnv_prelude litConvCtx lit_derive_str (by decide) [] [] .nil
    have h1 : trTm [] 0 (.app "StrLit" [mkCharList ['a']]) =
        some (.strLit (String.ofList ['a'])) := by simp [trTm, toCharList?_mkCharList]
    have h2 : trTm [] 0 (cT "String") = some (.const KName.stringName []) := by
      simp [cT, nmT, trTm, toKName?, toKLevelList?, KName.stringName, KName.mkSimple]
    rw [h1] at he; rw [h2] at hA
    cases he; cases hA
    exact hd

/-- **Negative control: the literal's payload must decode.** In `litEnv`, which satisfies
`PreludeLiterals` and every other hypothesis of `typingLitRules_sound`, `ty/nat` also derives
`(infer (NatLit -1) e-Nat)`: its premise asks for the tag of `Nat`, never for the payload. `-1` is
no numeral, the literal has no translation and `TypingMeaning` fails, so the soundness theorems
with literals ask for `litsOk`. -/
theorem malformed_literal_witness (pg : ProjGuardPolicy) :
    PreludeLiterals litEnv .safe ∧ StoreHeadsOnly litStore ∧ StoreSim litStore litEnv ∧
    PolyInstConv true pg litEnv (fun _ => False) [] .safe ∧ ConvCtx litEnv [] .safe [] ∧
    SDerivable (TypingTheory 0 litStore typingLitRules) []
      (.app "infer" [.app "NatLit" [.code (-1)], cT "Nat"]) ∧
    litsOk (.app "NatLit" [.code (-1)]) = false ∧
    ¬ TypingMeaning pg litEnv (fun _ => False) [] .safe [] (.app "NatLit" [.code (-1)])
      (cT "Nat") := by
  refine ⟨litEnv_prelude, litStore_heads, litStoreSim, litEnv_polyInstConv pg, litConvCtx,
    lit_derive_nat (-1), by decide, fun h => ?_⟩
  obtain ⟨e', A', he, _⟩ := h [] [] .nil
  simp [trTm, toNat?] at he

end Controls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTyping
