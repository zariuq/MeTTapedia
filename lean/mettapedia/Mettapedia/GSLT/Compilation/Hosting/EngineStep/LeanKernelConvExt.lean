module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypingProj
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
import Lean4Lean.Theory.Typing.Meta

/-!
# Lean's Extension Conversions for the Typed Conversion of `LeanKernel.tcalc` (§4g)

The typed conversion `(conv t s A)` of §4g (`LeanKernelConv`) transcribes lean4lean's typed
definitional equality and Lean's `let`. The typed specification `TypedDefEq` has seven more
constructors for Lean's extensions: `extra` (environment equations), `natLitDF`, `strLitDF`,
`quotLiftBeta`, `projDF`, `projBeta` and `structEta`. This module states the conversion rules that
transcribe the last six in the kernel's own syntax, reading the store tables and helper relations
of the hosted kernel, decodes them with the kernel's reader, and proves them sound through the
translation of `LeanKernelConv.conv_sound` (`convExt_sound`). The first does not map onto the
kernel's tables (§10).

* **The text.** `convExtText` is the rule block in the kernel's syntax. A build-time `#guard`
  runs the kernel's reader on it and checks that it decodes to `convExtRules` and the projection
  walk `projWalkRules`.
* **Literals.** `natLitDF` has the two cases of `natLitToRaw`, and the kernel has no single
  relation computing them (the rewrite `NatZero` gives zero, the host relation `Nat.succ` the
  successor case), so it is transcribed by two rules, `cv/natzero` and `cv/natsucc`. Both read the
  store's entry for `Nat`, which must be the Prelude's. `cv/strlit` reads the kernel's expansion
  `str-to-expr` and the declaration of `String`.
* **Quotients.** `cv/quot` is `quotLiftBeta`: the kernel's `quot-ready` tells that the four
  quotient constants are registered; the store simulation `StoreQuotSim` reads that as the
  canonical installation `QuotInstalled`.
* **Projections.** `cv/proj` is `projDF` under the policy of Lean's kernel (`semEqZero`): it walks
  the constructor's type over the parameters (`cvp-params`) and over the earlier fields, each
  instantiated with its projection (`cvp-walk`). `cv/projbeta` is `projBeta`. Both read the store's
  inductive and constructor entries (`StoreIndSim`); neither re-checks safety, which is checked
  where constants are typed. For a universe-polymorphic structure, `cv/proj` needs
  `PolyInstTele`.
* **Structure eta.** `cv/structeta` is `structEta`: for an inductive type with one constructor, no
  index and the recursive flag off in the store's entry, a term of the type applied to its
  parameters converts with the constructor applied to the parameters and to the term's
  projections, which the kernel's `build-projs` lists.
* **Lean terms.** A string literal of the kernel carries a list of numerals; one that is not a
  list of Unicode scalar values is no Lean term and has no translation. The soundness theorem is
  stated for derivations whose conversions relate terms with decodable literals
  (`ConvExtTheory`); without that restriction it fails (`StrCtl.strSurrogate`).
* **Controls** (§9). Each rule fires on a real pattern and the derivation is carried through
  soundness: `1 ≡ Nat.succ 0` (`Ctl.lit1_typed`), `"a"` and its expansion (`StrCtl.strA_typed`),
  `Quot.lift f h (Quot.mk r a) ≡ f a` (`QuotCtl.quot_typed`), `s.1` for a local `s`
  (`Ctl.projLocal_typed`), `(S.mk P).1 ≡ P` (`Ctl.projBeta_typed`) and `x ≡ ⟨x.1, x.2⟩` for a
  two-field structure (`EtaCtl.eta_typed`). Each refuses a wrong instance: no literal without the
  Prelude's `Nat`, `2` is not the successor of `0`, no quotient computation before the quotient is
  initialized, `Nat` has no projections, a structure with one field has no second projection, and
  no structure eta for an inductive type with two constructors, with an index or recursive.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConvExt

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

/-! ## 1. The text and its decoded rules -/

/-- The notations of `LeanKernel.tcalc` that the text uses, verbatim from its notation block. -/
def convExtNotationText : String :=
"(notation nm-Nat            (nm-str nm-anon \"Nat\"))
(notation nm-Nat-zero       (nm-str (nm-str nm-anon \"Nat\") \"zero\"))
(notation nm-Nat-succ       (nm-str (nm-str nm-anon \"Nat\") \"succ\"))
(notation nm-String         (nm-str nm-anon \"String\"))
(notation nm-Quot-mk        (nm-str (nm-str nm-anon \"Quot\") \"mk\"))
(notation nm-Quot-lift      (nm-str (nm-str nm-anon \"Quot\") \"lift\"))
(notation e-Nat             (Const nm-Nat nil))
(notation e-Nat-zero        (Const nm-Nat-zero nil))
(notation e-Nat-succ        (Const nm-Nat-succ nil))
(notation e-String          (Const nm-String nil))
"

/-- Lean's extension conversions, appended to §4g of `LeanKernel.tcalc` (not yet installed in the
kernel file). -/
def convExtText : String :=
";; 4g (extensions). Lean's extension conversions, each a typed law over the store tables.
;;     A literal and its constructor form: the store's Nat must be the Prelude's.
(infer cv/natzero
  (env-ind nm-Nat (ind-entry (ihdr nm-Nat nil (Sort (l-succ l-zero))) (ind-counts 0 0 0)
    (imeta (cons nm-Nat nil) (cons nm-Nat-zero (cons nm-Nat-succ nil)) (ind-flags tt ff ff))))
  (conv e-Nat-zero e-Nat-zero e-Nat)
  --- (conv (NatLit 0) e-Nat-zero e-Nat))
(infer cv/natsucc
  (env-ind nm-Nat (ind-entry (ihdr nm-Nat nil (Sort (l-succ l-zero))) (ind-counts 0 0 0)
    (imeta (cons nm-Nat nil) (cons nm-Nat-zero (cons nm-Nat-succ nil)) (ind-flags tt ff ff))))
  (Nat.succ $k $n)
  (conv (App e-Nat-succ (NatLit $k)) (App e-Nat-succ (NatLit $k)) e-Nat)
  --- (conv (NatLit $n) (App e-Nat-succ (NatLit $k)) e-Nat))
(infer cv/strlit
  (const-sig nm-String (sig $ps $T $csaf)) (cur-safety unit $saf) (safety-ok $csaf $saf)
  (str-to-expr $cs $e)
  (conv $e $e e-String)
  --- (conv (StrLit $cs) $e e-String))
;;     Quotient computation: lift of a Quot.mk, once the quotient is initialized.
(infer cv/quot
  (quot-ready unit tt) (lvl-ok $u) (lvl-ok $v)
  (conv (App (App (App (App (App (App (Const nm-Quot-lift (cons $u (cons $v nil))) $A) $R) $B) $f) $h)
             (App (App (App (Const nm-Quot-mk (cons $u nil)) $A) $R) $a))
        (App (App (App (App (App (App (Const nm-Quot-lift (cons $u (cons $v nil))) $A) $R) $B) $f) $h)
             (App (App (App (Const nm-Quot-mk (cons $u nil)) $A) $R) $a))
        $B)
  (conv (App $f $a) (App $f $a) $B)
  --- (conv (App (App (App (App (App (App (Const nm-Quot-lift (cons $u (cons $v nil))) $A) $R) $B) $f) $h)
                  (App (App (App (Const nm-Quot-mk (cons $u nil)) $A) $R) $a))
            (App $f $a) $B))
;;     Projection of a constructor application of a single-constructor inductive type.
(infer cv/projbeta
  (env-ind $I (ind-entry (ihdr $I $_ $_) (ind-counts $np $_ $_) (imeta $_ (cons $c nil) $_)))
  (env-ctor $c (ctor-entry (ihdr $c $_ $_) $I (cinfo 0 (pair $np $nf) $_)))
  (Nat.succ $i $i1) (Nat.ble $i1 $nf tt)
  (e-spine $e nil (Const $c $us) $args)
  (Nat.add $np $nf $na) (list-len $args $na)
  (Nat.add $np $i $pos) (list-nth $args $pos (some $val))
  (conv (Proj $I $i $e) (Proj $I $i $e) $T)
  (conv $val $val $T)
  --- (conv (Proj $I $i $e) $val $T))
;;     Structure eta. For an inductive type with one constructor, no index and no recursive
;;     occurrence in its block, a term of the type applied to its parameters is the constructor
;;     applied to those parameters and to the term's projections (build-projs), as many as the
;;     constructor has fields.
(infer cv/structeta
  (env-ind $I (ind-entry (ihdr $I $_ $_) (ind-counts $np 0 $_)
    (imeta $_ (cons $c nil) (ind-flags ff $_ $_))))
  (env-ctor $c (ctor-entry (ihdr $c $_ $_) $I (cinfo 0 (pair $np $nf) $_)))
  (e-spine $T nil (Const $I $us) $ps) (list-len $ps $np)
  (build-projs $I $e 0 $nf $fs) (list-app $ps $fs $as)
  (e-mk-apps (Const $c $us) $as $s)
  (conv $e $e $T)
  (conv $s $s $T)
  --- (conv $e $s $T))
;;     Projection congruence. The structure's type is a single-constructor inductive type applied
;;     to its parameters and indices, at as many levels as the type and its constructor have
;;     universe parameters. The constructor's type at those levels is walked over the parameters
;;     (cvp-params), then over the fields before i, each instantiated with its projection
;;     (cvp-walk); every step converts the type to a product. The flag $mp tells whether the
;;     structure's sort is zero: then the projected field, and every earlier field the rest of
;;     the walk depends on, must be propositions. The projected field's type is formed.
(infer cv/proj
  (conv $s $s' $st)
  (conv $st $st (Sort $su))
  (e-spine $st nil (Const $I $us) $args)
  (env-ind $I (ind-entry (ihdr $I $ilps $_) (ind-counts $np $ni $_) (imeta $_ (cons $c nil) $_)))
  (env-ctor $c (ctor-entry (ihdr $c $clps $cty) $I (cinfo 0 (pair $np $nf) $_)))
  (same-len $us $ilps tt) (same-len $us $clps tt) (lvls-ok $us)
  (Nat.add $np $ni $na) (list-len $args $na)
  (Nat.succ $i $i1) (Nat.ble $i1 $nf tt)
  (lvl-is-zero $su $mp)
  (list-take $np $args (some $params))
  (inst-lvls $clps $us $cty $cty')
  (cvp-params $cty' $params $fty)
  (cvp-walk $I $s $mp 0 $i $fty $T)
  --- (conv (Proj $I $i $s) (Proj $I $i $s') $T))
(infer cvp/nil  --- (cvp-params $ty nil $ty))
(infer cvp/cons (conv $ty (Pi $d (x. ($cod x))) (Sort $l)) (cvp-params ($cod $p) $ps $r)
                --- (cvp-params $ty (cons $p $ps) $r))
(infer cvw/hit-ff (conv $ty (Pi $dom (x. ($cod x))) (Sort $l)) (conv $dom $dom (Sort $fl))
                  --- (cvp-walk $_ $_ ff $i $i $ty $dom))
(infer cvw/hit-tt (conv $ty (Pi $dom (x. ($cod x))) (Sort $l)) (conv $dom $dom (Sort l-zero))
                  --- (cvp-walk $_ $_ tt $i $i $ty $dom))
(infer cvw/step-ff (conv $ty (Pi $dom (x. ($cod x))) (Sort $l)) (Nat.succ $cur $cur1)
                   (cvp-walk $I $s ff $cur1 $tgt ($cod (Proj $I $cur $s)) $out)
                   --- (cvp-walk $I $s ff $cur $tgt $ty $out))
(infer cvw/step-ndep (conv $ty (Pi $dom (x. ($cod x))) (Sort $l))
                     (lam-is-const (x. ($cod x)) (some $_)) (Nat.succ $cur $cur1)
                     (cvp-walk $I $s tt $cur1 $tgt ($cod (Proj $I $cur $s)) $out)
                     --- (cvp-walk $I $s tt $cur $tgt $ty $out))
(infer cvw/step-dep (conv $ty (Pi $dom (x. ($cod x))) (Sort $l)) (conv $dom $dom (Sort l-zero))
                    (Nat.succ $cur $cur1)
                    (cvp-walk $I $s tt $cur1 $tgt ($cod (Proj $I $cur $s)) $out)
                    --- (cvp-walk $I $s tt $cur $tgt $ty $out))
"

/-- The kernel term of `Nat`'s inductive entry: the Prelude's `Nat`. -/
def natEntryT : TTerm :=
  .app "ind-entry" [.app "ihdr" [tNmNat, .app "nil" [], .app "Sort" [.app "l-succ" [.app "l-zero" []]]],
    .app "ind-counts" [.code 0, .code 0, .code 0],
    .app "imeta" [.app "cons" [tNmNat, .app "nil" []],
      .app "cons" [tNmNatZero, .app "cons" [tNmNatSucc, .app "nil" []]],
      .app "ind-flags" [.app "tt" [], .app "ff" [], .app "ff" []]]]

def cvNatZero : PaperRule :=
  { kind := .infer, name := "cv/natzero", localNames := [],
    prems := [.atom "env-ind" [tNmNat, natEntryT],
      .atom "conv" [.app "Const" [tNmNatZero, .app "nil" []], .app "Const" [tNmNatZero, .app "nil" []],
        .app "Const" [tNmNat, .app "nil" []]]],
    concls := [.app "conv" [.app "NatLit" [.code 0], .app "Const" [tNmNatZero, .app "nil" []],
      .app "Const" [tNmNat, .app "nil" []]]] }

def cvNatSucc : PaperRule :=
  { kind := .infer, name := "cv/natsucc", localNames := ["$k", "$n"],
    prems := [.atom "env-ind" [tNmNat, natEntryT],
      .atom "Nat.succ" [.loc 0, .loc 1],
      .atom "conv" [.app "App" [.app "Const" [tNmNatSucc, .app "nil" []], .app "NatLit" [.loc 0]],
        .app "App" [.app "Const" [tNmNatSucc, .app "nil" []], .app "NatLit" [.loc 0]],
        .app "Const" [tNmNat, .app "nil" []]]],
    concls := [.app "conv" [.app "NatLit" [.loc 1],
      .app "App" [.app "Const" [tNmNatSucc, .app "nil" []], .app "NatLit" [.loc 0]],
      .app "Const" [tNmNat, .app "nil" []]]] }

def cvStrLit : PaperRule :=
  { kind := .infer, name := "cv/strlit", localNames := ["$ps", "$T", "$csaf", "$saf", "$cs", "$e"],
    prems := [.atom "const-sig" [tNmString, .app "sig" [.loc 0, .loc 1, .loc 2]],
      .atom "cur-safety" [.app "unit" [], .loc 3],
      .atom "safety-ok" [.loc 2, .loc 3],
      .atom "str-to-expr" [.loc 4, .loc 5],
      .atom "conv" [.loc 5, .loc 5, .app "Const" [tNmString, .app "nil" []]]],
    concls := [.app "conv" [.app "StrLit" [.loc 4], .loc 5, .app "Const" [tNmString, .app "nil" []]]] }

/-- The kernel term `Quot.lift.{u,v} A R B f h (Quot.mk.{u} A R a)`. -/
def quotLhsOf (u v A R B f h a : TTerm) : TTerm :=
  .app "App" [.app "App" [.app "App" [.app "App" [.app "App" [.app "App" [
    .app "Const" [tNm2 "Quot" "lift", .app "cons" [u, .app "cons" [v, .app "nil" []]]],
    A], R], B], f], h],
    .app "App" [.app "App" [.app "App" [
      .app "Const" [tNm2 "Quot" "mk", .app "cons" [u, .app "nil" []]], A], R], a]]

/-- The left side of `cv/quot` over its locals. -/
def quotLhsT : TTerm :=
  quotLhsOf (.loc 0) (.loc 1) (.loc 2) (.loc 3) (.loc 4) (.loc 5) (.loc 6) (.loc 7)

def cvQuot : PaperRule :=
  { kind := .infer, name := "cv/quot", localNames := ["$u", "$v", "$A", "$R", "$B", "$f", "$h", "$a"],
    prems := [.atom "quot-ready" [.app "unit" [], .app "tt" []],
      .atom "lvl-ok" [.loc 0],
      .atom "lvl-ok" [.loc 1],
      .atom "conv" [quotLhsT, quotLhsT, .loc 4],
      .atom "conv" [.app "App" [.loc 5, .loc 7], .app "App" [.loc 5, .loc 7], .loc 4]],
    concls := [.app "conv" [quotLhsT, .app "App" [.loc 5, .loc 7], .loc 4]] }

def cvProjBeta : PaperRule :=
  { kind := .infer, name := "cv/projbeta",
    localNames := ["$I", "$_", "$_", "$np", "$_", "$_", "$_", "$c", "$_", "$_", "$_", "$nf", "$_",
      "$i", "$i1", "$e", "$us", "$args", "$na", "$pos", "$val", "$T"],
    prems := [.atom "env-ind" [.loc 0, .app "ind-entry" [.app "ihdr" [.loc 0, .loc 1, .loc 2],
        .app "ind-counts" [.loc 3, .loc 4, .loc 5],
        .app "imeta" [.loc 6, .app "cons" [.loc 7, .app "nil" []], .loc 8]]],
      .atom "env-ctor" [.loc 7, .app "ctor-entry" [.app "ihdr" [.loc 7, .loc 9, .loc 10], .loc 0,
        .app "cinfo" [.code 0, .app "pair" [.loc 3, .loc 11], .loc 12]]],
      .atom "Nat.succ" [.loc 13, .loc 14],
      .atom "Nat.ble" [.loc 14, .loc 11, .app "tt" []],
      .atom "e-spine" [.loc 15, .app "nil" [], .app "Const" [.loc 7, .loc 16], .loc 17],
      .atom "Nat.add" [.loc 3, .loc 11, .loc 18],
      .atom "list-len" [.loc 17, .loc 18],
      .atom "Nat.add" [.loc 3, .loc 13, .loc 19],
      .atom "list-nth" [.loc 17, .loc 19, .app "some" [.loc 20]],
      .atom "conv" [.app "Proj" [.loc 0, .loc 13, .loc 15], .app "Proj" [.loc 0, .loc 13, .loc 15],
        .loc 21],
      .atom "conv" [.loc 20, .loc 20, .loc 21]],
    concls := [.app "conv" [.app "Proj" [.loc 0, .loc 13, .loc 15], .loc 20, .loc 21]] }

def cvStructEta : PaperRule :=
  { kind := .infer, name := "cv/structeta",
    localNames := ["$I", "$_", "$_", "$np", "$_", "$_", "$c", "$_", "$_", "$_", "$_", "$nf", "$_",
      "$T", "$us", "$ps", "$e", "$fs", "$as", "$s"],
    prems := [.atom "env-ind" [.loc 0, .app "ind-entry" [.app "ihdr" [.loc 0, .loc 1, .loc 2],
        .app "ind-counts" [.loc 3, .code 0, .loc 4],
        .app "imeta" [.loc 5, .app "cons" [.loc 6, .app "nil" []],
          .app "ind-flags" [.app "ff" [], .loc 7, .loc 8]]]],
      .atom "env-ctor" [.loc 6, .app "ctor-entry" [.app "ihdr" [.loc 6, .loc 9, .loc 10], .loc 0,
        .app "cinfo" [.code 0, .app "pair" [.loc 3, .loc 11], .loc 12]]],
      .atom "e-spine" [.loc 13, .app "nil" [], .app "Const" [.loc 0, .loc 14], .loc 15],
      .atom "list-len" [.loc 15, .loc 3],
      .atom "build-projs" [.loc 0, .loc 16, .code 0, .loc 11, .loc 17],
      .atom "list-app" [.loc 15, .loc 17, .loc 18],
      .atom "e-mk-apps" [.app "Const" [.loc 6, .loc 14], .loc 18, .loc 19],
      .atom "conv" [.loc 16, .loc 16, .loc 13],
      .atom "conv" [.loc 19, .loc 19, .loc 13]],
    concls := [.app "conv" [.loc 16, .loc 19, .loc 13]] }

/-- A product `(Pi $dom (x. ($cod x)))` with the domain local `dom` and the body local `cod`. -/
def piT (dom cod : Nat) : TTerm := .app "Pi" [.loc dom, .lam (.app "@apply" [.loc cod, .bvar 0])]

def cvProj : PaperRule :=
  { kind := .infer, name := "cv/proj",
    localNames := ["$s", "$s'", "$st", "$su", "$I", "$us", "$args", "$ilps", "$_", "$np", "$ni", "$_",
      "$_", "$c", "$_", "$clps", "$cty", "$nf", "$_", "$na", "$i", "$i1", "$mp", "$params", "$cty'",
      "$fty", "$T"],
    prems := [.atom "conv" [.loc 0, .loc 1, .loc 2],
      .atom "conv" [.loc 2, .loc 2, .app "Sort" [.loc 3]],
      .atom "e-spine" [.loc 2, .app "nil" [], .app "Const" [.loc 4, .loc 5], .loc 6],
      .atom "env-ind" [.loc 4, .app "ind-entry" [.app "ihdr" [.loc 4, .loc 7, .loc 8],
        .app "ind-counts" [.loc 9, .loc 10, .loc 11],
        .app "imeta" [.loc 12, .app "cons" [.loc 13, .app "nil" []], .loc 14]]],
      .atom "env-ctor" [.loc 13, .app "ctor-entry" [.app "ihdr" [.loc 13, .loc 15, .loc 16], .loc 4,
        .app "cinfo" [.code 0, .app "pair" [.loc 9, .loc 17], .loc 18]]],
      .atom "same-len" [.loc 5, .loc 7, .app "tt" []],
      .atom "same-len" [.loc 5, .loc 15, .app "tt" []],
      .atom "lvls-ok" [.loc 5],
      .atom "Nat.add" [.loc 9, .loc 10, .loc 19],
      .atom "list-len" [.loc 6, .loc 19],
      .atom "Nat.succ" [.loc 20, .loc 21],
      .atom "Nat.ble" [.loc 21, .loc 17, .app "tt" []],
      .atom "lvl-is-zero" [.loc 3, .loc 22],
      .atom "list-take" [.loc 9, .loc 6, .app "some" [.loc 23]],
      .atom "inst-lvls" [.loc 15, .loc 5, .loc 16, .loc 24],
      .atom "cvp-params" [.loc 24, .loc 23, .loc 25],
      .atom "cvp-walk" [.loc 4, .loc 0, .loc 22, .code 0, .loc 20, .loc 25, .loc 26]],
    concls := [.app "conv" [.app "Proj" [.loc 4, .loc 20, .loc 0], .app "Proj" [.loc 4, .loc 20, .loc 1],
      .loc 26]] }

def cvpNil : PaperRule :=
  { kind := .infer, name := "cvp/nil", localNames := ["$ty"], prems := [],
    concls := [.app "cvp-params" [.loc 0, .app "nil" [], .loc 0]] }

def cvpCons : PaperRule :=
  { kind := .infer, name := "cvp/cons", localNames := ["$ty", "$d", "$cod", "$l", "$p", "$ps", "$r"],
    prems := [.atom "conv" [.loc 0, piT 1 2, .app "Sort" [.loc 3]],
      .atom "cvp-params" [.app "@apply" [.loc 2, .loc 4], .loc 5, .loc 6]],
    concls := [.app "cvp-params" [.loc 0, .app "cons" [.loc 4, .loc 5], .loc 6]] }

def cvwHitFF : PaperRule :=
  { kind := .infer, name := "cvw/hit-ff", localNames := ["$ty", "$dom", "$cod", "$l", "$fl", "$_", "$_", "$i"],
    prems := [.atom "conv" [.loc 0, piT 1 2, .app "Sort" [.loc 3]],
      .atom "conv" [.loc 1, .loc 1, .app "Sort" [.loc 4]]],
    concls := [.app "cvp-walk" [.loc 5, .loc 6, .app "ff" [], .loc 7, .loc 7, .loc 0, .loc 1]] }

def cvwHitTT : PaperRule :=
  { kind := .infer, name := "cvw/hit-tt", localNames := ["$ty", "$dom", "$cod", "$l", "$_", "$_", "$i"],
    prems := [.atom "conv" [.loc 0, piT 1 2, .app "Sort" [.loc 3]],
      .atom "conv" [.loc 1, .loc 1, .app "Sort" [.app "l-zero" []]]],
    concls := [.app "cvp-walk" [.loc 4, .loc 5, .app "tt" [], .loc 6, .loc 6, .loc 0, .loc 1]] }

def cvwStepFF : PaperRule :=
  { kind := .infer, name := "cvw/step-ff",
    localNames := ["$ty", "$dom", "$cod", "$l", "$cur", "$cur1", "$I", "$s", "$tgt", "$out"],
    prems := [.atom "conv" [.loc 0, piT 1 2, .app "Sort" [.loc 3]],
      .atom "Nat.succ" [.loc 4, .loc 5],
      .atom "cvp-walk" [.loc 6, .loc 7, .app "ff" [], .loc 5, .loc 8,
        .app "@apply" [.loc 2, .app "Proj" [.loc 6, .loc 4, .loc 7]], .loc 9]],
    concls := [.app "cvp-walk" [.loc 6, .loc 7, .app "ff" [], .loc 4, .loc 8, .loc 0, .loc 9]] }

def cvwStepNdep : PaperRule :=
  { kind := .infer, name := "cvw/step-ndep",
    localNames := ["$ty", "$dom", "$cod", "$l", "$_", "$cur", "$cur1", "$I", "$s", "$tgt", "$out"],
    prems := [.atom "conv" [.loc 0, piT 1 2, .app "Sort" [.loc 3]],
      .atom "lam-is-const" [.lam (.app "@apply" [.loc 2, .bvar 0]), .app "some" [.loc 4]],
      .atom "Nat.succ" [.loc 5, .loc 6],
      .atom "cvp-walk" [.loc 7, .loc 8, .app "tt" [], .loc 6, .loc 9,
        .app "@apply" [.loc 2, .app "Proj" [.loc 7, .loc 5, .loc 8]], .loc 10]],
    concls := [.app "cvp-walk" [.loc 7, .loc 8, .app "tt" [], .loc 5, .loc 9, .loc 0, .loc 10]] }

def cvwStepDep : PaperRule :=
  { kind := .infer, name := "cvw/step-dep",
    localNames := ["$ty", "$dom", "$cod", "$l", "$cur", "$cur1", "$I", "$s", "$tgt", "$out"],
    prems := [.atom "conv" [.loc 0, piT 1 2, .app "Sort" [.loc 3]],
      .atom "conv" [.loc 1, .loc 1, .app "Sort" [.app "l-zero" []]],
      .atom "Nat.succ" [.loc 4, .loc 5],
      .atom "cvp-walk" [.loc 6, .loc 7, .app "tt" [], .loc 5, .loc 8,
        .app "@apply" [.loc 2, .app "Proj" [.loc 6, .loc 4, .loc 7]], .loc 9]],
    concls := [.app "cvp-walk" [.loc 6, .loc 7, .app "tt" [], .loc 4, .loc 8, .loc 0, .loc 9]] }

/-- The seven conversion rules of the text. -/
def convExtRules : List PaperRule :=
  [cvNatZero, cvNatSucc, cvStrLit, cvQuot, cvProjBeta, cvStructEta, cvProj]

/-- The telescope walk of `cv/proj`: over the constructor's parameters, then over its fields. -/
def projWalkRules : List PaperRule :=
  [cvpNil, cvpCons, cvwHitFF, cvwHitTT, cvwStepFF, cvwStepNdep, cvwStepDep]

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

-- Build-time check (evaluation): the kernel's reader decodes the text to `convExtRules`.
#guard match readFile (convExtNotationText ++ convExtText) with
  | .ok es =>
      match decodeRules (.spine "cons" "nil") es with
      | some rs => rs.length == 14 && ruleListBeq rs (convExtRules ++ projWalkRules)
      | none => false
  | .error _ => false

theorem convExtRules_counts :
    convExtRules.length = 7 ∧ projWalkRules.length = 7 ∧
    ((convExtRules ++ projWalkRules).filter (·.kind == .infer)).length = 14 := by
  decide


/-! ## 2. The theory over Lean terms, and its conservativity over the kernel -/

/-- §4g with the extension rules and the telescope walk of `cv/proj`. -/
def convExtAll : List PaperRule := convRules ++ convExtRules ++ projWalkRules

/-- A conversion whose three terms carry decodable literals. Other judgments are unconstrained. -/
def LitsOkConv (j : TTerm) : Prop :=
  ∀ t s A, j = .app "conv" [t, s, A] → litsOk t = true ∧ litsOk s = true ∧ litsOk A = true

/-- The kernel's paper theory with §4g, the extension rules and the walk installed, over Lean
terms: every conversion that a rule instance concludes relates terms whose literals decode. -/
def ConvExtTheory (maxNat : Nat) (store : TTerm → Prop) : ScopedInst String TTerm → Prop :=
  fun inst => ConvTheory maxNat store convExtAll inst ∧ LitsOkConv inst.concl

/-- The judgments the extension rules and the walk conclude. -/
def convExtHeads : List String := ["conv", "cvp-params", "cvp-walk"]

theorem convExtAll_concludes : ∀ r ∈ convExtAll,
    ∃ h args, r.concls = [.app h args] ∧ h ∈ convExtHeads := by
  intro r hr
  simp only [convExtAll, convRules, convExtRules, projWalkRules, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, by decide⟩

private theorem lpRules_avoid_ext :
    lpRules.all (fun r => premsHeadsAvoid convExtHeads r.prems) = true := by
  simp only [lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

/-- **Conservativity.** A judgment outside `convExtHeads` has the same derivations in the extended
theory as in the kernel's own theory. -/
theorem convExt_conservative {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (ConvTheory maxNat store convExtAll) Γ j)
    (hj : ∀ h args, j = .app h args → h ∉ convExtHeads) :
    SDerivable (LeanTheory maxNat store) Γ j := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    (∀ h args, j = .app h args → h ∉ convExtHeads) → SDerivable (LeanTheory maxNat store) Γ j
  have hall : M Γ j := sderivable_ind_ctx (M := M)
    (fun _ _ _ hm _ => .assumption hm)
    (fun Γ' inst hr _ hhold hconc => by
      cases hr with
      | storeFact hs => exact .rule (.storeFact hs) (fun _ hp => (List.not_mem_nil hp).elim)
      | @inferRule r _ hmem hi =>
          rcases List.mem_append.mp hmem with hlp | hext
          · refine .rule (.inferRule hlp hi) fun p hp => ?_
            obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi
            have hav : premsHeadsAvoid convExtHeads r.prems = true :=
              List.all_eq_true.mp lpRules_avoid_ext _ hlp
            exact sprem_of_holdsAll (M := M) (fun _ _ hm ha => hm ha) (hhold p hp)
              (premListInst_leavesAll hpi hav p hp)
          · exfalso
            obtain ⟨h, args, hcs, hin⟩ := convExtAll_concludes _ hext
            have hne : h ≠ "@apply" := by
              intro he; subst he; simp [convExtHeads] at hin
            obtain ⟨c, τ, _, _, hcs', _, _, hce⟩ := hi
            rw [hcs] at hcs'; cases hcs'
            rw [hoSW_app_of_ne hne] at hce
            exact hconc h _ hce hin)
    hd
  exact hall hj

/-- The theory `R` derives a judgment outside `convExtHeads` only as the kernel does. -/
def HelpersAsKernel (maxNat : Nat) (store : TTerm → Prop) (R : ScopedInst String TTerm → Prop) :
    Prop :=
  ∀ {Γ : TCtx} {j : TTerm}, (∀ h args, j = .app h args → h ∉ convExtHeads) →
    SDerivable R Γ j → SDerivable (LeanTheory maxNat store) Γ j

theorem ConvExtTheory.helpersAsKernel {maxNat : Nat} {store : TTerm → Prop} :
    HelpersAsKernel maxNat store (ConvExtTheory maxNat store) :=
  fun hj hd => convExt_conservative (hd.mono (fun _ hr => hr.1)) hj

theorem sprem_req' {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

/-- A helper premise of a rule of the extended theory is derived in the kernel's own theory. -/
theorem HelpersAsKernel.prem {maxNat : Nat} {store : TTerm → Prop}
    {R : ScopedInst String TTerm → Prop} (hR : HelpersAsKernel maxNat store R) {Γ : TCtx}
    {h : String} {args : List TTerm} (hh : h ∉ convExtHeads)
    (hp : SPremDerivable R Γ (.req (.app h args))) :
    SDerivable (LeanTheory maxNat store) Γ (.app h args) :=
  hR (fun _ _ he => (Term.app.inj he).1 ▸ hh) (sprem_req' hp)

theorem premHoldsCtx_mono {M M' : TCtx → TTerm → Prop} (h : ∀ Γ j, M Γ j → M' Γ j) :
    ∀ {Γ : TCtx} (p : ScopedPrem String TTerm), PremHoldsCtx M Γ p → PremHoldsCtx M' Γ p
  | _, .req _, hm => h _ _ hm
  | _, .withAssump _ _ q, hm => premHoldsCtx_mono h q hm
  | _, .reset _ q, hm => premHoldsCtx_mono h q hm
  | _, .empty _, hm => hm
  | _, .all q, ⟨L, hL⟩ => ⟨L, fun x hx => premHoldsCtx_mono h (q x) (hL x hx)⟩

theorem sprem_holds_self {R : ScopedInst String TTerm → Prop} {Γ : TCtx}
    {p : ScopedPrem String TTerm} (h : SPremDerivable R Γ p) :
    PremHoldsCtx (fun Γ j => SDerivable R Γ j) Γ p :=
  sprem_ind_ctx (M := fun Γ j => SDerivable R Γ j) (fun _ _ _ hm => .assumption hm)
    (fun _ _ hr hp _ => .rule hr hp) h

theorem lean_to_conv {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SDerivable (LeanTheory maxNat store) Γ j) :
    SDerivable (ConvTheory maxNat store convRules) Γ j :=
  h.mono (fun _ hr => by
    cases hr with
    | storeFact hs => exact .storeFact hs
    | inferRule hmem hi => exact .inferRule (List.mem_append_left _ hmem) hi)

/-- The premises of a rule that has only helper premises are derived in §4g alone. -/
theorem prems_to_conv {maxNat : Nat} {store : TTerm → Prop} {R : ScopedInst String TTerm → Prop}
    (hR : HelpersAsKernel maxNat store R) {r : PaperRule}
    (hav : premsHeadsAvoid convExtHeads r.prems = true) {Γ : TCtx} {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead r inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p) :
    ∀ p ∈ inst.prems, SPremDerivable (ConvTheory maxNat store convRules) Γ p := by
  intro p hpm
  obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi
  exact sprem_of_holdsAll (M := fun Γ j => SDerivable R Γ j)
    (fun _ _ hj ha => lean_to_conv (hR ha hj))
    (sprem_holds_self (hp p hpm)) (premListInst_leavesAll hpi hav p hpm)

/-! ## 3. Store tables and the translation of their terms -/

/-- **The store simulation of the quotient table.** When the store registers the four quotient
constants with their kinds, the environment has the canonical quotient installed, over `Eq`. The
kernel accepts the four declarations only against the canonical schemas (`quot-schema-ok`), as the
typed declaration steps do (`TypedDeclStep.addQuotType` ... `addQuotInd`). -/
def StoreQuotSim (store : TTerm → Prop) (E : RawEnv) : Prop :=
  store (.app "env-quot" [nmQuot, .app "qk-type" []]) →
  store (.app "env-quot" [nmQuotMk, .app "qk-ctor" []]) →
  store (.app "env-quot" [nmQuotLift, .app "qk-lift" []]) →
  store (.app "env-quot" [nmQuotInd, .app "qk-ind" []]) →
  QuotInstalled E

theorem mkBool_eq_tt {b : Bool} (h : mkBool b = .app "tt" []) : b = true := by
  cases b <;> simp_all [mkBool]

theorem mkBool_eq_ff {b : Bool} (h : mkBool b = .app "ff" []) : b = false := by
  cases b <;> simp_all [mkBool]

/-- The store's entry for `Nat`, read through the inductive store simulation, is the Prelude's
`Nat`. -/
theorem lookup_nat_of_store {store : TTerm → Prop} {E : RawEnv} (hind : StoreIndSim store E)
    (h : store (.app "env-ind" [tNmNat, natEntryT])) :
    E.lookup KName.natName = some (.inductInfo KName.natName [] (.sort (.succ .zero)) 0 0 0
      [KName.natName] [KName.natZeroName, KName.natSuccName] true false false) := by
  obtain ⟨kI, lps, ty, alls, ctors, np, ni, nn, klps, kty, kalls, kctors, isRec, isRefl, isUnsafe,
    hkI, hentry, hlps, hty, _, halls, hctors, hlk⟩ := hind.ind h
  simp only [natEntryT, Term.app.injEq, List.cons.injEq, and_true, true_and] at hentry
  obtain ⟨⟨rfl, rfl⟩, ⟨h0, h1, h2⟩, rfl, rfl, hr, hf, hu⟩ := hentry
  have hnp : np = 0 := by have := Term.code.inj h0; omega
  have hni : ni = 0 := by have := Term.code.inj h1; omega
  have hnn : nn = 0 := by have := Term.code.inj h2; omega
  subst hnp hni hnn
  rw [mkBool_eq_tt hr.symm, mkBool_eq_ff hf.symm, mkBool_eq_ff hu.symm] at hlk
  simp only [tNmNat, tNm1, tNmStr, tNmAnon, toKName?, Option.map_some, Option.some.injEq] at hkI
  subst hkI
  simp only [toKNameList?] at hlps
  cases hlps
  simp [trTm, toKLevel?] at hty
  subst hty
  simp [toKNameList?, tNmNat, tNm1, tNm2, tNmStr, tNmAnon, tNmNatZero, tNmNatSucc, toKName?] at halls hctors
  subst halls hctors
  exact hlk

/-- A kernel application spine reads as `mkAppList` of the translated head and arguments. -/
theorem trTm_app_inv {ns : List Nat} {d : Nat} {f a : TTerm} {X : RawExpr}
    (h : trTm ns d (.app "App" [f, a]) = some X) :
    ∃ f' a', trTm ns d f = some f' ∧ trTm ns d a = some a' ∧ X = .app f' a' := by
  simp only [trTm] at h
  cases hf : trTm ns d f with
  | none => simp [hf] at h
  | some f' =>
      cases ha : trTm ns d a with
      | none => simp [hf, ha] at h
      | some a' =>
          simp only [hf, ha, bind, Option.bind, pure, Option.some.injEq] at h
          exact ⟨f', a', rfl, rfl, h.symm⟩

theorem trTm_mkTApps {ns : List Nat} {d : Nat} :
    ∀ {h : TTerm} {as : List TTerm} {X : RawExpr}, trTm ns d (mkTApps h as) = some X →
      ∃ h' as', trTm ns d h = some h' ∧ as.map (trTm ns d) = as'.map some ∧
        X = RawExpr.mkAppList h' as'
  | _, [], X, hX => ⟨X, [], hX, rfl, rfl⟩
  | h, a :: as, X, hX => by
      obtain ⟨h₀, as₀, hh, has, rfl⟩ := trTm_mkTApps (h := .app "App" [h, a]) (as := as) hX
      obtain ⟨h', a', hh', ha', rfl⟩ := trTm_app_inv hh
      exact ⟨h', a' :: as₀, hh', by simp [ha', has], rfl⟩

/-- The kernel's expansion of a string literal's characters reads as `strLitToRaw`'s list. -/
theorem trTm_strCharsToListExpr {ns : List Nat} {d : Nat} :
    ∀ {ls : List TTerm} {l : List Char}, toCharList? (mkTList ls) = some l →
      trTm ns d (strCharsToListExpr ls) = some (l.foldr (fun c acc =>
        .app (.app (.app (.const KName.listConsName [.zero]) (.const KName.charName []))
          (.app (.const KName.charOfNat []) (.natLit c.toNat))) acc)
        (.app (.const KName.listNilName [.zero]) (.const KName.charName [])))
  | [], l, h => by
      simp only [mkTList, toCharList?, Option.some.injEq] at h
      subst h
      simp [strCharsToListExpr, trTm, tNmListNil, tNmChar, tNm1, tNm2, tNmStr, tNmAnon, toKName?,
        toKLevelList?, toKLevel?, KName.listNilName, KName.charName, KName.mkSimple, KName.mkStr2]
  | c :: cs, l, h => by
      cases c with
      | code n =>
          simp only [mkTList, toCharList?] at h
          split at h
          · next hn =>
              split at h
              · next hval =>
                  simp only [Option.map_eq_some_iff] at h
                  obtain ⟨l', hl', rfl⟩ := h
                  have ih := trTm_strCharsToListExpr (ns := ns) (d := d) hl'
                  have hcode : (Char.toNat ⟨n.toNat.toUInt32, hval.2⟩) = n.toNat := by
                    simp only [Char.toNat, UInt32.toNat_ofNat_of_lt' hval.1]
                  simp only [strCharsToListExpr, trTm, ih, List.foldr_cons, hcode]
                  simp [tNmListCons, tNmChar, tNmCharOfNat, tNm1, tNm2, tNmStr, tNmAnon, toKName?,
                    toKLevelList?, toKLevel?, toNat?, hn, KName.listConsName, KName.charName,
                    KName.charOfNat, KName.mkSimple, KName.mkStr2]
              · cases h
          · cases h
      | _ => simp [mkTList, toCharList?] at h

theorem trTm_strToExpr {ns : List Nat} {d : Nat} {ls : List TTerm} {l : List Char}
    (h : toCharList? (mkTList ls) = some l) :
    trTm ns d (strToExpr ls) = some (strLitToRaw (String.ofList l)) := by
  simp only [strToExpr, trTm, trTm_strCharsToListExpr h]
  simp [strLitToRaw, String.toList_ofList, tNmStringOfList, tNm1, tNm2, tNmStr, tNmAnon, toKName?,
    toKLevelList?, KName.stringOfList, KName.mkStr2]


/-! ### The kernel's list of projections (`build-projs`) -/

/-- The kernel's projections `Proj I a e, …, Proj I (a+k-1) e`. -/
def projTList (I e : TTerm) (a k : Nat) : List TTerm :=
  (List.range' a k).map fun (j : Nat) => .app "Proj" [I, .code (j : Int), e]

/-- Exact soundness of `build-projs` (`bpj/end`, `bpj/s`, `8a: 113..114`): from `a` to `b`, the
projections `Proj I a e, …, Proj I (b-1) e`. -/
theorem build_projs_sound {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {I e i n fs : TTerm} {a b : Nat}
    (hi : i = .code (a : Int)) (hn : n = .code (b : Int))
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "build-projs" [I, e, i, n, fs])) :
    a ≤ b ∧ fs = mkTList (projTList I e a (b - a)) := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "build-projs" [I, e, i, n, fs] => ∀ a b : Nat, i = .code (a : Int) →
        n = .code (b : Int) → a ≤ b ∧ fs = mkTList (projTList I e a (b - a))
    | _ => True
  have hall : M Γ (.app "build-projs" [I, e, i, n, fs]) := sderivable_ind_ctx (M := M)
    (fun Γ' _ j hm hΓ' => by
      cases j with
      | app h _ =>
          by_cases hh : h = "build-projs"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "build-projs"
          · subst hh
            match args, hcj with
            | [I, e, i, n, fs], hcj =>
                intro a b hia hnb
                obtain ⟨rl, hrM, hi⟩ := step_part8a hS hr hcj (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (ks := [113, 114]) (by decide)
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hrM
                dsimp only [ruleAt, lpRulesPart8a] at hrM
                rcases hrM with rfl | rfl
                · obtain ⟨_, _, _, _, hcs, _, _, hce⟩ := hi; cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  obtain ⟨-, -, rfl, rfl, rfl⟩ := hce
                  rw [hia] at hnb
                  have hab : a = b := by have := Term.code.inj hnb; omega
                  subst hab
                  simp [projTList, mkTList]
                · obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi; cases hcs; rw [hcj] at hce
                  obtain ⟨_, q1⟩ := inv_prem_neq hpi
                  obtain ⟨p1, hp1, q2⟩ := inv_prem_atom q1
                  obtain ⟨p2, hp2, hnil⟩ := inv_prem_atom q2
                  rw [inv_prem_nil hnil] at hp2; rw [hp2] at hp1
                  have hsucc := sprem_req' (hp _ (hp1 ▸ List.mem_cons_self))
                  have ih := hhold _ (hp1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  dsimp only [PremHoldsCtx, M] at ih
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hsucc ih
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hce
                  obtain ⟨m, hm, hm1, _⟩ := nat_succ_sound hS hΓ' hsucc
                  rw [hia] at hm
                  have ham : a = m := by have := Term.code.inj hm; omega
                  subst ham
                  obtain ⟨hle, hrs⟩ := ih hΓ' (a + 1) b hm1 hnb
                  refine ⟨Nat.le_of_succ_le hle, ?_⟩
                  have hk : b - a = (b - (a + 1)) + 1 := by omega
                  rw [hk, hrs]
                  simp [projTList, List.range'_succ, mkTList, hia]
            | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
            | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ a b hi hn


/-! ## 4. Soundness, rule by rule -/

section ExtCases

variable {maxNat : Nat} {store : TTerm → Prop} {R : ScopedInst String TTerm → Prop}
  {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}

/-- `cv/natzero` is `natLitDF` at `0`. -/
theorem cvNatZero_sound (hR : HelpersAsKernel maxNat store R) (hind : StoreIndSim store E) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvNatZero inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems,
      PremHoldsCtx (ConvMotive true E kps safety (TypedDefEq true pg E eqs kps safety)) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1; rw [hps1] at hp hhold
  have h1 := hR.prem (by decide) (hp _ List.mem_cons_self)
  have ih2 := hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [PremHoldsCtx, ConvMotive] at ih2
  simp only [natEntryT, tNmNat, tNmNatZero, tNmNatSucc, tNm1, tNm2, tNmStr, tNmAnon, hoSW,
    hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte, Term.app.injEq, List.cons.injEq,
    true_and, and_true] at hce h1 ih2
  obtain ⟨rfl, rfl, rfl⟩ := hce
  have hlk := lookup_nat_of_store hind (env_ind_sound hΓ.fam h1)
  intro ns Δ hloc
  obtain ⟨z, z', N, hz, hz', hN, _, _, _, hd⟩ := ih2 hΓ ns Δ hloc
  have ez : trTm ns 0 (.app "Const" [.app "nm-str" [.app "nm-str" [.app "nm-anon" [], .str "Nat"],
      .str "zero"], .app "nil" []]) = some (.const KName.natZeroName []) := by
    simp [trTm, toKName?, toKLevelList?, KName.natZeroName, KName.mkStr2]
  have eN : trTm ns 0 (.app "Const" [.app "nm-str" [.app "nm-anon" [], .str "Nat"], .app "nil" []]) =
      some (.const KName.natName []) := by
    simp [trTm, toKName?, toKLevelList?, KName.natName, KName.mkSimple]
  rw [ez] at hz hz'; rw [eN] at hN
  cases hz; cases hz'; cases hN
  refine ⟨.natLit 0, .const KName.natZeroName [], .const KName.natName [],
    by simp [trTm, toNat?], ez, eN, rfl, rfl, rfl, ?_⟩
  exact TypedDefEq.natLitDF (n := 0) rfl hlk hd

/-- `cv/natsucc` is `natLitDF` at a successor. -/
theorem cvNatSucc_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    (hind : StoreIndSim store E) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvNatSucc inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems,
      PremHoldsCtx (ConvMotive true E kps safety (TypedDefEq true pg E eqs kps safety)) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp hhold
  have h1 := hR.prem (by decide) (hp _ List.mem_cons_self)
  have h2 := hR.prem (by decide) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ih3 := hhold _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [PremHoldsCtx, ConvMotive] at ih3
  simp only [natEntryT, tNmNat, tNmNatZero, tNmNatSucc, tNm1, tNm2, tNmStr, tNmAnon, hoSW,
    hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte, Term.app.injEq, List.cons.injEq,
    true_and, and_true] at hce h1 h2 ih3
  obtain ⟨rfl, rfl, rfl⟩ := hce
  have hlk := lookup_nat_of_store hind (env_ind_sound hΓ.fam h1)
  obtain ⟨m, hk, hn, _⟩ := nat_succ_sound hS hΓ.fam h2
  rw [hk] at ih3 ⊢; rw [hn]
  intro ns Δ hloc
  obtain ⟨z, z', N, hz, hz', hN, _, _, _, hd⟩ := ih3 hΓ ns Δ hloc
  have ez : trTm ns 0 (.app "App" [.app "Const" [.app "nm-str" [.app "nm-str" [.app "nm-anon" [],
      .str "Nat"], .str "succ"], .app "nil" []], .app "NatLit" [.code (m : Int)]]) =
      some (natLitToRaw (m + 1)) := by
    simp [trTm, toKName?, toKLevelList?, toNat?, natLitToRaw, KName.natSuccName, KName.mkStr2]
  have eN : trTm ns 0 (.app "Const" [.app "nm-str" [.app "nm-anon" [], .str "Nat"], .app "nil" []]) =
      some (.const KName.natName []) := by
    simp [trTm, toKName?, toKLevelList?, KName.natName, KName.mkSimple]
  rw [ez] at hz hz'; rw [eN] at hN
  cases hz; cases hz'; cases hN
  refine ⟨.natLit (m + 1), natLitToRaw (m + 1), .const KName.natName [], ?_, ez, eN, rfl,
    by simp [natLitToRaw, exprLevelsInScope], rfl, ?_⟩
  · simp only [trTm, toNat?, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Option.map_some]
  · exact TypedDefEq.natLitDF (n := m + 1) rfl hlk hd

/-- `cv/strlit` is `strLitDF`, for a literal whose payload decodes. -/
theorem cvStrLit_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    (hst : StoreSim store E) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvStrLit inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems,
      PremHoldsCtx (ConvMotive true E kps safety (TypedDefEq true pg E eqs kps safety)) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) (hlit : litsOk t = true) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hnil⟩ := inv_prem_atom hp4
  rw [inv_prem_nil hnil] at hps5; rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2
  rw [hps2] at hps1; rw [hps1] at hp hhold
  have h1 := hR.prem (by decide) (hp _ List.mem_cons_self)
  have h2 := hR.prem (by decide) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := hR.prem (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h4 := hR.prem (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_self))
  have ih5 := hhold _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_self)
  simp only [PremHoldsCtx, ConvMotive] at ih5
  simp only [tNmString, tNm1, tNmStr, tNmAnon, hoSW, hoSWAppFrom, hoSWList, List.map,
    String.reduceEq, ↓reduceIte, Term.app.injEq, List.cons.injEq, true_and, and_true]
    at hce h1 h2 h3 h4 ih5
  obtain ⟨rfl, rfl, rfl⟩ := hce
  obtain ⟨kc, ci, ps, T, csaf, hkc, hci, hsg, _, _, _, hu, hpar⟩ := sigSim_of_const_sig hS hst hΓ h1
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hsg
  obtain ⟨rfl, rfl, rfl⟩ := hsg
  obtain ⟨f, hf⟩ := cur_safety_sound hS h2
  have hall := constAllowed_of hu hpar (safety_ok_sound hS hΓ.fam h3) (hΓ.safety hf)
  have hkc' : kc = KName.stringName := by
    simp only [toKName?, Option.map_some, Option.some.injEq] at hkc
    exact hkc.symm
  subst hkc'
  obtain ⟨ls, hcs, he⟩ := str_to_expr_sound hS hΓ.fam h4
  obtain ⟨l, hl⟩ := litsOk_strLit hlit
  rw [hcs] at hl
  rw [hcs, he]
  rw [he] at ih5
  intro ns Δ hloc
  obtain ⟨z, z', S, hz, hz', hS', hsz, _, _, hd⟩ := ih5 hΓ ns Δ hloc
  have ez := trTm_strToExpr (ns := ns) (d := 0) hl
  have eS : trTm ns 0 (.app "Const" [.app "nm-str" [.app "nm-anon" [], .str "String"],
      .app "nil" []]) = some (.const KName.stringName []) := by
    simp [trTm, toKName?, toKLevelList?, KName.stringName, KName.mkSimple]
  rw [ez] at hz hz'; rw [eS] at hS'
  cases hz; cases hz'; cases hS'
  refine ⟨.strLit (String.ofList l), strLitToRaw (String.ofList l), .const KName.stringName [],
    by simp [trTm, hl], ez, eS, rfl, hsz, rfl, TypedDefEq.strLitDF rfl ⟨ci, hci, hall⟩ hd⟩

theorem hoSW_quotLhsOf (τ : HOSolution) (d : Nat) (u v A R B f h a : TTerm) :
    hoSW τ d (quotLhsOf u v A R B f h a) =
      quotLhsOf (hoSW τ d u) (hoSW τ d v) (hoSW τ d A) (hoSW τ d R) (hoSW τ d B) (hoSW τ d f)
        (hoSW τ d h) (hoSW τ d a) := by
  simp [quotLhsOf, tNm2, tNm1, tNmStr, tNmAnon, hoSW, hoSWAppFrom, hoSWList]

/-- `Quot.lift.{u,v} α r β f h (Quot.mk.{u} α r a)` as a `RawExpr`. -/
def quotLhsRaw (ku kv : KLevel) (α r β f h a : RawExpr) : RawExpr :=
  .app (.app (.app (.app (.app (.app (.const KName.quotLiftName [ku, kv]) α) r) β) f) h)
    (.app (.app (.app (.const KName.quotMkName [ku]) α) r) a)

theorem trTm_const_inv {ns : List Nat} {d : Nat} {c us : TTerm} {X : RawExpr}
    (h : trTm ns d (.app "Const" [c, us]) = some X) :
    ∃ kc kus, toKName? c = some kc ∧ toKLevelList? us = some kus ∧ X = .const kc kus := by
  simp only [trTm] at h
  cases hc : toKName? c with
  | none => simp [hc] at h
  | some kc =>
      cases hus : toKLevelList? us with
      | none => simp [hc, hus] at h
      | some kus =>
          simp only [hc, hus, bind, Option.bind, pure, Option.some.injEq] at h
          exact ⟨kc, kus, rfl, rfl, h.symm⟩

theorem trTm_quotLhsOf {ns : List Nat} {d : Nat} {u v A R B f h a : TTerm} {L : RawExpr}
    (hL : trTm ns d (quotLhsOf u v A R B f h a) = some L) :
    ∃ ku kv A' R' B' f' h' a', toKLevel? u = some ku ∧ toKLevel? v = some kv ∧
      trTm ns d A = some A' ∧ trTm ns d R = some R' ∧ trTm ns d B = some B' ∧
      trTm ns d f = some f' ∧ trTm ns d h = some h' ∧ trTm ns d a = some a' ∧
      L = quotLhsRaw ku kv A' R' B' f' h' a' := by
  simp only [quotLhsOf] at hL
  obtain ⟨X5, MK, hX5, hMK, rfl⟩ := trTm_app_inv hL
  obtain ⟨X4, h', hX4, hh, rfl⟩ := trTm_app_inv hX5
  obtain ⟨X3, f', hX3, hf, rfl⟩ := trTm_app_inv hX4
  obtain ⟨X2, B', hX2, hB, rfl⟩ := trTm_app_inv hX3
  obtain ⟨X1, R', hX1, hR, rfl⟩ := trTm_app_inv hX2
  obtain ⟨X0, A', hX0, hA, rfl⟩ := trTm_app_inv hX1
  obtain ⟨kl, kus, hkl, hkus, rfl⟩ := trTm_const_inv hX0
  obtain ⟨M2, a', hM2, ha, rfl⟩ := trTm_app_inv hMK
  obtain ⟨M1, R'', hM1, hR', rfl⟩ := trTm_app_inv hM2
  obtain ⟨M0, A'', hM0, hA', rfl⟩ := trTm_app_inv hM1
  obtain ⟨km, kms, hkm, hkms, rfl⟩ := trTm_const_inv hM0
  rw [hA] at hA'; cases hA'
  rw [hR] at hR'; cases hR'
  simp only [tNm2, tNm1, tNmStr, tNmAnon, toKName?, Option.map_some, Option.some.injEq] at hkl hkm
  subst hkl hkm
  simp only [toKLevelList?] at hkus hkms
  cases hu : toKLevel? u with
  | none => simp [hu] at hkus
  | some ku =>
      cases hv : toKLevel? v with
      | none => simp [hu, hv] at hkus
      | some kv =>
          simp only [hu, hv, Option.some.injEq] at hkus hkms
          subst hkus hkms
          exact ⟨ku, kv, A', R', B', f', h', a', rfl, rfl, hA, hR, hB, hf, hh, ha, rfl⟩

/-- `cv/quot` is `quotLiftBeta`, given the store simulation of the quotient table. -/
theorem cvQuot_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    (hquot : StoreQuotSim store E) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvQuot inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems,
      PremHoldsCtx (ConvMotive true E kps safety (TypedDefEq true pg E eqs kps safety)) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hnil⟩ := inv_prem_atom hp4
  rw [inv_prem_nil hnil] at hps5; rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2
  rw [hps2] at hps1; rw [hps1] at hp hhold
  have h1 := hR.prem (by decide) (hp _ List.mem_cons_self)
  have h2 := hR.prem (by decide) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := hR.prem (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self))
  have ih4 := hhold _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_self)
  have ih5 := hhold _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_self)
  simp only [PremHoldsCtx, ConvMotive] at ih4 ih5
  simp only [quotLhsT, hoSW_quotLhsOf, hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq,
    ↓reduceIte, Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2 h3 ih4 ih5
  obtain ⟨rfl, rfl, rfl⟩ := hce
  have hQ : QuotInstalled E := by
    rcases quot_ready_sound hS hΓ.fam h1 with ⟨_, q1, q2, q3, q4⟩ | ⟨hff, _⟩
    · exact hquot q1 q2 q3 q4
    · simp at hff
  obtain ⟨ku, hku, hsu⟩ := lvl_ok_sound hS hΓ.fam hΓ.lparams h2
  obtain ⟨kv, hkv, hsv⟩ := lvl_ok_sound hS hΓ.fam hΓ.lparams h3
  intro ns Δ hloc
  obtain ⟨L, L', B', hL, hL', hB, hsL, _, hsB, hdL⟩ := ih4 hΓ ns Δ hloc
  obtain ⟨FA, FA', B'', hFA, hFA', hB', hsFA, _, _, hdFA⟩ := ih5 hΓ ns Δ hloc
  rw [hL] at hL'; cases hL'
  rw [hFA] at hFA'; cases hFA'
  rw [hB] at hB'; cases hB'
  obtain ⟨ku', kv', A', R', Bt, f', h', a', hku', hkv', hA, hR, hBt, hf, hh, ha, rfl⟩ :=
    trTm_quotLhsOf hL
  rw [hku] at hku'; cases hku'
  rw [hkv] at hkv'; cases hkv'
  rw [hB] at hBt; cases hBt
  obtain ⟨f'', a'', hf', ha', rfl⟩ := trTm_app_inv hFA
  rw [hf] at hf'; cases hf'
  rw [ha] at ha'; cases ha'
  exact ⟨_, _, _, hL, hFA, hB, hsL, hsFA, hsB,
    TypedDefEq.quotLiftBeta rfl hQ hsu hsv hdL hdFA⟩

theorem toKNameList?_single {c : TTerm} {ns : List KName}
    (h : toKNameList? (.app "cons" [c, .app "nil" []]) = some ns) :
    ∃ kc, toKName? c = some kc ∧ ns = [kc] := by
  simp only [toKNameList?] at h
  cases hc : toKName? c with
  | none => simp [hc] at h
  | some kc =>
      simp only [hc, Option.some.injEq] at h
      exact ⟨kc, rfl, h.symm⟩

theorem code_nat_eq {n : Nat} {m : Int} (h : (Term.code m : TTerm) = .code (n : Int)) : m = n :=
  Term.code.inj h

/-- `cv/projbeta` is `projBeta`, given the simulation of the store's inductive and constructor
entries. -/
theorem cvProjBeta_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    (hind : StoreIndSim store E) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvProjBeta inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems,
      PremHoldsCtx (ConvMotive true E kps safety (TypedDefEq true pg E eqs kps safety)) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hp5⟩ := inv_prem_atom hp4
  obtain ⟨ps6, hps6, hp6⟩ := inv_prem_atom hp5
  obtain ⟨ps7, hps7, hp7⟩ := inv_prem_atom hp6
  obtain ⟨ps8, hps8, hp8⟩ := inv_prem_atom hp7
  obtain ⟨ps9, hps9, hp9⟩ := inv_prem_atom hp8
  obtain ⟨ps10, hps10, hp10⟩ := inv_prem_atom hp9
  obtain ⟨ps11, hps11, hnil⟩ := inv_prem_atom hp10
  rw [inv_prem_nil hnil] at hps11; rw [hps11] at hps10; rw [hps10] at hps9; rw [hps9] at hps8
  rw [hps8] at hps7; rw [hps7] at hps6; rw [hps6] at hps5; rw [hps5] at hps4; rw [hps4] at hps3
  rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp hhold
  have m1 : ∀ {α} {a : α} {l : List α}, a ∈ a :: l := List.mem_cons_self
  have mS : ∀ {α} {a b : α} {l : List α}, a ∈ l → a ∈ b :: l := List.mem_cons_of_mem _
  have h1 := hR.prem (by decide) (hp _ m1)
  have h2 := hR.prem (by decide) (hp _ (mS m1))
  have h3 := hR.prem (by decide) (hp _ (mS (mS m1)))
  have h4 := hR.prem (by decide) (hp _ (mS (mS (mS m1))))
  have h5 := hR.prem (by decide) (hp _ (mS (mS (mS (mS m1)))))
  have h6 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS m1))))))
  have h7 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS m1)))))))
  have h8 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS (mS m1))))))))
  have h9 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))
  have ih10 := hhold _ (mS (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))
  have ih11 := hhold _ (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))))
  simp only [PremHoldsCtx, ConvMotive] at ih10 ih11
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce h1 h2 h3 h4 h5 h6 h7 h8 h9 ih10 ih11
  obtain ⟨rfl, rfl, rfl⟩ := hce
  -- the inductive entry
  obtain ⟨kI, lps, ty, alls, ctors, np, ni, nn, klps, kty, kalls, kctors, isRec, isRefl, isUnsafe,
    hkI, hentry, _, _, _, _, hctors, hlkI⟩ := hind.ind (env_ind_sound hΓ.fam h1)
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hentry
  obtain ⟨⟨_, _⟩, ⟨hnp, _, _⟩, _, rfl, _⟩ := hentry
  obtain ⟨kc, hkc, rfl⟩ := toKNameList?_single hctors
  -- the constructor entry
  obtain ⟨kc', kI', lps', ty', I', cidx, np', nf, klps', kty', isUnsafe', hkc', hkI', hcentry, _, _,
    _, hlkC⟩ := hind.ctor (env_ctor_sound hΓ.fam h2)
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hcentry
  obtain ⟨⟨_, _⟩, rfl, hcidx, ⟨hnp', hnf⟩, _⟩ := hcentry
  rw [hkc] at hkc'; cases hkc'
  rw [hkI] at hkI'; cases hkI'
  have hcidx' : cidx = 0 := by have := Term.code.inj hcidx; omega
  subst hcidx'
  rw [hnp] at hnp'
  have hnp'' : np = np' := by have := Term.code.inj hnp'; omega
  subst hnp''
  -- the field index
  obtain ⟨ni', hi0, hi1, _⟩ := nat_succ_sound hS hΓ.fam h3
  obtain ⟨a, b, ha, hb, hab⟩ := nat_ble_sound hS hΓ.fam h4
  rw [hi1] at ha
  have ha' : a = ni' + 1 := by have := Term.code.inj ha; omega
  rw [hnf] at hb
  have hb' : nf = b := by have := Term.code.inj hb; omega
  subst ha' hb'
  have hlt : ni' < nf := by
    cases hdec : decide (ni' + 1 ≤ nf) with
    | true => exact of_decide_eq_true hdec
    | false => rw [hdec] at hab; simp [boolTerm] at hab
  -- the spine and its arguments
  obtain ⟨asL, hasL, hspine⟩ := e_spine_sound hS hΓ.fam (accL := []) rfl h5
  obtain ⟨n1, n2, hn1, hn2, hna⟩ := nat_add_sound hS hΓ.fam h6
  obtain ⟨xsL, hxsL, hlen⟩ := list_len_sound hS hΓ.fam h7
  rw [hasL] at hxsL; cases hxsL
  obtain ⟨n3, n4, hn3, hn4, hpos⟩ := nat_add_sound hS hΓ.fam h8
  rw [hnp] at hn1 hn3
  have e1 : np = n1 := by have := Term.code.inj hn1; omega
  have e3 : np = n3 := by have := Term.code.inj hn3; omega
  rw [hnf] at hn2
  have e2 : nf = n2 := by have := Term.code.inj hn2; omega
  rw [hi0] at hn4
  have e4 : ni' = n4 := by have := Term.code.inj hn4; omega
  subst e1 e2 e3 e4
  have hnth := list_nth_sound hS hΓ.fam hasL hpos h9
  rw [hna] at hlen
  have hlen' : asL.length = np + nf := by have := Term.code.inj hlen; omega
  have hval : asL[np + ni']? = some (hoSWKey τ 0 (.vLocal 20)) := by
    revert hnth
    cases hk : asL[np + ni']? with
    | none => intro h; simp at h
    | some v => intro h; simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at h; rw [h]
  rw [hi0] at ih10 ⊢
  intro ns Δ hloc
  obtain ⟨P, P', T', hP, hP', hT, hsP, _, hsT, hdP⟩ := ih10 hΓ ns Δ hloc
  obtain ⟨V, V', T'', hV, hV', hT', _, hsV, _, hdV⟩ := ih11 hΓ ns Δ hloc
  rw [hP] at hP'; cases hP'
  rw [hV] at hV'; cases hV'
  rw [hT] at hT'; cases hT'
  -- the projection's subject is the constructor application
  have hsub : ∃ S', trTm ns 0 (hoSWKey τ 0 (.vLocal 15)) = some S' ∧
      P = .proj kI ni' S' := by
    simp only [trTm] at hP
    cases hI : toKName? (hoSWKey τ 0 (.vLocal 0)) with
    | none => simp [hI] at hP
    | some kI'' =>
        cases hS'' : trTm ns 0 (hoSWKey τ 0 (.vLocal 15)) with
        | none => simp [hI, hS''] at hP
        | some S' =>
            simp only [hI, hS'', toNat?, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, bind,
              Option.bind, pure, Option.some.injEq] at hP
            rw [hkI] at hI; cases hI
            exact ⟨S', rfl, hP.symm⟩
  obtain ⟨S', hS', rfl⟩ := hsub
  have hS'' : trTm ns 0 (mkTApps (.app "Const" [hoSWKey τ 0 (.vLocal 7), hoSWKey τ 0 (.vLocal 16)])
      asL) = some S' := by rw [hspine.1]; exact hS'
  obtain ⟨h', as', hh', has', rfl⟩ := trTm_mkTApps hS''
  obtain ⟨kc'', kus, hkc'', _, rfl⟩ := trTm_const_inv hh'
  rw [hkc] at hkc''; cases hkc''
  have hlen'' : as'.length = np + nf := by
    have := congrArg List.length has'
    simp only [List.length_map] at this
    omega
  have hval' : as'[np + ni']? = some V := by
    have := congrArg (fun l => l[np + ni']?) has'
    simp only [List.getElem?_map, hval, Option.map_some] at this
    rw [hV] at this
    cases hk : as'[np + ni']? with
    | none => rw [hk] at this; simp at this
    | some w => rw [hk] at this; simp only [Option.map_some, Option.some.injEq] at this; rw [this]
  exact ⟨_, V, T', hP, hV, hT, hsP, hsV, hsT,
    TypedDefEq.projBeta rfl hlkI hlkC hlt hlen'' hval' hdP hdV⟩

theorem map_some_inj {α : Type} : ∀ {xs ys : List α}, xs.map some = ys.map some → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
      rw [h.1, map_some_inj h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The kernel's projections of `e` read as the projections of its translation. -/
theorem trTm_projTList {ns : List Nat} {I e : TTerm} {kI : KName} {e' : RawExpr}
    (hI : toKName? I = some kI) (he : trTm ns 0 e = some e') (a k : Nat) :
    (projTList I e a k).map (trTm ns 0) =
      ((List.range' a k).map (fun j => RawExpr.proj kI j e')).map some := by
  simp only [projTList, List.map_map]
  apply List.map_congr_left
  intro j _
  simp [trTm, hI, he, toNat?]

/-- `cv/structeta` is `structEta`, given the simulation of the store's inductive and constructor
entries. -/
theorem cvStructEta_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    (hind : StoreIndSim store E) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvStructEta inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems,
      PremHoldsCtx (ConvMotive true E kps safety (TypedDefEq true pg E eqs kps safety)) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hp5⟩ := inv_prem_atom hp4
  obtain ⟨ps6, hps6, hp6⟩ := inv_prem_atom hp5
  obtain ⟨ps7, hps7, hp7⟩ := inv_prem_atom hp6
  obtain ⟨ps8, hps8, hp8⟩ := inv_prem_atom hp7
  obtain ⟨ps9, hps9, hnil⟩ := inv_prem_atom hp8
  rw [inv_prem_nil hnil] at hps9; rw [hps9] at hps8; rw [hps8] at hps7; rw [hps7] at hps6
  rw [hps6] at hps5; rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  rw [hps1] at hp hhold
  have m1 : ∀ {α} {a : α} {l : List α}, a ∈ a :: l := List.mem_cons_self
  have mS : ∀ {α} {a b : α} {l : List α}, a ∈ l → a ∈ b :: l := List.mem_cons_of_mem _
  have h1 := hR.prem (by decide) (hp _ m1)
  have h2 := hR.prem (by decide) (hp _ (mS m1))
  have h3 := hR.prem (by decide) (hp _ (mS (mS m1)))
  have h4 := hR.prem (by decide) (hp _ (mS (mS (mS m1))))
  have h5 := hR.prem (by decide) (hp _ (mS (mS (mS (mS m1)))))
  have h6 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS m1))))))
  have h7 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS m1)))))))
  have ih8 := hhold _ (mS (mS (mS (mS (mS (mS (mS m1)))))))
  have ih9 := hhold _ (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))
  simp only [PremHoldsCtx, ConvMotive] at ih8 ih9
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce h1 h2 h3 h4 h5 h6 h7 ih8 ih9
  obtain ⟨rfl, rfl, rfl⟩ := hce
  -- the inductive entry: one constructor, no index, not recursive
  obtain ⟨kI, lps, ty, alls, ctors, np, ni, nn, klps, kty, kalls, kctors, isRec, isRefl, isUnsafe,
    hkI, hentry, _, _, _, _, hctors, hlkI⟩ := hind.ind (env_ind_sound hΓ.fam h1)
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hentry
  obtain ⟨⟨_, _⟩, ⟨hnp, hni, _⟩, _, rfl, hrec, _, _⟩ := hentry
  have hni' : ni = 0 := by have := Term.code.inj hni; omega
  subst hni'
  rw [mkBool_eq_ff hrec.symm] at hlkI
  obtain ⟨kc, hkc, rfl⟩ := toKNameList?_single hctors
  -- the constructor entry
  obtain ⟨kc', kI', lps', ty', I', cidx, np', nf, klps', kty', isUnsafe', hkc', hkI', hcentry, _, _,
    _, hlkC⟩ := hind.ctor (env_ctor_sound hΓ.fam h2)
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hcentry
  obtain ⟨⟨_, _⟩, rfl, hcidx, ⟨hnp', hnf⟩, _⟩ := hcentry
  rw [hkc] at hkc'; cases hkc'
  rw [hkI] at hkI'; cases hkI'
  have hcidx' : cidx = 0 := by have := Term.code.inj hcidx; omega
  subst hcidx'
  rw [hnp] at hnp'
  have hnp'' : np = np' := by have := Term.code.inj hnp'; omega
  subst hnp''
  -- the type is the structure applied to its parameters
  obtain ⟨psL, hpsL, hspine, _⟩ := e_spine_sound hS hΓ.fam (accL := []) rfl h3
  obtain ⟨xsL, hxsL, hlen⟩ := list_len_sound hS hΓ.fam h4
  rw [hpsL] at hxsL; cases hxsL
  rw [hnp] at hlen
  have hlen' : psL.length = np := by have := Term.code.inj hlen; omega
  -- the constructor applied to the parameters and the projections
  obtain ⟨-, hfs⟩ := build_projs_sound hS hΓ.fam (a := 0) (b := nf) rfl hnf h5
  rw [hfs] at h6
  have has := list_app_sound hS hΓ.fam hpsL (toTList?_mkTList _) h6
  rw [has] at h7
  have hsapp := e_mk_apps_sound hS hΓ.fam (toTList?_mkTList _) h7
  rw [hsapp] at ih9 ⊢
  have hspine' : mkTApps (.app "Const" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 14)]) psL =
      hoSWKey τ 0 (.vLocal 13) := hspine
  rw [← hspine'] at ih8 ih9 ⊢
  intro ns Δ hloc
  obtain ⟨E', E'', T', hE, hE', hT, hsE, _, hsT, hdE⟩ := ih8 hΓ ns Δ hloc
  obtain ⟨S', S'', T'', hS', hS'', hT', hsS, _, _, hdS⟩ := ih9 hΓ ns Δ hloc
  rw [hE] at hE'; cases hE'
  rw [hS'] at hS''; cases hS''
  rw [hT] at hT'; cases hT'
  obtain ⟨hT0, asT, hhT, hasT, rfl⟩ := trTm_mkTApps hT
  obtain ⟨kI2, kus, hkI2, hkus, rfl⟩ := trTm_const_inv hhT
  rw [hkI] at hkI2; cases hkI2
  obtain ⟨hS0, asS, hhS, hasS, rfl⟩ := trTm_mkTApps hS'
  obtain ⟨kc2, kus2, hkc2, hkus2, rfl⟩ := trTm_const_inv hhS
  rw [hkc] at hkc2; cases hkc2
  rw [hkus] at hkus2; cases hkus2
  have hargs : asS = asT ++ (List.range nf).map (fun j => RawExpr.proj kI j E') := by
    apply map_some_inj
    rw [← hasS]
    simp only [List.map_append, hasT, trTm_projTList hkI hE, Nat.sub_zero, ← List.range_eq_range']
  subst hargs
  have hlenT : asT.length = np := by
    have := congrArg List.length hasT
    simp only [List.length_map] at this
    omega
  exact ⟨E', _, _, hE, hS', hT, hsE, hsS, hsT, TypedDefEq.structEta rfl hlkI hlkC hlenT hdE hdS⟩

end ExtCases



/-! ## 5. Telescope walks

`projDF` states the walk of the constructor's type as lists indexed by the step. `Walk` is the same
walk as an inductive relation, built step by step as the kernel's helper judgments are derived;
`Walk.facts` reads it as `projDF`'s indexed premises. -/

/-- A walk of a type `T` over arguments `args` to a type `U`: the type converts to a product at a
sort, and the walk goes on in the product's body at the argument. `rTys` are the types met,
`doms`, `bodies` and `lvls` the products' parts. A step flagged `true` asks its domain to be a
proposition when its body depends on the bound variable. -/
inductive Walk (J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop) (Δ : List RawLocalDecl) :
    List Bool → RawExpr → List RawExpr → RawExpr → List RawExpr → List RawExpr → List RawExpr →
      List KLevel → Prop where
  | nil {T : RawExpr} : Walk J Δ [] T [] T [T] [] [] []
  | cons {f : Bool} {fs : List Bool} {T a U dom body : RawExpr}
      {args rTys doms bodies : List RawExpr} {l : KLevel} {lvls : List KLevel} :
      J Δ T (.forallE an dom body biD) (.sort l) →
      (f = true → body.hasLooseBVar 0 = true → J Δ dom dom (.sort .zero)) →
      Walk J Δ fs (body.inst1 a 0) args U rTys doms bodies lvls →
      Walk J Δ (f :: fs) T (a :: args) U (T :: rTys) (dom :: doms) (body :: bodies) (l :: lvls)

section WalkFacts

variable {J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop} {Δ : List RawLocalDecl}

theorem Walk.rTys_ne_nil {fs : List Bool} {T U : RawExpr} {args rTys doms bodies : List RawExpr}
    {lvls : List KLevel} (h : Walk J Δ fs T args U rTys doms bodies lvls) : rTys ≠ [] := by
  cases h <;> simp

/-- **A walk as `projDF` states it**: the lengths, the first and last types, and the step
conversions, instantiations and dependence conditions at every index. -/
theorem Walk.facts {fs : List Bool} {T U : RawExpr} {args rTys doms bodies : List RawExpr}
    {lvls : List KLevel} (h : Walk J Δ fs T args U rTys doms bodies lvls) :
    fs.length = args.length ∧ rTys.length = args.length + 1 ∧ doms.length = args.length ∧
    bodies.length = args.length ∧ lvls.length = args.length ∧ rTys[0]? = some T ∧
    rTys[args.length]? = some U ∧
    (∀ k, k < args.length →
      J Δ (rTys.getD k (.sort .zero))
        (.forallE an (doms.getD k (.sort .zero)) (bodies.getD k (.sort .zero)) biD)
        (.sort (lvls.getD k .zero))) ∧
    (∀ k, k < args.length →
      rTys[k + 1]? = some ((bodies.getD k (.sort .zero)).inst1 (args.getD k (.sort .zero)) 0)) ∧
    (∀ k, k < args.length → fs.getD k false = true →
      (bodies.getD k (.sort .zero)).hasLooseBVar 0 = true →
      J Δ (doms.getD k (.sort .zero)) (doms.getD k (.sort .zero)) (.sort .zero)) := by
  induction h with
  | nil =>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
        exact fun k hk => absurd hk (Nat.not_lt_zero k)
  | @cons f fs T a U dom body args rTys doms bodies l lvls hstep hdep hrest ih =>
      obtain ⟨hf, hr, hd, hb, hl, h0, hlast, hsteps, hnext, hdeps⟩ := ih
      refine ⟨by simp [hf], by simp [hr], by simp [hd], by simp [hb], by simp [hl], rfl,
        by simpa using hlast, ?_, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa using hstep
        | succ k => simpa using hsteps k (by simpa using hk)
      · intro k hk
        cases k with
        | zero => simpa using h0
        | succ k => simpa using hnext k (by simpa using hk)
      · intro k hk hfk
        cases k with
        | zero => simpa using hdep (by simpa using hfk)
        | succ k => simpa using hdeps k (by simpa using hk) (by simpa using hfk)

/-- Two walks, the second from where the first ends, make one walk. -/
theorem Walk.append {fs₁ : List Bool} {T U : RawExpr} {args₁ rTys₁ doms₁ bodies₁ : List RawExpr}
    {lvls₁ : List KLevel} (h₁ : Walk J Δ fs₁ T args₁ U rTys₁ doms₁ bodies₁ lvls₁) :
    ∀ {fs₂ : List Bool} {V : RawExpr} {args₂ rTys₂ doms₂ bodies₂ : List RawExpr}
      {lvls₂ : List KLevel}, Walk J Δ fs₂ U args₂ V rTys₂ doms₂ bodies₂ lvls₂ →
      Walk J Δ (fs₁ ++ fs₂) T (args₁ ++ args₂) V (rTys₁.dropLast ++ rTys₂) (doms₁ ++ doms₂)
        (bodies₁ ++ bodies₂) (lvls₁ ++ lvls₂) := by
  induction h₁ with
  | nil => intro _ _ _ _ _ _ _ h₂; simpa using h₂
  | @cons f fs T a U dom body args rTys doms bodies l lvls hstep hdep hrest ih =>
      intro _ _ _ _ _ _ _ h₂
      have hne := hrest.rTys_ne_nil
      rw [List.dropLast_cons_of_ne_nil hne]
      exact .cons hstep hdep (ih h₂)

/-- A walk from `T` gives a walk from `T₀` when `T₀` converts to every product `T` converts to, at
the same sort; the last type moves with it when the walk has no step. -/
theorem Walk.rebase {fs : List Bool} {T U : RawExpr} {args rTys doms bodies : List RawExpr}
    {lvls : List KLevel} (h : Walk J Δ fs T args U rTys doms bodies lvls) {T₀ : RawExpr}
    (ht : ∀ X l, J Δ T X (.sort l) → J Δ T₀ X (.sort l)) :
    ∃ U₀, Walk J Δ fs T₀ args U₀ (T₀ :: rTys.tail) doms bodies lvls ∧
      ∀ X l, J Δ U X (.sort l) → J Δ U₀ X (.sort l) := by
  cases h with
  | nil => exact ⟨T₀, .nil, ht⟩
  | cons hstep hdep hrest => exact ⟨U, .cons (ht _ _ hstep) hdep hrest, fun _ _ h => h⟩

end WalkFacts

/-- An instantiation that does not see the argument: the body does not mention the bound
variable. -/
theorem hasLooseBVar_of_inst1_eq :
    ∀ (B : RawExpr) (k : Nat),
      B.inst1 (.sort .zero) k = B.inst1 (.sort (.succ .zero)) k → B.hasLooseBVar k = false
  | .bvar i, k, h => by
      rw [RawExpr.inst1_bvar, RawExpr.inst1_bvar] at h
      simp only [RawExpr.hasLooseBVar, beq_eq_false_iff_ne, ne_eq]
      intro hik
      subst hik
      simp only [Nat.lt_irrefl, ↓reduceIte] at h
      split at h
      · simp [RawExpr.lift] at h
      · simp at h
  | .app f a, k, h => by
      simp only [RawExpr.inst1, RawExpr.instRev, RawExpr.app.injEq] at h
      have e1 := hasLooseBVar_of_inst1_eq f k (by simpa [RawExpr.inst1] using h.1)
      have e2 := hasLooseBVar_of_inst1_eq a k (by simpa [RawExpr.inst1] using h.2)
      simp [RawExpr.hasLooseBVar, e1, e2]
  | .lam _ t b _, k, h => by
      simp only [RawExpr.inst1, RawExpr.instRev, RawExpr.lam.injEq] at h
      have e1 := hasLooseBVar_of_inst1_eq t k (by simpa [RawExpr.inst1] using h.2.1)
      have e2 := hasLooseBVar_of_inst1_eq b (k + 1) (by simpa [RawExpr.inst1] using h.2.2.1)
      simp [RawExpr.hasLooseBVar, e1, e2]
  | .forallE _ t b _, k, h => by
      simp only [RawExpr.inst1, RawExpr.instRev, RawExpr.forallE.injEq] at h
      have e1 := hasLooseBVar_of_inst1_eq t k (by simpa [RawExpr.inst1] using h.2.1)
      have e2 := hasLooseBVar_of_inst1_eq b (k + 1) (by simpa [RawExpr.inst1] using h.2.2.1)
      simp [RawExpr.hasLooseBVar, e1, e2]
  | .letE _ t v b _, k, h => by
      simp only [RawExpr.inst1, RawExpr.instRev, RawExpr.letE.injEq] at h
      have e1 := hasLooseBVar_of_inst1_eq t k (by simpa [RawExpr.inst1] using h.2.1)
      have e2 := hasLooseBVar_of_inst1_eq v k (by simpa [RawExpr.inst1] using h.2.2.1)
      have e3 := hasLooseBVar_of_inst1_eq b (k + 1) (by simpa [RawExpr.inst1] using h.2.2.2.1)
      simp [RawExpr.hasLooseBVar, e1, e2, e3]
  | .proj _ _ s, k, h => by
      simp only [RawExpr.inst1, RawExpr.instRev, RawExpr.proj.injEq] at h
      have e1 := hasLooseBVar_of_inst1_eq s k (by simpa [RawExpr.inst1] using h.2.2)
      simp [RawExpr.hasLooseBVar, e1]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl

/-- The arguments of a closed application spine are closed. -/
theorem hoClosedAt_mkTApps_args : ∀ {h : TTerm} {as : List TTerm},
    hoClosedAt 0 (mkTApps h as) = true → ∀ a ∈ as, hoClosedAt 0 a = true
  | _, [], _, _, ha => (List.not_mem_nil ha).elim
  | h, b :: bs, hc, a, ha => by
      have hc' := hoClosedAt_mkTApps_args (h := .app "App" [h, b]) (as := bs) hc
      rcases List.mem_cons.mp ha with rfl | ha'
      · have h1 : hoClosedAt 0 (mkTApps (.app "App" [h, a]) bs) = true := hc
        have hh := hoClosedAt_mkTApps_head h1
        simp only [hoClosedAt, hoClosedAtList, Bool.and_eq_true, Bool.and_true] at hh
        exact hh.2
      · exact hc' a ha'
where
  hoClosedAt_mkTApps_head : ∀ {h : TTerm} {as : List TTerm},
      hoClosedAt 0 (mkTApps h as) = true → hoClosedAt 0 h = true
    | _, [], hc => hc
    | h, b :: bs, hc => by
        have := hoClosedAt_mkTApps_head (h := .app "App" [h, b]) (as := bs) hc
        simp only [hoClosedAt, hoClosedAtList, Bool.and_eq_true, Bool.and_true] at this
        exact this.1


/-! ## 6. What the walk judgments mean -/

section Meanings

variable (pg : ProjGuardPolicy) (E : RawEnv) (eqs : RawDefEq → Prop) (kps : List KName)
  (safety : Safety)

/-- What a derived `(cvp-params ty ps r)` means: over every translation of the context, walking
the translation of `ty` over the translated parameters reaches the translation of `r`. -/
def ParamsMeaning (Γ : TCtx) (ty ps r : TTerm) : Prop :=
  ∀ (ns : List Nat) (Δ : List RawLocalDecl), LocalsTr true kps (ctxLocals Γ) ns Δ →
  ∀ (ty' : RawExpr) (psL : List TTerm) (psT : List RawExpr), trTm ns 0 ty = some ty' →
    toTList? ps = some psL → psL.map (trTm ns 0) = psT.map some →
    (∀ p ∈ psL, hoClosedAt 0 p = true) →
    ∃ (r' : RawExpr) (rTys doms bodies : List RawExpr) (lvls : List KLevel),
      trTm ns 0 r = some r' ∧
      Walk (TypedDefEq true pg E eqs kps safety) Δ (List.replicate psT.length false) ty' psT r'
        rTys doms bodies lvls

/-- What a derived `(cvp-walk I s mp cur tgt ty out)` means: over every translation of the
context, walking the translation of `ty` over the projections of `s` from `cur` to `tgt` reaches a
type that converts to a product whose domain is the translation of `out`, a formed type; with the
flag `mp`, the walk asks every field the rest depends on to be a proposition, and the domain is a
proposition. -/
def WalkMeaning (Γ : TCtx) (I s mp cur tgt ty out : TTerm) : Prop :=
  ∀ (ns : List Nat) (Δ : List RawLocalDecl), LocalsTr true kps (ctxLocals Γ) ns Δ →
  ∀ (ty' : RawExpr) (kI : KName) (s' : RawExpr) (c : Nat), trTm ns 0 ty = some ty' →
    toKName? I = some kI → trTm ns 0 s = some s' → hoClosedAt 0 s = true →
    cur = .code (c : Int) →
    ∃ (b : Bool) (n : Nat) (out' U finalBody : RawExpr) (rTys doms bodies : List RawExpr)
      (lvls : List KLevel) (finalLvl fl : KLevel),
      mp = mkBool b ∧ tgt = .code ((c + n : Nat) : Int) ∧ trTm ns 0 out = some out' ∧
      exprLevelsInScope kps out' = true ∧
      Walk (TypedDefEq true pg E eqs kps safety) Δ (List.replicate n b) ty'
        ((List.range n).map fun j => .proj kI (c + j) s') U rTys doms bodies lvls ∧
      TypedDefEq true pg E eqs kps safety Δ U (.forallE an out' finalBody biD) (.sort finalLvl) ∧
      TypedDefEq true pg E eqs kps safety Δ out' out' (.sort fl) ∧ (b = true → fl = .zero)

/-- The induction motive of the walk judgments. -/
def WalkMotive (Γ : TCtx) (j : TTerm) : Prop :=
  ConvCtx E kps safety Γ →
  match j with
  | .app "cvp-params" [ty, ps, r] => ParamsMeaning pg E eqs kps safety Γ ty ps r
  | .app "cvp-walk" [I, s, mp, cur, tgt, ty, out] =>
      WalkMeaning pg E eqs kps safety Γ I s mp cur tgt ty out
  | _ => True

/-- The induction motive of the extended theory: conversions mean `ConvMeaning`, walks their
meaning. -/
def ConvExtMotive (Γ : TCtx) (j : TTerm) : Prop :=
  ConvMotive true E kps safety (TypedDefEq true pg E eqs kps safety) Γ j ∧
    WalkMotive pg E eqs kps safety Γ j

end Meanings

theorem range_projs (kI : KName) (s' : RawExpr) (c n : Nat) :
    (List.range (n + 1)).map (fun j => RawExpr.proj kI (c + j) s') =
      .proj kI c s' :: (List.range n).map (fun j => .proj kI (c + 1 + j) s') := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  congr 1
  omega

/-- A product type of the kernel, read: the domain and the body below one binder. -/
theorem trTm_pi_inv {ns : List Nat} {d : TTerm} {b : TTerm} {X : RawExpr}
    (h : trTm ns 0 (.app "Pi" [d, .lam b]) = some X) :
    ∃ D B, trTm ns 0 d = some D ∧ trTm ns 1 b = some B ∧ X = .forallE an D B biD := by
  simp only [trTm] at h
  cases hd : trTm ns 0 d with
  | none => simp [hd] at h
  | some D =>
      cases hb : trTm ns (0 + 1) b with
      | none => simp [hd, hb] at h
      | some B =>
          simp only [hd, hb, bind, Option.bind, pure, Option.some.injEq] at h
          exact ⟨D, B, rfl, rfl, h.symm⟩

section WalkCases

variable {maxNat : Nat} {store : TTerm → Prop} {R : ScopedInst String TTerm → Prop}
  {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}

/-- A walk step, from the meanings of its premises. -/
theorem walk_step_core {Γ : TCtx} {ty dom codB I s mp cur cur1 tgt out l : TTerm} {b0 : Bool}
    (hmp : mp = mkBool b0)
    (ih1 : ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ ty
      (.app "Pi" [dom, .lam codB]) (.app "Sort" [l]))
    (hsucc : ∃ c₀ : Nat, cur = .code (c₀ : Int) ∧ cur1 = .code ((c₀ + 1 : Nat) : Int))
    (hclI : hoClosedAt 0 I = true)
    (ih3 : WalkMeaning pg E eqs kps safety Γ I s mp cur1 tgt
      (openLam codB (.app "Proj" [I, cur, s])) out)
    (hdep : ∀ (ns : List Nat) (Δ : List RawLocalDecl), LocalsTr true kps (ctxLocals Γ) ns Δ →
      ∀ D B, trTm ns 0 dom = some D → trTm ns 1 codB = some B → b0 = true →
        B.hasLooseBVar 0 = true → TypedDefEq true pg E eqs kps safety Δ D D (.sort .zero)) :
    WalkMeaning pg E eqs kps safety Γ I s mp cur tgt ty out := by
  intro ns Δ hloc ty' kI s' c hty hkI hs hcl hcur
  obtain ⟨c₀, hc₀, hc1⟩ := hsucc
  rw [hcur] at hc₀
  have e0 : c₀ = c := by have := Term.code.inj hc₀; omega
  subst e0
  obtain ⟨T1, P1, S1, hT1, hP1, hS1, _, _, _, hd1⟩ := ih1 ns Δ hloc
  rw [hty] at hT1; cases hT1
  obtain ⟨D, B, hD, hB, rfl⟩ := trTm_pi_inv hP1
  obtain ⟨ku, _, rfl⟩ := trTm_sort hS1
  have hu : trTm ns 0 (.app "Proj" [I, cur, s]) = some (.proj kI c₀ s') := by
    simp [trTm, hkI, hcur, toNat?, hs]
  have hclu : hoClosedAt 0 (.app "Proj" [I, cur, s]) = true := by
    simp [hoClosedAt, hoClosedAtList, hclI, hcur, hcl]
  have hnext := trTm_subst_open hu hclu hB
  obtain ⟨b, n, out', U, fb, rTys, doms, bodies, lvls, fL, fl, hmp', htgt, hout, hsc, hw, hfin,
    hfield, hfl⟩ := ih3 ns Δ hloc _ kI s' (c₀ + 1) hnext hkI hs hcl hc1
  rw [hmp] at hmp'
  have hb : b = b0 := by cases b <;> cases b0 <;> simp_all [mkBool]
  subst hb
  refine ⟨b, n + 1, out', U, fb, ty' :: rTys, D :: doms, B :: bodies, ku :: lvls, fL, fl, hmp,
    ?_, hout, hsc, ?_, hfin, hfield, hfl⟩
  · rw [htgt]; congr 2; omega
  · rw [List.replicate_succ, range_projs]
    exact .cons hd1 (hdep ns Δ hloc D B hD hB) hw

/-- A walk's hit, from the meanings of its premises. -/
theorem walk_hit_core {Γ : TCtx} {ty dom codB I s mp i l fl : TTerm} {b0 : Bool}
    (hmp : mp = mkBool b0)
    (ih1 : ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ ty
      (.app "Pi" [dom, .lam codB]) (.app "Sort" [l]))
    (ih2 : ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ dom dom
      (.app "Sort" [fl]))
    (hfl : b0 = true → fl = .app "l-zero" []) :
    WalkMeaning pg E eqs kps safety Γ I s mp i i ty dom := by
  intro ns Δ hloc ty' kI s' c hty _ _ _ hcur
  obtain ⟨T1, P1, S1, hT1, hP1, hS1, _, _, _, hd1⟩ := ih1 ns Δ hloc
  rw [hty] at hT1; cases hT1
  obtain ⟨D, B, hD, _, rfl⟩ := trTm_pi_inv hP1
  obtain ⟨ku, _, rfl⟩ := trTm_sort hS1
  obtain ⟨D1, D2, F, hD1, hD2, hF, hsD, _, _, hd2⟩ := ih2 ns Δ hloc
  rw [hD] at hD1 hD2; cases hD1; cases hD2
  obtain ⟨kfl, hkfl, rfl⟩ := trTm_sort hF
  refine ⟨b0, 0, D, ty', B, [ty'], [], [], [], ku, kfl, hmp, by rw [hcur]; rfl, hD, hsD, .nil, hd1,
    hd2, fun hb => ?_⟩
  rw [hfl hb] at hkfl
  simpa [toKLevel?] using hkfl.symm

theorem cvpNil_sound {Γ : TCtx} {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvpNil inst)
    {ty ps r : TTerm} (hc : inst.concl = .app "cvp-params" [ty, ps, r]) :
    ParamsMeaning pg E eqs kps safety Γ ty ps r := by
  obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
  cases hcs; rw [hc] at hce
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ _ ty' psL psT hty hps hmap _
  simp only [toTList?, Option.some.injEq] at hps
  subst hps
  have hpsT : psT = [] := by
    cases psT with
    | nil => rfl
    | cons _ _ => simp at hmap
  subst hpsT
  exact ⟨ty', _, _, _, _, hty, .nil⟩

theorem cvpCons_sound {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvpCons inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvExtMotive pg E eqs kps safety) Γ p)
    {ty ps r : TTerm} (hc : inst.concl = .app "cvp-params" [ty, ps, r]) :
    ParamsMeaning pg E eqs kps safety Γ ty ps r := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1; rw [hps1] at hhold
  have ih1 := (hhold _ List.mem_cons_self).1 hΓ
  have ih2 := (hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)).2 hΓ
  simp only [piT, List.map_cons, List.map_nil] at ih1 ih2
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc ty' psL psT hty hps hmap hcl
  simp only [toTList?, Option.map_eq_some_iff] at hps
  obtain ⟨psL', hps', rfl⟩ := hps
  cases psT with
  | nil => simp at hmap
  | cons p' psT' =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      obtain ⟨hp', hmap'⟩ := hmap
      obtain ⟨T1, P1, S1, hT1, hP1, hS1, _, _, _, hd1⟩ := ih1 ns Δ hloc
      rw [hty] at hT1; cases hT1
      obtain ⟨D, B, _, hB, rfl⟩ := trTm_pi_inv hP1
      obtain ⟨ku, _, rfl⟩ := trTm_sort hS1
      have hnext := trTm_subst_open hp' (hcl _ List.mem_cons_self) hB
      rw [openLam_hoSW_eta_arg] at hnext
      obtain ⟨r', rTys, doms, bodies, lvls, hr', hw⟩ := ih2 ns Δ hloc _ psL' psT' hnext hps'
        hmap' (fun q hq => hcl q (List.mem_cons_of_mem _ hq))
      refine ⟨r', ty' :: rTys, D :: doms, B :: bodies, ku :: lvls, hr', ?_⟩
      rw [List.length_cons, List.replicate_succ]
      exact .cons hd1 (fun h => absurd h (by decide)) hw

theorem cvwHitFF_sound {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvwHitFF inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvExtMotive pg E eqs kps safety) Γ p)
    {I s mp cur tgt ty out : TTerm}
    (hc : inst.concl = .app "cvp-walk" [I, s, mp, cur, tgt, ty, out]) :
    WalkMeaning pg E eqs kps safety Γ I s mp cur tgt ty out := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1; rw [hps1] at hhold
  have ih1 := (hhold _ List.mem_cons_self).1 hΓ
  have ih2 := (hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 hΓ
  simp only [piT, List.map_cons, List.map_nil] at ih1 ih2
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
  exact walk_hit_core (b0 := false) rfl ih1 ih2 (fun h => absurd h (by decide))

theorem cvwHitTT_sound {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvwHitTT inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvExtMotive pg E eqs kps safety) Γ p)
    {I s mp cur tgt ty out : TTerm}
    (hc : inst.concl = .app "cvp-walk" [I, s, mp, cur, tgt, ty, out]) :
    WalkMeaning pg E eqs kps safety Γ I s mp cur tgt ty out := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1; rw [hps1] at hhold
  have ih1 := (hhold _ List.mem_cons_self).1 hΓ
  have ih2 := (hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 hΓ
  simp only [piT, List.map_cons, List.map_nil] at ih1 ih2
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
  exact walk_hit_core (b0 := true) rfl ih1 ih2 (fun _ => rfl)

theorem cvwStepFF_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvwStepFF inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvExtMotive pg E eqs kps safety) Γ p)
    {I s mp cur tgt ty out : TTerm}
    (hc : inst.concl = .app "cvp-walk" [I, s, mp, cur, tgt, ty, out]) :
    WalkMeaning pg E eqs kps safety Γ I s mp cur tgt ty out := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp hhold
  have ih1 := (hhold _ List.mem_cons_self).1 hΓ
  have h2 := hR.prem (by decide) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ih3 := (hhold _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2 hΓ
  simp only [piT, List.map_cons, List.map_nil] at ih1 h2 ih3
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 h2 ih3
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
  obtain ⟨c₀, hc0, hc1, _⟩ := nat_succ_sound hS hΓ.fam h2
  rw [← openLam_hoSW_eta_arg] at ih3
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at ih3
  exact walk_step_core (b0 := false) rfl ih1 ⟨c₀, hc0, hc1⟩ (solWf_closed hwf (by decide)) ih3
    (fun _ _ _ _ _ _ _ h => absurd h (by decide))

/-- A body that every opening sends to the same term does not mention the bound variable. -/
theorem hasLooseBVar_of_lamConst {ns : List Nat} {b c : TTerm} {B : RawExpr}
    (hb : trTm ns 1 b = some B) (hc : ∀ u, openLam b u = c) : B.hasLooseBVar 0 = false := by
  have h0 : trTm ns 0 (.app "Sort" [.app "l-zero" []]) = some (.sort .zero) := by
    simp [trTm, toKLevel?]
  have h1 : trTm ns 0 (.app "Sort" [.app "l-succ" [.app "l-zero" []]]) =
      some (.sort (.succ .zero)) := by
    simp [trTm, toKLevel?]
  have e0 := trTm_subst_open h0 rfl hb
  have e1 := trTm_subst_open h1 rfl hb
  rw [hc] at e0 e1
  rw [e0] at e1
  exact hasLooseBVar_of_inst1_eq B 0 (Option.some.inj e1)

theorem cvwStepNdep_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvwStepNdep inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvExtMotive pg E eqs kps safety) Γ p)
    {I s mp cur tgt ty out : TTerm}
    (hc : inst.concl = .app "cvp-walk" [I, s, mp, cur, tgt, ty, out]) :
    WalkMeaning pg E eqs kps safety Γ I s mp cur tgt ty out := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hnil⟩ := inv_prem_atom hp3
  rw [inv_prem_nil hnil] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  rw [hps1] at hp hhold
  have ih1 := (hhold _ List.mem_cons_self).1 hΓ
  have h2 := hR.prem (by decide) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := hR.prem (by decide)
    (hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ih4 := (hhold _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))).2 hΓ
  simp only [piT, List.map_cons, List.map_nil] at ih1 h2 h3 ih4
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 h2 h3 ih4
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
  obtain ⟨c₀, hc0, hc1, _⟩ := nat_succ_sound hS hΓ.fam h3
  have hconst : ∀ u, openLam (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0])) u =
      hoSW τ 0 (.loc 4) := by
    rcases lam_is_const_sound hS hΓ.fam h2 with ⟨body, cst, hfn, hres, hall⟩ | hnone
    · simp only [Term.lam.injEq] at hfn
      simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hres
      subst hfn hres; exact hall
    · simp at hnone
  rw [← openLam_hoSW_eta_arg] at ih4
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at ih4
  exact walk_step_core (b0 := true) rfl ih1 ⟨c₀, hc0, hc1⟩ (solWf_closed hwf (by decide)) ih4
    (fun _ _ _ _ _ _ hB _ hdep => by
      rw [hasLooseBVar_of_lamConst hB hconst] at hdep; cases hdep)

theorem cvwStepDep_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvwStepDep inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvExtMotive pg E eqs kps safety) Γ p)
    {I s mp cur tgt ty out : TTerm}
    (hc : inst.concl = .app "cvp-walk" [I, s, mp, cur, tgt, ty, out]) :
    WalkMeaning pg E eqs kps safety Γ I s mp cur tgt ty out := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hnil⟩ := inv_prem_atom hp3
  rw [inv_prem_nil hnil] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  rw [hps1] at hp hhold
  have ih1 := (hhold _ List.mem_cons_self).1 hΓ
  have ih2 := (hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 hΓ
  have h3 := hR.prem (by decide)
    (hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ih4 := (hhold _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))).2 hΓ
  simp only [piT, List.map_cons, List.map_nil] at ih1 ih2 h3 ih4
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 h3 ih4
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hce
  obtain ⟨c₀, hc0, hc1, _⟩ := nat_succ_sound hS hΓ.fam h3
  rw [← openLam_hoSW_eta_arg] at ih4
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at ih4
  exact walk_step_core (b0 := true) rfl ih1 ⟨c₀, hc0, hc1⟩ (solWf_closed hwf (by decide)) ih4
    (fun ns Δ hloc D _ hD _ _ _ => by
      obtain ⟨D1, D2, P, hD1, hD2, hP, _, _, _, hd⟩ := ih2 ns Δ hloc
      rw [hD] at hD1 hD2; cases hD1; cases hD2
      have hP' : P = .sort .zero := by simpa [trTm, toKLevel?] using hP.symm
      subst hP'
      exact hd)

end WalkCases


/-! ## 7. Projection congruence -/

/-- **What the first step of a constructor's telescope needs.** The kernel instantiates a
constructor's type with normalized levels (`inst-lvls`), `projDF` plainly (`substLevelsRaw`). For a
universe-polymorphic constructor whose telescope a projection walks (the first constructor, with
at least one field), every conversion of a level-equivalent instance to a type at a sort holds for
the plain instance at the same sort. An environment whose such constructors are
universe-monomorphic has it vacuously (`PolyInstTele.of_ctorsMonomorphic`). -/
structure PolyInstTele (pg : ProjGuardPolicy) (E : RawEnv) (eqs : RawDefEq → Prop)
    (kps : List KName) (safety : Safety) : Prop where
  conv : ∀ {Γ : List RawLocalDecl} {c : KName} {lps : List KName} {ty : RawExpr} {I : KName}
    {np nf : Nat} {u : Bool} {ls : List KLevel} {T X : RawExpr} {l : KLevel},
    E.lookup c = some (.ctorInfo c lps ty I 0 np nf u) → 0 < nf → lps ≠ [] →
    (∀ v ∈ ls, Level.paramsInScope kps v = true) → ls.length = lps.length →
    RawAlphaEq T (substLevelsRaw lps ls ty) → exprLevelsInScope kps T = true →
    TypedDefEq true pg E eqs kps safety Γ T X (.sort l) →
    TypedDefEq true pg E eqs kps safety Γ (substLevelsRaw lps ls ty) X (.sort l)

theorem PolyInstTele.of_ctorsMonomorphic {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hmono : ∀ {c lps ty I np nf u}, E.lookup c = some (.ctorInfo c lps ty I 0 np nf u) → 0 < nf →
      lps = []) :
    PolyInstTele pg E eqs kps safety :=
  ⟨fun hc hnf hne => (hne (hmono hc hnf)).elim⟩

theorem PolyInstTele.of_monomorphic {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety}
    (hmono : ∀ c ci, E.lookup c = some ci → ci.levelParams = []) :
    PolyInstTele pg E eqs kps safety :=
  .of_ctorsMonomorphic fun hc _ => hmono _ _ hc

theorem getD_replicate_append_right {np n k : Nat} {b : Bool} (hk : np ≤ k) (hk2 : k < np + n) :
    (List.replicate np false ++ List.replicate n b).getD k false = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hk)]
  have hlt : k - (List.replicate np false).length < n := by simp; omega
  simp only [List.getElem?_replicate, hlt, ↓reduceIte, Option.getD_some]

theorem getD_replicate {α : Type} (n k : Nat) (a : α) : (List.replicate n a).getD k a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

section ProjCase

variable {maxNat : Nat} {store : TTerm → Prop} {R : ScopedInst String TTerm → Prop}
  {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}

/-- `cv/proj` is `projDF` under the policy of Lean's kernel (`semEqZero`), given the simulation of
the store's inductive and constructor entries and, for a universe-polymorphic constructor,
`PolyInstTele`. -/
theorem cvProj_sound (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store)
    (hind : StoreIndSim store E) (htele : PolyInstTele .semEqZero E eqs kps safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvProj inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvExtMotive .semEqZero E eqs kps safety) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning true kps (TypedDefEq true .semEqZero E eqs kps safety) Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hp5⟩ := inv_prem_atom hp4
  obtain ⟨ps6, hps6, hp6⟩ := inv_prem_atom hp5
  obtain ⟨ps7, hps7, hp7⟩ := inv_prem_atom hp6
  obtain ⟨ps8, hps8, hp8⟩ := inv_prem_atom hp7
  obtain ⟨ps9, hps9, hp9⟩ := inv_prem_atom hp8
  obtain ⟨ps10, hps10, hp10⟩ := inv_prem_atom hp9
  obtain ⟨ps11, hps11, hp11⟩ := inv_prem_atom hp10
  obtain ⟨ps12, hps12, hp12⟩ := inv_prem_atom hp11
  obtain ⟨ps13, hps13, hp13⟩ := inv_prem_atom hp12
  obtain ⟨ps14, hps14, hp14⟩ := inv_prem_atom hp13
  obtain ⟨ps15, hps15, hp15⟩ := inv_prem_atom hp14
  obtain ⟨ps16, hps16, hp16⟩ := inv_prem_atom hp15
  obtain ⟨ps17, hps17, hnil⟩ := inv_prem_atom hp16
  rw [inv_prem_nil hnil] at hps17; rw [hps17] at hps16; rw [hps16] at hps15; rw [hps15] at hps14
  rw [hps14] at hps13; rw [hps13] at hps12; rw [hps12] at hps11; rw [hps11] at hps10
  rw [hps10] at hps9; rw [hps9] at hps8; rw [hps8] at hps7; rw [hps7] at hps6; rw [hps6] at hps5
  rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
  rw [hps1] at hp hhold
  have m1 : ∀ {α} {a : α} {l : List α}, a ∈ a :: l := List.mem_cons_self
  have mS : ∀ {α} {a b : α} {l : List α}, a ∈ l → a ∈ b :: l := List.mem_cons_of_mem _
  have ih1 := (hhold _ m1).1 hΓ
  have ih2 := (hhold _ (mS m1)).1 hΓ
  have h3 := hR.prem (by decide) (hp _ (mS (mS m1)))
  have h4 := hR.prem (by decide) (hp _ (mS (mS (mS m1))))
  have h5 := hR.prem (by decide) (hp _ (mS (mS (mS (mS m1)))))
  have h6 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS m1))))))
  have h7 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS m1)))))))
  have h8 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS (mS m1))))))))
  have h9 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))
  have h10 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))))
  have h11 := hR.prem (by decide) (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))))
  have h12 := hR.prem (by decide)
    (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))))))
  have h13 := hR.prem (by decide)
    (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))))))
  have h14 := hR.prem (by decide)
    (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))))))))
  have h15 := hR.prem (by decide)
    (hp _ (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))))))))
  have ih16 := (hhold _
    (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1)))))))))))))))).2 hΓ
  have ih17 := (hhold _
    (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS (mS m1))))))))))))))))).2 hΓ
  simp only [List.map_cons, List.map_nil] at ih1 ih2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ih16 ih17
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce ih1 ih2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ih16 ih17
  obtain ⟨rfl, rfl, rfl⟩ := hce
  -- the inductive entry
  obtain ⟨kI, lps, ty, alls, ctors, np, ni, nn, klps, kty, kalls, kctors, isRec, isRefl, isUnsafe,
    hkI, hentry, hklps, _, _, _, hctors, hlkI⟩ := hind.ind (env_ind_sound hΓ.fam h4)
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hentry
  obtain ⟨⟨rfl, rfl⟩, ⟨hnp, hni, _⟩, _, rfl, _⟩ := hentry
  obtain ⟨kc, hkc, rfl⟩ := toKNameList?_single hctors
  -- the constructor entry
  obtain ⟨kc', kI', lps', ty', I', cidx, np', nf, klps', kty', isUnsafe', hkc', hkI', hcentry,
    hklps', hkty', hctorScope, hlkC⟩ := hind.ctor (env_ctor_sound hΓ.fam h5)
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hcentry
  obtain ⟨⟨rfl, rfl⟩, rfl, hcidx, ⟨hnp', hnf⟩, _⟩ := hcentry
  rw [hkc] at hkc'; cases hkc'
  rw [hkI] at hkI'; cases hkI'
  have hcidx' : cidx = 0 := by have := Term.code.inj hcidx; omega
  subst hcidx'
  rw [hnp] at hnp'
  have hnp'' : np = np' := by have := Term.code.inj hnp'; omega
  subst hnp''
  -- levels
  obtain ⟨kus, hkus, hsus⟩ := lvls_ok_sound hS hΓ.fam hΓ.lparams h8
  have hlenI := len_of_same_len hS hΓ.fam hkus hklps h6
  have hlenC := len_of_same_len hS hΓ.fam hkus hklps' h7
  -- the spine and the counts
  obtain ⟨asL, hasL, hspine⟩ := e_spine_sound hS hΓ.fam (accL := []) rfl h3
  obtain ⟨n1, n2, hn1, hn2, hna⟩ := nat_add_sound hS hΓ.fam h9
  rw [hnp] at hn1; rw [hni] at hn2
  have e1 : np = n1 := by have := Term.code.inj hn1; omega
  have e2 : ni = n2 := by have := Term.code.inj hn2; omega
  subst e1 e2
  obtain ⟨xsL, hxsL, hlen⟩ := list_len_sound hS hΓ.fam h10
  rw [hasL] at hxsL; cases hxsL
  rw [hna] at hlen
  have hlenA : asL.length = np + ni := by have := Term.code.inj hlen; omega
  -- the field index
  obtain ⟨ni', hi0, hi1, _⟩ := nat_succ_sound hS hΓ.fam h11
  obtain ⟨a, b', ha, hb, hab⟩ := nat_ble_sound hS hΓ.fam h12
  rw [hi1] at ha
  have ha' : a = ni' + 1 := by have := Term.code.inj ha; omega
  rw [hnf] at hb
  have hb' : nf = b' := by have := Term.code.inj hb; omega
  subst ha' hb'
  have hlt : ni' < nf := by
    cases hdec : decide (ni' + 1 ≤ nf) with
    | true => exact of_decide_eq_true hdec
    | false => rw [hdec] at hab; simp [boolTerm] at hab
  -- the parameters
  have htake := list_take_sound hS hΓ.fam hnp hasL h14
  have hle : np ≤ asL.length := by omega
  simp only [hle, ↓reduceIte] at htake
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at htake
  -- closedness of the arguments and of the subject
  have hcl2 := solWf_closed hwf (i := 2) (by decide)
  have hclArgs : ∀ x ∈ asL, hoClosedAt 0 x = true := by
    have h : hoClosedAt 0 (mkTApps (.app "Const" [hoSWKey τ 0 (.vLocal 4),
        hoSWKey τ 0 (.vLocal 5)]) asL) = true := by
      rw [hspine.1]; exact hcl2
    exact hoClosedAt_mkTApps_args h
  have hcl0 := solWf_closed hwf (i := 0) (by decide)
  intro ns Δ hloc
  obtain ⟨S₁, S₂, ST, hS₁, hS₂, hST, hsS₁, hsS₂, _, hd1⟩ := ih1 ns Δ hloc
  obtain ⟨ST', ST'', SS, hST', hST'', hSS, _, _, _, hd2⟩ := ih2 ns Δ hloc
  rw [hST] at hST' hST''; cases hST'; cases hST''
  obtain ⟨ksu, hksu, rfl⟩ := trTm_sort hSS
  -- the structure's type
  have hST2 : trTm ns 0 (mkTApps (.app "Const" [hoSWKey τ 0 (.vLocal 4), hoSWKey τ 0 (.vLocal 5)])
      asL) = some ST := by rw [hspine.1]; exact hST
  obtain ⟨h', asT, hh', hasT, rfl⟩ := trTm_mkTApps hST2
  obtain ⟨kI'', kus', hkI'', hkus', rfl⟩ := trTm_const_inv hh'
  rw [hkI] at hkI''; cases hkI''
  rw [hkus] at hkus'; cases hkus'
  have hlenT : asT.length = np + ni := by
    have := congrArg List.length hasT
    simp only [List.length_map] at this
    omega
  -- the flag
  have hflag := lvl_is_zero_sound hS hΓ.fam hksu h13
  -- the constructor's instantiated type, and the plain instance
  have hctyT : ∃ cty', trTm ns 0 (hoSWKey τ 0 (.vLocal 24)) = some cty' ∧
      ∀ X l, TypedDefEq true .semEqZero E eqs kps safety Δ cty' X (.sort l) →
        TypedDefEq true .semEqZero E eqs kps safety Δ (substLevelsRaw klps' kus kty') X (.sort l) := by
    by_cases hmono : klps' = []
    · subst hmono
      have h15' := h15
      rw [toKNameList?_eq_nil hklps'] at h15'
      have he := inst_lvls_nil hS hΓ.fam h15'
      have hk0 : kus = [] := List.eq_nil_of_length_eq_zero hlenC
      subst hk0
      refine ⟨kty', by rw [he]; exact trTm_nil_any 0 _ _ hkty', fun X l h => ?_⟩
      rw [substLevelsRaw_nil]; exact h
    · obtain ⟨R', hR', hal, hsR'⟩ := inst_lvls_tr hS hΓ.fam hlenC hsus hklps' hkus h15
        (trTm_nil_any 0 _ _ hkty') hctorScope
      exact ⟨R', hR', fun X l h => htele.conv hlkC (by omega) hmono hsus hlenC hal hsR' h⟩
  obtain ⟨cty', hcty', htrans⟩ := hctyT
  -- the walk over the parameters
  have hmapP : (asL.take np).map (trTm ns 0) = (asT.take np).map some := by
    rw [List.map_take, hasT, ← List.map_take]
  obtain ⟨fty', rTysP, domsP, bodiesP, lvlsP, hfty, hwP⟩ := ih16 ns Δ hloc cty' (asL.take np)
    (asT.take np) hcty' (by rw [htake]; exact toTList?_mkTList _) hmapP
    (fun x hx => hclArgs x (List.mem_of_mem_take hx))
  -- the walk over the fields
  obtain ⟨b, n, out', U, fb, rTysW, domsW, bodiesW, lvlsW, fL, fl, hmp, htgt, hout, hsout, hwW,
    hfin, hfield, hfl⟩ := ih17 ns Δ hloc fty' kI S₁ 0 hfty hkI hS₁ hcl0 rfl
  rw [hi0] at htgt
  have hn : n = ni' := by have := Term.code.inj htgt; omega
  subst hn
  simp only [Nat.zero_add] at hwW
  have hlenP : (asT.take np).length = np := by simp [List.length_take]; omega
  rw [hlenP] at hwP
  obtain ⟨U₀, hw, hU₀⟩ := (hwP.append hwW).rebase htrans
  obtain ⟨_, hrl, hdl, hbl, hll, h0, hlast, hsteps, hnext, hdeps⟩ := hw.facts
  have hargs : (asT.take np ++ (List.range n).map (fun j => RawExpr.proj kI j S₁)).length =
      np + n := by simp [hlenP]
  rw [hargs] at hrl hdl hbl hll hlast
  have hstr : RawExpr.mkAppList (.const kI kus) asT =
      RawExpr.mkAppList (.const kI kus) (asT.take np ++ asT.drop np) := by
    rw [List.take_append_drop]
  refine ⟨.proj kI n S₁, .proj kI n S₂, out', ?_, ?_, hout, by simpa [exprLevelsInScope] using hsS₁,
    by simpa [exprLevelsInScope] using hsS₂, hsout, ?_⟩
  · simp [trTm, hkI, hi0, toNat?, hS₁]
  · simp [trTm, hkI, hi0, toNat?, hS₂]
  refine TypedDefEq.projDF (ls := kus) (params := asT.take np) (indices := asT.drop np)
    (structLvl := ksu) (fieldLvl := fl) (fieldTy := out')
    (rTys := substLevelsRaw klps' kus kty' :: (rTysP.dropLast ++ rTysW).tail)
    (stepDoms := domsP ++ domsW) (stepBodies := bodiesP ++ bodiesW) (stepLvls := lvlsP ++ lvlsW)
    (stepNms := List.replicate (np + n) an) (stepBis := List.replicate (np + n) biD)
    (finalLvl := fL) (finalNm := an) (finalBody := fb) (finalBi := biD)
    rfl hlkI hlkC hlt hlenP (by simp [List.length_drop]; omega) hlenI hlenC hsus hctorScope
    (by rw [← hstr]; exact hd2) (by rw [← hstr]; exact hd1) hrl hll (by simp) hdl hbl (by simp) rfl
    ?_ ?_ ?_ ?_ hfield ?_
  · intro k
    have := hsteps k.val (by rw [hargs]; exact k.isLt)
    rw [getD_replicate, getD_replicate]
    exact this
  · intro k
    exact hnext k.val (by rw [hargs]; exact k.isLt)
  · intro k hk hnp' hdep
    have hb : b = true := by
      rcases hflag with ⟨hmp1, _⟩ | ⟨_, hne⟩
      · rw [hmp1] at hmp; exact mkBool_eq_tt hmp.symm
      · exact absurd hne hnp'
    subst hb
    exact hdeps k.val (by rw [hargs]; exact k.isLt) (getD_replicate_append_right hk k.isLt) hdep
  · rw [List.getD_eq_getElem?_getD, hlast]
    exact hU₀ _ _ hfin
  · rcases hflag with ⟨hmp1, hsem⟩ | ⟨_, hne⟩
    · rw [hmp1] at hmp
      have hb : b = true := mkBool_eq_tt hmp.symm
      rw [hfl hb]
      exact Or.inr (fun _ => rfl)
    · exact Or.inl hne

end ProjCase


/-! ## 8. Soundness of §4g with Lean's extension conversions -/

theorem convExtRules_concludeConv : ConcludesConv convExtRules := by
  intro r hr
  simp only [convExtRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem lpRules_no_walk_concl : noInferHeadIn ["cvp-params", "cvp-walk"] lpRules = true :=
  noInferHeadIn_lpRules (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The rule that concludes a derived walk judgment is a rule of the walk. -/
theorem walk_rule_of_concl {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {inst : ScopedInst String TTerm} (hr : ConvTheory maxNat store convExtAll inst) {h : String}
    (hh : h ∈ ["cvp-params", "cvp-walk"]) {args : List TTerm} (hc : inst.concl = .app h args) :
    ∃ r ∈ projWalkRules, InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hc; rw [hc] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> rcases hs with h' | h'
      · exact (not_store_of_head hS (by decide) h').elim
      · exact (not_natHostRel_of_head (by decide) h').elim
      · exact (not_store_of_head hS (by decide) h').elim
      · exact (not_natHostRel_of_head (by decide) h').elim
  | inferRule hmem hi =>
      rcases List.mem_append.mp hmem with hlp | hext
      · exact (inferInst_not_head_of_list lpRules_no_walk_concl hlp hi hh hc).elim
      · rcases List.mem_append.mp hext with hcv | hw
        · exfalso
          have hcc : ConcludesConv (convRules ++ convExtRules) := fun r hr' => by
            rcases List.mem_append.mp hr' with h1 | h1
            · exact convRules_concludeConv r h1
            · exact convExtRules_concludeConv r h1
          obtain ⟨cargs, hcs⟩ := hcc _ hcv
          have := inst_head_of_concl hi hcs (by decide) hc
          subst this
          simp at hh
        · exact ⟨_, hw, hi⟩

section RuleCasesPi

variable {maxNat : Nat} {store : TTerm → Prop} {R : ScopedInst String TTerm → Prop}
  {ext : Bool} {E : RawEnv} {kps : List KName} {safety : Safety}
  {J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop}

/-- `LeanKernelConv.cvPi_sound`, with its helper premise read through `HelpersAsKernel`: the
extended theory has judgments other than conversions. -/
theorem cvPi_sound_ext (hJ : ConvLaws ext E kps safety J)
    (hR : HelpersAsKernel maxNat store R) (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvPi inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable R Γ p)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
  obtain ⟨⟨L, hL⟩, ps', hrest, hmem⟩ := inv_prem_fresh_with hp1
    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hrest
  rw [inv_prem_nil hnil] at hps3
  have hlvl := hR.prem (by decide)
    (hp _ (hps1 ▸ List.mem_cons_of_mem _ (hmem _ (hps3 ▸ List.mem_cons_self))))
  simp only [PremHoldsCtx, ConvMotive, List.map_cons, List.map_nil] at ih1
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 hlvl
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨RA, RA', S, hA, hA', hS', hsA, hsA', hsS, hdA⟩ := ih1 hΓ _ _ hloc
  obtain ⟨ku, hku, rfl⟩ := trTm_sort hS'
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
  have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
  have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
  have hb := hL k hbk hkL'
  simp only [ConvMotive, List.map_cons, List.map_nil, lpFamHead_local] at hb
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
  rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3),
    hoSW_updLoc_ne (by decide : (6 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (4 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (5 : Nat) ≠ 3)] at hb
  have hΓ' := hΓ.push_local (freshAtom k) (.app "cdecl" [hoSW τ 0 (.loc 0)])
  have hloc' : LocalsTr ext kps (ctxLocals (("Local", .app "local-decl"
      [freshAtom k, .app "cdecl" [hoSW τ 0 (.loc 0)]]) :: Γ)) (k :: ns) (.cdecl RA :: Δ) := by
    rw [ctxLocals_cons_local]; exact .cdecl hloc hkns hA hsA
  obtain ⟨RB, RB', S2, hB, hB', hS2, hsB, hsB', hsS2, hdB⟩ := hb hΓ' _ _ hloc'
  obtain ⟨kv, hkv, rfl⟩ := trTm_sort hS2
  have e1 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 4) (by decide) hbk) hkns).mp hB
  have e2 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 5) (by decide) hbk) hkns).mp hB'
  simp only [exprLevelsInScope] at hsS hsS2
  have hsimax : Level.paramsInScope kps (.imax ku kv) = true := by
    simp [Level.paramsInScope, hsS, hsS2]
  obtain ⟨kw, hkw, hsem, _⟩ := lvl_norm_sound hS hΓ.fam (ku := .imax ku kv)
    (by simp [toKLevel?, hku, hkv]) hlvl
  obtain ⟨kw', hkw', hsw⟩ := lvl_norm_scope hS hΓ.fam hlvl
    (lvlOk_imax_iff.mpr ⟨⟨ku, hku, hsS⟩, ⟨kv, hkv, hsS2⟩⟩)
  rw [hkw] at hkw'; cases hkw'
  have hpi : J Δ (.forallE an RA RB biD) (.forallE an RA' RB' biD)
      (.sort (.imax ku kv)) := hJ.forallEDF hdA hdB
  have hsortc : J Δ (.sort (.imax ku kv)) (.sort kw)
      (.sort (.succ (.imax ku kv))) := hJ.sortDF hsimax hsw (fun ρ => (hsem ρ).symm)
  refine ⟨.forallE an RA RB biD, .forallE an RA' RB' biD, .sort kw, ?_, ?_, ?_, ?_, ?_, hsw,
    hJ.defeqDF hsortc hpi⟩
  · simp [trTm, hA, e1]
  · simp [trTm, hA', e2]
  · simp [trTm, hkw]
  · simp [exprLevelsInScope, hsA, hsB]
  · simp [exprLevelsInScope, hsA', hsB']


end RuleCasesPi


/-- **The induction.** Every judgment derived in the extended theory over Lean terms, in a
conversion context, means what its motive says: conversions mean `ConvMeaning`, walks their
meaning. -/
theorem convExt_sound_motive {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hst : StoreSim store E) (hind : StoreIndSim store E) (hquot : StoreQuotSim store E)
    (hpoly : PolyInstConv true .semEqZero E eqs kps safety)
    (htele : PolyInstTele .semEqZero E eqs kps safety) {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (ConvExtTheory maxNat store) Γ j) :
    ConvExtMotive .semEqZero E eqs kps safety Γ j := by
  have hR : HelpersAsKernel maxNat store (ConvExtTheory maxNat store) :=
    ConvExtTheory.helpersAsKernel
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
    obtain ⟨hr, hok⟩ := hr
    have hhold' : ∀ p ∈ inst.prems,
        PremHoldsCtx (ConvMotive true E kps safety (TypedDefEq true .semEqZero E eqs kps safety))
          Γ' p :=
      fun p hp1 => premHoldsCtx_mono (fun _ _ h => h.1) p (hhold p hp1)
    refine And.intro (fun hΓ' => ?_) (fun hΓ' => ?_)
    · cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "conv"
          · subst hh
            match args with
            | [t, s, A] =>
                show ConvMeaning true kps _ Γ' t s A
                obtain ⟨r, hrmem, hi⟩ := conv_rule_of_concl hS hr hcj
                rcases List.mem_append.mp hrmem with hcx | hw
                · rcases List.mem_append.mp hcx with hr15 | hr6
                  · simp only [convRules, List.mem_cons, List.not_mem_nil, or_false] at hr15
                    rcases hr15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl
                    · exact cvVar_sound hJ hcc hS hΓ' hi (prems_to_conv hR (by decide) hi hp) hcj
                    · exact cvSymm_sound hJ hΓ' hi hhold' hcj
                    · exact cvTrans_sound hJ hΓ' hi hhold' hcj
                    · exact cvSort_sound hJ hcc hS hΓ' hi (prems_to_conv hR (by decide) hi hp) hcj
                    · exact cvConst_sound hJ hcc hS hst hΓ' hi (prems_to_conv hR (by decide) hi hp)
                        hcj
                    · exact cvApp_sound hJ hΓ' hi hhold' hcj
                    · exact cvLam_sound hJ hΓ' hi hhold' hcj
                    · exact cvPi_sound_ext hJ hR hS hΓ' hi hp hhold' hcj
                    · exact cvRetype_sound hJ hΓ' hi hhold' hcj
                    · exact cvBeta_sound hJ hΓ' hi hhold' hcj
                    · exact cvEta_sound hJ hΓ' hi hhold' hcj
                    · exact cvIrrel_sound hJ hΓ' hi hhold' hcj
                    · exact cvDelta_sound hJ hcc hS hst hΓ' hi (prems_to_conv hR (by decide) hi hp)
                        hcj
                    · exact cvZeta_sound hJ rfl hΓ' hi hhold' hcj
                    · exact cvZvar_sound hJ hcc hS hi (prems_to_conv hR (by decide) hi hp) hcj
                  · simp only [convExtRules, List.mem_cons, List.not_mem_nil, or_false] at hr6
                    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact cvNatZero_sound hR hind hΓ' hi hp hhold' hcj
                    · exact cvNatSucc_sound hR hS hind hΓ' hi hp hhold' hcj
                    · exact cvStrLit_sound hR hS hst hΓ' hi hp hhold' hcj (hok _ _ _ hcj).1
                    · exact cvQuot_sound hR hS hquot hΓ' hi hp hhold' hcj
                    · exact cvProjBeta_sound hR hS hind hΓ' hi hp hhold' hcj
                    · exact cvStructEta_sound hR hS hind hΓ' hi hp hhold' hcj
                    · exact cvProj_sound hR hS hind htele hΓ' hi hp hhold hcj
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
                obtain ⟨r, hrmem, hi⟩ := walk_rule_of_concl hS hr (by decide) hcj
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
                  obtain ⟨r, hrmem, hi⟩ := walk_rule_of_concl hS hr (by decide) hcj
                  simp only [projWalkRules, List.mem_cons, List.not_mem_nil, or_false] at hrmem
                  rcases hrmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd (inst_head_of_concl hi rfl (by decide) hcj) (by decide)
                  · exact absurd (inst_head_of_concl hi rfl (by decide) hcj) (by decide)
                  · exact cvwHitFF_sound hΓ' hi hhold hcj
                  · exact cvwHitTT_sound hΓ' hi hhold hcj
                  · exact cvwStepFF_sound hR hS hΓ' hi hp hhold hcj
                  · exact cvwStepNdep_sound hR hS hΓ' hi hp hhold hcj
                  · exact cvwStepDep_sound hR hS hΓ' hi hp hhold hcj
              | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
              | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => trivial
            · simp [hh1, hh2]
      | _ => trivial

/-- **Soundness of §4g with Lean's extension conversions.** In the kernel with §4g, the seven
extension rules and the projection walk installed, every conversion derived over Lean terms
(`ConvExtTheory`) in a conversion context means the extended typed judgment `TypedDefEq true`
under the policy of Lean's kernel (`semEqZero`): the three terms translate, are scoped by the
universe parameters, and are related by `TypedDefEq` in the context's translation. The hypotheses
are those of `convRules_sound`, with the store's inductive and constructor entries simulated
(`StoreIndSim`), its quotient registrations read as the canonical installation
(`StoreQuotSim`), and, for universe-polymorphic constructors, `PolyInstTele`. -/
theorem convExt_sound {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hst : StoreSim store E) (hind : StoreIndSim store E) (hquot : StoreQuotSim store E)
    (hpoly : PolyInstConv true .semEqZero E eqs kps safety)
    (htele : PolyInstTele .semEqZero E eqs kps safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [t, s, A])) :
    ConvMeaning true kps (TypedDefEq true .semEqZero E eqs kps safety) Γ t s A :=
  (convExt_sound_motive hS hst hind hquot hpoly htele hd).1 hΓ

/-- In a universe-monomorphic environment the extended conversion is sound with no assumption on
instantiation. -/
theorem convExt_sound_monomorphic {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} (hst : StoreSim store E) (hind : StoreIndSim store E)
    (hquot : StoreQuotSim store E) (hmono : ∀ c ci, E.lookup c = some ci → ci.levelParams = [])
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [t, s, A])) :
    ConvMeaning true kps (TypedDefEq true .semEqZero E eqs kps safety) Γ t s A :=
  convExt_sound hS hst hind hquot (PolyInstConv.of_monomorphic hmono)
    (PolyInstTele.of_monomorphic hmono) hΓ hd


/-! ## 9. Controls

A derivation kit for the extended theory: helper judgments are derived in the typed theory of
`LeanKernelTyping` by its kit, and moved to the extended theory by conservativity; conversion and
walk judgments are rule instances read from a list of values (`tauOf`). -/

private theorem lpRules_no_conv : noInferHeadIn ["conv"] lpRules = true :=
  noInferHeadIn_lpRules (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

section Kit

variable {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx}

/-- A derivation of the kernel's own theory is one of the extended theory. -/
theorem lean_to_ext (hS : StoreHeadsOnly store) {j : TTerm}
    (h : SDerivable (LeanTheory maxNat store) Γ j) : SDerivable (ConvExtTheory maxNat store) Γ j :=
  h.mono fun inst hr => by
    cases hr with
    | storeFact hs =>
        refine ⟨.storeFact hs, fun t s A hc => ?_⟩
        dsimp only at hc; rw [hc] at hs
        rcases hs with h' | h'
        · exact (not_store_of_head hS (by decide) h').elim
        · exact (not_natHostRel_of_head (by decide) h').elim
    | inferRule hmem hi =>
        exact ⟨.inferRule (List.mem_append_left _ hmem) hi, fun t s A hc =>
          (inferInst_not_head_of_list lpRules_no_conv hmem hi List.mem_cons_self hc).elim⟩

/-- A helper judgment derived by the kit of the typed theory. -/
theorem kit_to_ext (hS : StoreHeadsOnly store) {h : String} {args : List TTerm}
    (hd : SDerivable (TypingTheory maxNat store []) Γ (.app h args))
    (hh : h ∉ typingDependentHeads) (hc : h ≠ "conv") :
    SDerivable (ConvExtTheory maxNat store) Γ (.app h args) :=
  lean_to_ext hS (conv_conservative convRules_concludeConv
    (typing_conservative (fun _ hr => (List.not_mem_nil hr).elim) hd
      (fun _ _ he => (Term.app.inj he).1 ▸ hh))
    (fun _ he => hc (Term.app.inj he).1))

/-- One rule instance of the extended theory, under a solution read from a list of values. -/
theorem cx_step {r : PaperRule} (hr : r ∈ lpRules ++ convExtAll) {vs : List TTerm} {bound : Nat}
    {c : TTerm} {ips : List (ScopedPrem String TTerm)} (hk : r.kind = .infer) (hc : r.concls = [c])
    (hwf : solWf r.nlocals bound (tauOf vs))
    (hpl : PremListInst (withNatHostRels maxNat store) lpFamHead r.isWild bound (tauOf vs) r.prems
      ips)
    (hp : ∀ p ∈ ips, SPremDerivable (ConvExtTheory maxNat store) Γ p) {j : TTerm}
    (hj : hoSW (tauOf vs) 0 c = j) (hok : LitsOkConv j) :
    SDerivable (ConvExtTheory maxNat store) Γ j := by
  subst hj
  exact SDerivable.rule (r := (⟨ips, hoSW (tauOf vs) 0 c⟩ : ScopedInst String TTerm))
    ⟨PaperTheory.inferRule hr ⟨c, tauOf vs, bound, hk, hc, hwf, hpl, rfl⟩, hok⟩ hp

/-- One rule instance of the extended theory without the restriction to Lean terms. -/
theorem cu_step {r : PaperRule} (hr : r ∈ lpRules ++ convExtAll) {vs : List TTerm} {bound : Nat}
    {c : TTerm} {ips : List (ScopedPrem String TTerm)} (hk : r.kind = .infer) (hc : r.concls = [c])
    (hwf : solWf r.nlocals bound (tauOf vs))
    (hpl : PremListInst (withNatHostRels maxNat store) lpFamHead r.isWild bound (tauOf vs) r.prems
      ips)
    (hp : ∀ p ∈ ips, SPremDerivable (ConvTheory maxNat store convExtAll) Γ p) {j : TTerm}
    (hj : hoSW (tauOf vs) 0 c = j) :
    SDerivable (ConvTheory maxNat store convExtAll) Γ j := by
  subst hj
  exact SDerivable.rule (r := (⟨ips, hoSW (tauOf vs) 0 c⟩ : ScopedInst String TTerm))
    (PaperTheory.inferRule hr ⟨c, tauOf vs, bound, hk, hc, hwf, hpl, rfl⟩) hp

/-- `(is-expr-var x)` for a generative name. -/
theorem cx_isVar (k : Nat) : SDerivable (ConvExtTheory maxNat store) Γ (.app "is-expr-var" [freshAtom k]) :=
  cx_step (List.mem_append_left _ (mem_lpRules_of_part9 (i := 22) rfl))
    (vs := freshAtom k :: List.replicate 17 tNil) (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.replicate, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨goodVal_fresh (Nat.lt_succ_self k), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl)
      (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl) .nil)))))))))
    prems_nil rfl (fun _ _ _ he => absurd (Term.app.inj he).1 (by decide))

theorem mem_cx_conv {r : PaperRule} (h : r ∈ convRules) : r ∈ lpRules ++ convExtAll :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))
theorem mem_cx_ext {r : PaperRule} (h : r ∈ convExtRules) : r ∈ lpRules ++ convExtAll :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem mem_cx_walk {r : PaperRule} (h : r ∈ projWalkRules) : r ∈ lpRules ++ convExtAll :=
  List.mem_append_right _ (List.mem_append_right _ h)

theorem litsOkConv_of {t s A : TTerm} (ht : litsOk t = true) (hs : litsOk s = true)
    (hA : litsOk A = true) : LitsOkConv (.app "conv" [t, s, A]) := by
  intro t' s' A' h
  simp only [Term.app.injEq, List.cons.injEq, true_and, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨ht, hs, hA⟩

theorem litsOkConv_ne {h : String} {args : List TTerm} (hh : h ≠ "conv") :
    LitsOkConv (.app h args) := by
  intro _ _ _ he
  exact absurd (Term.app.inj he).1 hh

/-- `(conv (Const c nil) (Const c nil) T)` for a stored constant without universe parameters. -/
theorem cx_convConst (hS : StoreHeadsOnly store) {c T : TTerm} {b : Nat}
    (hsig : store (.app "env-sig" [c, .app "sig" [tNil, T, tSafe]]))
    (hcur : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
    (hg : [c, tNil, T, tSafe, tSafe, tNil, tNil, T].all (goodVal b) = true)
    (hg1 : [c, .app "sig" [tNil, T, tSafe]].all (goodVal b) = true)
    (hok : LitsOkConv (.app "conv" [.app "Const" [c, tNil], .app "Const" [c, tNil], T])) :
    SDerivable (ConvExtTheory maxNat store) Γ
      (.app "conv" [.app "Const" [c, tNil], .app "Const" [c, tNil], T]) := by
  have hT : [T].all (goodVal b) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg ⊢
    exact hg.2.2.1
  have hsf : [tSafe].all (goodVal b) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg ⊢
    exact hg.2.2.2.1
  have hcs := kit_to_ext hS (d_constSig (maxNat := maxNat) (ts := []) (Γ := Γ) (b := b) hsig hg1)
    (by decide) (by decide)
  have hok' := kit_to_ext hS (d_safetyOk (maxNat := maxNat) (store := store) (ts := []) (Γ := Γ)
    (saf := tSafe) (b := b) hsf) (by decide) (by decide)
  have hsl := kit_to_ext hS (d_sameLenNil (maxNat := maxNat) (store := store) (ts := [])
    (Γ := Γ)) (by decide) (by decide)
  have hlo := kit_to_ext hS (d_lvlsOkNil (maxNat := maxNat) (store := store) (ts := [])
    (Γ := Γ)) (by decide) (by decide)
  have hle := kit_to_ext hS (d_lvlsEqNil (maxNat := maxNat) (store := store) (ts := [])
    (Γ := Γ)) (by decide) (by decide)
  have hil := kit_to_ext hS (d_instNil (maxNat := maxNat) (store := store) (ts := []) (Γ := Γ)
    (e := T) (b := b) hT) (by decide) (by decide)
  exact cx_step (mem_cx_conv (by simp [convRules])) (r := cvConst)
    (vs := [c, tNil, T, tSafe, tSafe, tNil, tNil, T]) (bound := b) rfl rfl
    (solWf_tauOf (Nat.le_refl _) hg)
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))
    (prems_cons (.req hcs) (prems_cons (.req (.assumption hcur))
      (prems_cons (.req hok') (prems_cons (.req hsl)
      (prems_cons (.req hlo) (prems_cons (.req hlo) (prems_cons (.req hle)
      (prems_cons (.req hil) prems_nil)))))))) rfl hok


theorem cx_store {a : TTerm} (h : store a) (hok : LitsOkConv a) :
    SDerivable (ConvExtTheory maxNat store) Γ a :=
  SDerivable.rule (r := (⟨[], a⟩ : ScopedInst String TTerm))
    ⟨PaperTheory.storeFact (Or.inl h), hok⟩ prems_nil

theorem cx_host {a : TTerm} (h : natHostRel maxNat a) (hok : LitsOkConv a) :
    SDerivable (ConvExtTheory maxNat store) Γ a :=
  SDerivable.rule (r := (⟨[], a⟩ : ScopedInst String TTerm))
    ⟨PaperTheory.storeFact (Or.inr h), hok⟩ prems_nil

theorem mem_cx_lp {r : PaperRule} (h : r ∈ lpRules) : r ∈ lpRules ++ convExtAll :=
  List.mem_append_left _ h

/-- `(conv x x A)` for a local `x : A` (`cv/var`). -/
theorem cx_var (hS : StoreHeadsOnly store) {x A : TTerm} {b : Nat}
    (hm : ("Local", Term.app "local-decl" [x, .app "cdecl" [A]]) ∈ Γ)
    (hg : [x, A].all (goodVal b) = true) (hok : LitsOkConv (.app "conv" [x, x, A])) :
    SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [x, x, A]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvVar) (vs := [x, A]) (bound := b) rfl rfl
    (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil)
    (prems_cons (.req (kit_to_ext hS (d_varType (maxNat := maxNat) (store := store) (ts := [])
      hm hg) (by decide) (by decide))) prems_nil) rfl hok

/-- `(conv s t A)` from `(conv t s A)` (`cv/symm`). -/
theorem cx_symm {t u A : TTerm} {b : Nat} (hg : [t, u, A].all (goodVal b) = true)
    (h : SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [t, u, A]))
    (hok : LitsOkConv (.app "conv" [u, t, A])) :
    SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [u, t, A]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvSymm) (vs := [t, u, A]) (bound := b) rfl rfl
    (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil) (prems_cons (.req h) prems_nil) rfl hok

/-- `(conv t u A)` from `(conv t m A)` and `(conv m u A)` (`cv/trans`). -/
theorem cx_trans {t m u A : TTerm} {b : Nat} (hg : [t, m, A, u].all (goodVal b) = true)
    (h1 : SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [t, m, A]))
    (h2 : SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [m, u, A]))
    (hok : LitsOkConv (.app "conv" [t, u, A])) :
    SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [t, u, A]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvTrans) (vs := [t, m, A, u]) (bound := b) rfl
    rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req h1) (prems_cons (.req h2) prems_nil)) rfl hok

/-- `(conv (App f a) (App g c) (B a))` from `(conv f g (Pi A B))` and `(conv a c A)` (`cv/app`),
with the codomain `B` given as a body under one binder. -/
theorem cx_app {f g A Bb a c : TTerm} {b : Nat} (hg : [f, g, A, .lam Bb, a, c].all (goodVal b) = true)
    (h1 : SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [f, g, .app "Pi" [A,
      .lam (hoSW (tauOf [f, g, A, .lam Bb, a, c]) 1 (.app "@apply" [.loc 3, .bvar 0]))]]))
    (h2 : SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [a, c, A])) {T : TTerm}
    (hT : hoSW (tauOf [f, g, A, .lam Bb, a, c]) 0 (.app "@apply" [.loc 3, .loc 4]) = T)
    (hok : LitsOkConv (.app "conv" [.app "App" [f, a], .app "App" [g, c], T])) :
    SDerivable (ConvExtTheory maxNat store) Γ (.app "conv" [.app "App" [f, a], .app "App" [g, c], T]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvApp) (vs := [f, g, A, .lam Bb, a, c])
    (bound := b) rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req h1) (prems_cons (.req h2) prems_nil)) (by rw [← hT]; rfl) hok

end Kit



/-! ### Negative controls over any store -/

section Negative

variable {maxNat : Nat} {store : TTerm → Prop} {Γ : TCtx}

/-- The first premise of a rule instance, when it is an atom. -/
theorem first_prem {R : ScopedInst String TTerm → Prop} {r : PaperRule} {p : String}
    {args : List TTerm} {rest : List PaperPrem} (hr : r.prems = .atom p args :: rest)
    {inst : ScopedInst String TTerm} (hi : InferInst (withNatHostRels maxNat store) lpFamHead r inst)
    (hp : ∀ q ∈ inst.prems, SPremDerivable R Γ q) :
    ∃ τ : HOSolution, SDerivable R Γ (.app p (args.map (hoSW τ 0))) := by
  obtain ⟨_, τ, _, _, _, _, hpi, _⟩ := hi
  rw [hr] at hpi
  obtain ⟨ps1, hps1, _⟩ := inv_prem_atom hpi
  rw [hps1] at hp
  exact ⟨τ, sprem_req' (hp _ List.mem_cons_self)⟩

/-- **Negative control, literals: the Prelude's `Nat` is required.** In a store whose entry for
`Nat` is not the Prelude's, no instance of `cv/natzero` or `cv/natsucc` has derivable premises:
their first premise reads that entry. -/
theorem natLit_needs_prelude (hΓ : CtxOnlyFamHeads Γ)
    (hno : ¬ store (.app "env-ind" [tNmNat, natEntryT])) {r : PaperRule}
    (hr : r = cvNatZero ∨ r = cvNatSucc) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead r inst) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable (ConvExtTheory maxNat store) Γ p := by
  intro hp
  have hfirst : ∃ rest, r.prems = .atom "env-ind" [tNmNat, natEntryT] :: rest := by
    rcases hr with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨_, hrest⟩ := hfirst
  obtain ⟨τ, h1⟩ := first_prem hrest hi hp
  have h1' : SDerivable (ConvExtTheory maxNat store) Γ (.app "env-ind" [tNmNat, natEntryT]) := h1
  exact hno (env_ind_sound hΓ (ConvExtTheory.helpersAsKernel
    (fun _ _ he => (Term.app.inj he).1 ▸ (by decide)) h1'))

/-- **Negative control, literals: `2` is not the successor of `0`.** No instance of `cv/natsucc`
relating `2` to `Nat.succ 0` has derivable premises: its premise `(Nat.succ 0 2)` fails. -/
theorem natSucc_refuses (hS : StoreHeadsOnly store) (hΓ : CtxOnlyFamHeads Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvNatSucc inst)
    (hc : inst.concl = .app "conv" [.app "NatLit" [.code 2],
      .app "App" [.app "Const" [tNmNatSucc, tNil], .app "NatLit" [.code 0]],
      .app "Const" [tNmNat, tNil]]) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable (ConvExtTheory maxNat store) Γ p := by
  intro hp
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, _⟩ := inv_prem_atom hp1
  rw [hps2] at hps1; rw [hps1] at hp
  have h2 := HelpersAsKernel.prem ConvExtTheory.helpersAsKernel (by decide)
    (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [tNmNat, tNmNatSucc, tNm1, tNm2, tNmStr, tNmAnon, tNil, hoSW, hoSWAppFrom, hoSWList,
    List.map, String.reduceEq, ↓reduceIte, Term.app.injEq, List.cons.injEq, true_and,
    and_true] at hce h2
  obtain ⟨hn, hk⟩ := hce
  rw [← hn, ← hk] at h2
  obtain ⟨m, hm0, hm2, _⟩ := nat_succ_sound hS hΓ h2
  have e0 := Term.code.inj hm0
  have e2 := Term.code.inj hm2
  omega

/-- **Negative control, quotients: no computation before the quotient is initialized.** In a store
that does not register `Quot.lift`, no instance of `cv/quot` has derivable premises: its premise
`(quot-ready unit tt)` fails. -/
theorem quot_needs_init (hS : StoreHeadsOnly store) (hΓ : CtxOnlyFamHeads Γ)
    (hno : ¬ store (.app "env-quot" [nmQuotLift, .app "qk-lift" []]))
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvQuot inst) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable (ConvExtTheory maxNat store) Γ p := by
  intro hp
  obtain ⟨τ, h1⟩ := first_prem (r := cvQuot) rfl hi hp
  have h1' : SDerivable (ConvExtTheory maxNat store) Γ
      (.app "quot-ready" [.app "unit" [], .app "tt" []]) := h1
  rcases quot_ready_sound hS hΓ (ConvExtTheory.helpersAsKernel
      (fun _ _ he => (Term.app.inj he).1 ▸ (by decide)) h1') with ⟨_, _, _, h3, _⟩ | ⟨hff, _⟩
  · exact hno h3
  · exact absurd hff (by decide)

/-- The head of an application spine. -/
def tAppHead : TTerm → TTerm
  | .app "App" [f, _] => tAppHead f
  | t => t

theorem tAppHead_mkTApps : ∀ (h : TTerm) (as : List TTerm),
    tAppHead (mkTApps h as) = tAppHead h
  | _, [] => rfl
  | h, a :: as => by
      rw [show mkTApps h (a :: as) = mkTApps (.app "App" [h, a]) as from rfl,
        tAppHead_mkTApps (.app "App" [h, a]) as]
      rfl

/-- Two application spines headed by constants have the same head constant name. -/
theorem mkTApps_const_inj {I us J vs : TTerm} {as bs : List TTerm}
    (h : mkTApps (.app "Const" [I, us]) as = mkTApps (.app "Const" [J, vs]) bs) : I = J := by
  have := congrArg tAppHead h
  rw [tAppHead_mkTApps, tAppHead_mkTApps] at this
  have e1 : tAppHead (.app "Const" [I, us]) = .app "Const" [I, us] := rfl
  have e2 : tAppHead (.app "Const" [J, vs]) = .app "Const" [J, vs] := rfl
  rw [e1, e2] at this
  simp only [Term.app.injEq, List.cons.injEq] at this
  exact this.2.1

/-- **What `cv/structeta` reads.** An instance whose premises are derivable concludes at a type
that is an application spine headed by a constant `I` whose store entry has one constructor, no
index and the recursive flag off. -/
theorem structEta_entry (hS : StoreHeadsOnly store) (hΓ : CtxOnlyFamHeads Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvStructEta inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (ConvExtTheory maxNat store) Γ p)
    {e s T : TTerm} (hc : inst.concl = .app "conv" [e, s, T]) :
    ∃ I us psL hdr np nn alls c fl fl', mkTApps (.app "Const" [I, us]) psL = T ∧
      store (.app "env-ind" [I, .app "ind-entry" [hdr, .app "ind-counts" [np, .code 0, nn],
        .app "imeta" [alls, .app "cons" [c, tNil],
          .app "ind-flags" [.app "ff" [], fl, fl']]]]) := by
  obtain ⟨_, τ, _, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, _⟩ := inv_prem_atom hp2
  rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp
  have h1 := env_ind_sound hΓ
    (HelpersAsKernel.prem ConvExtTheory.helpersAsKernel (by decide) (hp _ List.mem_cons_self))
  have h3 := HelpersAsKernel.prem ConvExtTheory.helpersAsKernel (by decide)
    (hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce h1 h3
  obtain ⟨-, -, rfl⟩ := hce
  obtain ⟨psL, _, hsp, _⟩ := e_spine_sound hS hΓ (accL := []) rfl h3
  exact ⟨_, _, psL, _, _, _, _, _, _, _, hsp, h1⟩

end Negative

/-! ### The control environment

`Nat` is the Prelude's, with `Nat.zero : Nat` and `Nat.succ : Nat → Nat`. `S : Type` is a
structure with one field, `S.mk : Prop → S`. The context has `s : S` and `P : Prop`, in a safe
declaration. The store holds the signatures, the inductive entries of `Nat` and `S`, and the
constructor entry of `S.mk`; binders are anonymous, as the kernel reads them. -/

namespace Ctl

def kS : KName := kN "S"
def kSmk : KName := kN "S.mk"
def nS : TTerm := nmT "S"
def nSmk : TTerm := nmT "S.mk"
def tS : TTerm := cT "S"
def tSmk : TTerm := cT "S.mk"
/-- `Prop → S`. -/
def tSmkTy : TTerm := .app "Pi" [tProp, .lam tS]
def nNat : TTerm := nmT "Nat"
def nZero : TTerm := nmT2 "Nat" "zero"
def nSucc : TTerm := nmT2 "Nat" "succ"
def tNatC : TTerm := cT "Nat"
def tZeroC : TTerm := .app "Const" [nZero, tNil]
def tSuccC : TTerm := .app "Const" [nSucc, tNil]
/-- `Nat → Nat`. -/
def tSuccTy : TTerm := .app "Pi" [tNatC, .lam tNatC]
def tFFF : TTerm := .app "ind-flags" [.app "ff" [], .app "ff" [], .app "ff" []]
def entryS : TTerm := .app "ind-entry" [.app "ihdr" [nS, tNil, tSort1],
  .app "ind-counts" [.code 0, .code 0, .code 0],
  .app "imeta" [.app "cons" [nS, tNil], .app "cons" [nSmk, tNil], tFFF]]
def entrySmk : TTerm := .app "ctor-entry" [.app "ihdr" [nSmk, tNil, tSmkTy], nS,
  .app "cinfo" [.code 0, .app "pair" [.code 0, .code 1], .app "ff" []]]

def sigNat : TTerm := .app "env-sig" [nNat, .app "sig" [tNil, tSort1, tSafe]]
def sigZero : TTerm := .app "env-sig" [nZero, .app "sig" [tNil, tNatC, tSafe]]
def sigSucc : TTerm := .app "env-sig" [nSucc, .app "sig" [tNil, tSuccTy, tSafe]]
def indNat : TTerm := .app "env-ind" [tNmNat, natEntryT]
def sigS : TTerm := .app "env-sig" [nS, .app "sig" [tNil, tSort1, tSafe]]
def sigSmk : TTerm := .app "env-sig" [nSmk, .app "sig" [tNil, tSmkTy, tSafe]]
def indS : TTerm := .app "env-ind" [nS, entryS]
def ctorSmk : TTerm := .app "env-ctor" [nSmk, entrySmk]

def store (a : TTerm) : Prop :=
  a = sigNat ∨ a = sigZero ∨ a = sigSucc ∨ a = indNat ∨ a = sigS ∨ a = sigSmk ∨ a = indS ∨
    a = ctorSmk

def natR : RawExpr := .const KName.natName []
def sR : RawExpr := .const kS []
def zeroInfo : RawConstInfo := .ctorInfo KName.natZeroName [] natR KName.natName 0 0 0 false
def succInfo : RawConstInfo :=
  .ctorInfo KName.natSuccName [] (.forallE an natR natR biD) KName.natName 1 0 1 false
def sInfo : RawConstInfo := .inductInfo kS [] (.sort (.succ .zero)) 0 0 0 [kS] [kSmk] false false false
def smkInfo : RawConstInfo := .ctorInfo kSmk [] (.forallE an (.sort .zero) sR biD) kS 0 0 1 false

def env : RawEnv where
  lookup n :=
    if n = KName.natName then some natPreludeInfo
    else if n = KName.natZeroName then some zeroInfo
    else if n = KName.natSuccName then some succInfo
    else if n = kS then some sInfo
    else if n = kSmk then some smkInfo
    else none
  quotInit := false

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    ci = natPreludeInfo ∨ ci = zeroInfo ∨ ci = succInfo ∨ ci = sInfo ∨ ci = smkInfo := by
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

theorem env_Nat : env.lookup KName.natName = some natPreludeInfo := by simp [env]
theorem env_zero : env.lookup KName.natZeroName = some zeroInfo := by
  simp [env, KName.natName, KName.natZeroName, KName.mkSimple, KName.mkStr2]
theorem env_succ : env.lookup KName.natSuccName = some succInfo := by
  simp [env, KName.natName, KName.natZeroName, KName.natSuccName, KName.mkSimple, KName.mkStr2]
theorem env_S : env.lookup kS = some sInfo := by
  simp [env, KName.natName, KName.natZeroName, KName.natSuccName, KName.mkSimple, KName.mkStr2,
    kS, kN]
theorem env_Smk : env.lookup kSmk = some smkInfo := by
  simp [env, KName.natName, KName.natZeroName, KName.natSuccName, KName.mkSimple, KName.mkStr2,
    kS, kSmk, kN]

theorem env_mono : ∀ c ci, env.lookup c = some ci → ci.levelParams = [] := by
  intro c ci h
  rcases env_lookup h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem store_heads : StoreHeadsOnly store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem storeSim : StoreSim store env where
  sig := by
    intro c sg h
    simp only [store, sigNat, sigZero, sigSucc, indNat, sigS, sigSmk, indS, ctorSmk,
      Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨_, _, tNil, tSort1, tSafe, rfl, env_Nat, rfl, rfl, rfl, rfl,
        by simp [natPreludeInfo, RawConstInfo.isUnsafe], by simp [natPreludeInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tNatC, tSafe, rfl, env_zero, rfl, rfl, rfl, rfl,
        by simp [zeroInfo, RawConstInfo.isUnsafe], by simp [zeroInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tSuccTy, tSafe, rfl, env_succ, rfl, rfl, rfl, rfl,
        by simp [succInfo, RawConstInfo.isUnsafe], by simp [succInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tSort1, tSafe, rfl, env_S, rfl, rfl, rfl, rfl,
        by simp [sInfo, RawConstInfo.isUnsafe], by simp [sInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tSmkTy, tSafe, rfl, env_Smk, rfl, rfl, rfl, rfl,
        by simp [smkInfo, RawConstInfo.isUnsafe], by simp [smkInfo, RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [store, sigNat, sigZero, sigSucc, indNat, sigS, sigSmk, indS, ctorSmk,
      Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact absurd h (by decide)

theorem storeIndSim : StoreIndSim store env where
  ind := by
    intro I e h
    simp only [store, sigNat, sigZero, sigSucc, indNat, sigS, sigSmk, indS, ctorSmk,
      Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨KName.natName, tNil, tSort1, .app "cons" [tNmNat, tNil],
        .app "cons" [tNmNatZero, .app "cons" [tNmNatSucc, tNil]], 0, 0, 0, [],
        .sort (.succ .zero), [KName.natName], [KName.natZeroName, KName.natSuccName], true, false,
        false, rfl, rfl, rfl, rfl, rfl, rfl, rfl, env_Nat⟩
    · exact ⟨kS, tNil, tSort1, .app "cons" [nS, tNil], .app "cons" [nSmk, tNil], 0, 0, 0, [],
        .sort (.succ .zero), [kS], [kSmk], false, false, false, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        env_S⟩
  ctor := by
    intro c e h
    simp only [store, sigNat, sigZero, sigSucc, indNat, sigS, sigSmk, indS, ctorSmk,
      Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kSmk, kS, tNil, tSmkTy, nS, 0, 0, 1, [], .forallE an (.sort .zero) sR biD, false, rfl,
      rfl, rfl, rfl, rfl, rfl, env_Smk⟩

theorem storeQuotSim : StoreQuotSim store env := by
  intro h
  simp only [store, sigNat, sigZero, sigSucc, indNat, sigS, sigSmk, indS, ctorSmk,
    Term.app.injEq, List.cons.injEq, and_true] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    exact absurd h (by decide)

def fvS : TTerm := freshAtom 0
def fvP : TTerm := freshAtom 1

/-- `s : S`, `P : Prop`, in a safe declaration. -/
def ctx : TCtx :=
  [("Local", .app "local-decl" [fvS, .app "cdecl" [tS]]),
   ("Local", .app "local-decl" [fvP, .app "cdecl" [tProp]]),
   ("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

theorem convCtx : ConvCtx env [] .safe ctx where
  fam := ctxOnlyFamHeads_cons (fam := "Local") (ctxOnlyFamHeads_cons (fam := "Local")
    (ctxOnlyFamHeads_cons (fam := "CtxSafety") ctxOnlyFamHeads_nil (by decide)) (by decide))
    (by decide)
  lparams := ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_cons_other (by decide)
    (ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_nil [])))
  safety := by
    intro f sv hm
    simp only [ctx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, rfl, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rfl
  tmpSig := by
    intro f c sg hm
    simp only [ctx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact absurd h (by decide)

theorem locals : LocalsTr true [] (ctxLocals ctx) [0, 1] [.cdecl sR, .cdecl (.sort .zero)] := by
  have h1 : LocalsTr true [] [(fvP, .app "cdecl" [tProp])] [1] [.cdecl (.sort .zero)] :=
    .cdecl .nil (by simp) (by simp [tProp, tZero, trTm, toKLevel?]) rfl
  have h0 : LocalsTr true [] [(fvS, .app "cdecl" [tS]), (fvP, .app "cdecl" [tProp])] [0, 1]
      [.cdecl sR, .cdecl (.sort .zero)] :=
    .cdecl h1 (by simp) (by simp [tS, cT, nmT, trTm, toKName?, toKLevelList?, sR, kS, kN]) rfl
  simpa [ctx, ctxLocals, localEntry?, fvS, fvP] using h0

theorem mem_safety : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ ctx := by
  simp [ctx]
theorem mem_s : ("Local", Term.app "local-decl" [fvS, .app "cdecl" [tS]]) ∈ ctx := by simp [ctx]
theorem mem_P : ("Local", Term.app "local-decl" [fvP, .app "cdecl" [tProp]]) ∈ ctx := by
  simp [ctx]

abbrev Th := ConvExtTheory 8 store

/-! #### Helper judgments in the control context -/

theorem host_succ01 : natHostRel 8 (.app "Nat.succ" [.code 0, .code 1]) := by
  simp [natHostRel, compute]; decide
theorem host_add000 : natHostRel 8 (.app "Nat.add" [.code 0, .code 0, .code 0]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩
theorem host_add011 : natHostRel 8 (.app "Nat.add" [.code 0, .code 1, .code 1]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩
theorem host_ble11 : natHostRel 8 (.app "Nat.ble" [.code 1, .code 1, .app "tt" []]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩

section Helpers

variable {Γ : TCtx}

theorem h_lvlOkZero : SDerivable Th Γ (.app "lvl-ok" [tZero]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 0) rfl)) (vs := []) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) rfl) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem h_lvlEqZero : SDerivable Th Γ (.app "lvl-eq" [tZero, tZero]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 61) rfl)) (vs := [tZero]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) rfl) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem h_lvlNormOne : SDerivable Th Γ (.app "lvl-norm" [tOne, tOne]) :=
  kit_to_ext store_heads (d_lvlNormOne (maxNat := 8) (store := store) (ts := []) (Γ := Γ))
    (by decide) (by decide)

/-- `(lvl-norm (l-imax 1 1) 1)`. -/
theorem h_lvlNormImaxOne : SDerivable Th Γ (.app "lvl-norm" [.app "l-imax" [tOne, tOne], tOne]) := by
  have hmax : SDerivable Th Γ (.app "lvl-mk-max" [tOne, tOne, tOne]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 16) rfl)) (vs := [tOne]) (bound := 0) rfl rfl
      (solWf_tauOf (Nat.le_refl _) rfl) .nil prems_nil rfl (litsOkConv_ne (by decide))
  have him : SDerivable Th Γ (.app "lvl-norm-imax" [tOne, tOne, tOne]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 21) rfl)) (vs := [tOne, tZero, tOne])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) rfl) (.cons .atom .nil)
      (prems_cons (.req hmax) prems_nil) rfl (litsOkConv_ne (by decide))
  exact cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 32) rfl))
    (vs := [tOne, tOne, tOne, tOne, tOne]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) rfl)
    (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req h_lvlNormOne) (prems_cons (.req h_lvlNormOne) (prems_cons (.req him)
      prems_nil))) rfl (litsOkConv_ne (by decide))

/-- `Prop : Type` (`cv/sort`). -/
theorem d_prop : SDerivable Th Γ (.app "conv" [tProp, tProp, tSort1]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvSort) (vs := [tZero, tZero]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) rfl) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req h_lvlOkZero) (prems_cons (.req h_lvlOkZero) (prems_cons (.req h_lvlEqZero)
      prems_nil))) rfl (litsOkConv_of rfl rfl rfl)

theorem d_S (hcur : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ) :
    SDerivable Th Γ (.app "conv" [tS, tS, tSort1]) :=
  cx_convConst store_heads (b := 0) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hcur
    (by decide) (by decide) (litsOkConv_of rfl rfl rfl)

end Helpers

/-! #### Positive control: a literal

`1 ≡ Nat.succ 0 : Nat`, by `cv/natsucc`, whose premise forms `Nat.succ 0` from `0 ≡ Nat.zero`
(`cv/natzero`). -/

theorem d_zeroC : SDerivable Th ctx (.app "conv" [tZeroC, tZeroC, tNatC]) :=
  cx_convConst store_heads (b := 0) (Or.inr (Or.inl rfl)) mem_safety (by decide) (by decide)
    (litsOkConv_of rfl rfl rfl)

theorem d_succC : SDerivable Th ctx (.app "conv" [tSuccC, tSuccC, tSuccTy]) :=
  cx_convConst store_heads (b := 0) (Or.inr (Or.inr (Or.inl rfl))) mem_safety (by decide)
    (by decide) (litsOkConv_of rfl rfl rfl)

/-- `0 ≡ Nat.zero : Nat` (`cv/natzero`). -/
theorem d_lit0 : SDerivable Th ctx (.app "conv" [.app "NatLit" [.code 0], tZeroC, tNatC]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvNatZero) (vs := []) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) rfl) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (litsOkConv_ne (by decide))))
      (prems_cons (.req d_zeroC) prems_nil)) rfl (litsOkConv_of rfl rfl rfl)

theorem d_lit00 : SDerivable Th ctx
    (.app "conv" [.app "NatLit" [.code 0], .app "NatLit" [.code 0], tNatC]) :=
  cx_trans (b := 0) (by decide) d_lit0 (cx_symm (b := 0) (by decide) d_lit0 (litsOkConv_of rfl rfl rfl))
    (litsOkConv_of rfl rfl rfl)

theorem d_succ0 : SDerivable Th ctx (.app "conv" [.app "App" [tSuccC, .app "NatLit" [.code 0]],
    .app "App" [tSuccC, .app "NatLit" [.code 0]], tNatC]) :=
  cx_app (Bb := tNatC) (b := 0) (by decide) d_succC d_lit00 rfl (litsOkConv_of rfl rfl rfl)

/-- **Positive control, a literal:** `1 ≡ Nat.succ 0 : Nat` (`cv/natsucc`). -/
theorem derive_lit1 : SDerivable Th ctx
    (.app "conv" [.app "NatLit" [.code 1], .app "App" [tSuccC, .app "NatLit" [.code 0]], tNatC]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvNatSucc) (vs := [.code 0, .code 1])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_host host_succ01 (litsOkConv_ne (by decide))))
      (prems_cons (.req d_succ0) prems_nil))) rfl (litsOkConv_of rfl rfl rfl)

/-- The translation of the control context. -/
def Δ : List RawLocalDecl := [.cdecl sR, .cdecl (.sort .zero)]

/-- The derivation means `natLitDF` at `1` in the control environment. -/
theorem lit1_typed : TypedDefEq true .semEqZero env (fun _ => False) [] .safe Δ (.natLit 1)
    (natLitToRaw 1) (.const KName.natName []) := by
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hd⟩ := convExt_sound_monomorphic (eqs := fun _ => False)
    store_heads storeSim storeIndSim storeQuotSim env_mono convCtx derive_lit1 _ _ locals
  have e1 : trTm [0, 1] 0 (.app "NatLit" [.code 1]) = some (.natLit 1) := by simp [trTm, toNat?]
  have e2 : trTm [0, 1] 0 (.app "App" [tSuccC, .app "NatLit" [.code 0]]) = some (natLitToRaw 1) := by
    simp [trTm, tSuccC, nSucc, nmT2, nmT, toKName?, toKLevelList?, toNat?, natLitToRaw,
      KName.natSuccName, KName.mkStr2, tNil]
  have e3 : trTm [0, 1] 0 tNatC = some (.const KName.natName []) := by
    simp [trTm, tNatC, cT, nmT, toKName?, toKLevelList?, KName.natName, KName.mkSimple]
  rw [e1] at ht; rw [e2] at hs; rw [e3] at hA
  cases ht; cases hs; cases hA
  exact hd

/-! #### Positive control: a projection of a local

`s.1 : Prop` for `s : S`, by `cv/proj`: the structure's sort is `Type`, so the walk reaches the field
at once (`cvw/hit-ff`). -/

/-- `Prop → S` converts with itself at `Type` (`cv/pi`). -/
theorem d_smkTy : SDerivable Th ctx (.app "conv" [tSmkTy, tSmkTy, tSort1]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvPi)
    (vs := [tProp, tProp, tOne, tNil, .lam tS, .lam tS, tOne, tOne]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons premInst_freshWith (.cons .atom .nil)))
    (prems_cons (.req d_prop)
      (prems_cons (.all [] fun _ _ => .withAssump (.req (d_S (List.mem_cons_of_mem _ mem_safety))))
      (prems_cons (.req h_lvlNormImaxOne) prems_nil))) rfl (litsOkConv_of rfl rfl rfl)

theorem d_params : SDerivable Th ctx (.app "cvp-params" [tSmkTy, tNil, tSmkTy]) :=
  cx_step (mem_cx_walk (by simp [projWalkRules])) (r := cvpNil) (vs := [tSmkTy]) (bound := 0) rfl
    rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

/-- The walk reaches field `0` at once: its type is `Prop` (`cvw/hit-ff`). -/
theorem d_walk {s : TTerm} (hs : goodVal 2 s = true) :
    SDerivable Th ctx (.app "cvp-walk" [nS, s, .app "ff" [], .code 0, .code 0, tSmkTy, tProp]) :=
  cx_step (mem_cx_walk (by simp [projWalkRules])) (r := cvwHitFF)
    (vs := [tSmkTy, tProp, .lam tS, tOne, tOne, nS, s, .code 0]) (bound := 2) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, hs, by decide⟩))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req d_smkTy) (prems_cons (.req d_prop) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem h_spineS : SDerivable Th ctx (.app "e-spine" [tS, tNil, tS, tNil]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 56) rfl)) (vs := [tS, tNil, tNil, tNil]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) .nil) prems_nil rfl
    (litsOkConv_ne (by decide))

/-- `(conv (Proj S 0 s) (Proj S 0 s) Prop)` for a term `s : S` (`cv/proj`). -/
theorem d_projS {s : TTerm} (hg : goodVal 2 s = true) (hlit : litsOk s = true)
    (hs : SDerivable Th ctx (.app "conv" [s, s, tS])) :
    SDerivable Th ctx (.app "conv" [.app "Proj" [nS, .code 0, s], .app "Proj" [nS, .code 0, s], tProp]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvProj)
    (vs := [s, s, tS, tOne, nS, tNil, tNil, tNil, tSort1, .code 0, .code 0, .code 0,
      .app "cons" [nS, tNil], nSmk, tFFF, tNil, tSmkTy, .code 1, .app "ff" [], .code 0, .code 0,
      .code 1, .app "ff" [], tNil, tSmkTy, tSmkTy, tProp]) (bound := 2) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      refine ⟨hg, hg, ?_⟩
      decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom .nil)))))))))))))))))
    (prems_cons (.req hs) (prems_cons (.req (d_S mem_safety)) (prems_cons (.req h_spineS)
      (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        (litsOkConv_ne (by decide))))
      (prems_cons (.req (kit_to_ext store_heads d_sameLenNil (by decide) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads d_sameLenNil (by decide) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads d_lvlsOkNil (by decide) (by decide)))
      (prems_cons (.req (cx_host host_add000 (litsOkConv_ne (by decide))))
      (prems_cons (.req (kit_to_ext store_heads d_listLenNil (by decide) (by decide)))
      (prems_cons (.req (cx_host host_succ01 (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_host host_ble11 (litsOkConv_ne (by decide))))
      (prems_cons (.req (kit_to_ext store_heads d_lvlIsZeroOne (by decide) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads (d_listTakeZero (xs := tNil) (b := 0) (by decide))
        (by decide) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads (d_instNil (e := tSmkTy) (b := 0) (by decide))
        (by decide) (by decide)))
      (prems_cons (.req d_params) (prems_cons (.req (d_walk hg)) prems_nil)))))))))))))))))
    rfl (litsOkConv_of (by simp [litsOk, litsOkList, litPayloadOk, hlit, nS, nmT])
      (by simp [litsOk, litsOkList, litPayloadOk, hlit, nS, nmT]) rfl)

/-- **Positive control, a projection of a local:** `s.1 : Prop` for `s : S` (`cv/proj`). -/
theorem derive_projLocal : SDerivable Th ctx
    (.app "conv" [.app "Proj" [nS, .code 0, fvS], .app "Proj" [nS, .code 0, fvS], tProp]) :=
  d_projS (by decide) (by decide)
    (cx_var store_heads (b := 2) mem_s (by decide) (litsOkConv_of rfl rfl rfl))

theorem projLocal_typed : TypedDefEq true .semEqZero env (fun _ => False) [] .safe Δ
    (.proj kS 0 (.bvar 0)) (.proj kS 0 (.bvar 0)) (.sort .zero) := by
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hd⟩ := convExt_sound_monomorphic (eqs := fun _ => False)
    store_heads storeSim storeIndSim storeQuotSim env_mono convCtx derive_projLocal _ _ locals
  have e1 : trTm [0, 1] 0 (.app "Proj" [nS, .code 0, fvS]) = some (.proj kS 0 (.bvar 0)) := by
    simp [trTm, nS, nmT, fvS, freshAtom, toKName?, toNat?, kS, kN] <;> rfl
  have e3 : trTm [0, 1] 0 tProp = some (.sort .zero) := by simp [trTm, tProp, tZero, toKLevel?]
  rw [e1] at ht hs; rw [e3] at hA
  cases ht; cases hs; cases hA
  exact hd

/-! #### Positive control: a projection of a constructor application

`(S.mk P).1 ≡ P : Prop` for `P : Prop`, by `cv/projbeta`. Its first premise forms the projection
of the constructor application by `cv/proj`. -/

def tMkP : TTerm := .app "App" [tSmk, fvP]

theorem d_mkP : SDerivable Th ctx (.app "conv" [tMkP, tMkP, tS]) :=
  cx_app (Bb := tS) (b := 2) (by decide)
    (cx_convConst store_heads (b := 0) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      mem_safety (by decide) (by decide) (litsOkConv_of rfl rfl rfl))
    (cx_var store_heads (b := 2) mem_P (by decide) (litsOkConv_of rfl rfl rfl)) rfl
    (litsOkConv_of rfl rfl rfl)

theorem h_spineMkP : SDerivable Th ctx
    (.app "e-spine" [tMkP, tNil, tSmk, .app "cons" [fvP, tNil]]) := by
  have hend : SDerivable Th ctx
      (.app "e-spine" [tSmk, .app "cons" [fvP, tNil], tSmk, .app "cons" [fvP, tNil]]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 56) rfl))
      (vs := [tSmk, tNil, tNil, .app "cons" [fvP, tNil]]) (bound := 2) rfl rfl
      (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) .nil) prems_nil rfl
      (litsOkConv_ne (by decide))
  exact cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 55) rfl))
    (vs := [tSmk, fvP, tNil, tSmk, .app "cons" [fvP, tNil]]) (bound := 2) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil) (prems_cons (.req hend) prems_nil)
    rfl (litsOkConv_ne (by decide))

theorem h_lenP : SDerivable Th ctx (.app "list-len" [.app "cons" [fvP, tNil], .code 1]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 73) rfl)) (vs := [tNil, .code 0, .code 1, fvP])
    (bound := 2) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (kit_to_ext store_heads d_listLenNil (by decide) (by decide)))
      (prems_cons (.req (cx_host host_succ01 (litsOkConv_ne (by decide)))) prems_nil))
    rfl (litsOkConv_ne (by decide))

theorem h_nthP : SDerivable Th ctx
    (.app "list-nth" [.app "cons" [fvP, tNil], .code 0, .app "some" [fvP]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 75) rfl)) (vs := [fvP, tNil]) (bound := 2) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

/-- **Positive control, a projection of a constructor application:** `(S.mk P).1 ≡ P : Prop`
(`cv/projbeta`). -/
theorem derive_projBeta : SDerivable Th ctx
    (.app "conv" [.app "Proj" [nS, .code 0, tMkP], fvP, tProp]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvProjBeta)
    (vs := [nS, tNil, tSort1, .code 0, .code 0, .code 0, .app "cons" [nS, tNil], nSmk, tFFF, tNil,
      tSmkTy, .code 1, .app "ff" [], .code 0, .code 1, tMkP, tNil, .app "cons" [fvP, tNil], .code 1,
      .code 0, fvP, tProp]) (bound := 2) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))))))))))
    (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_host host_succ01 (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_host host_ble11 (litsOkConv_ne (by decide))))
      (prems_cons (.req h_spineMkP)
      (prems_cons (.req (cx_host host_add011 (litsOkConv_ne (by decide))))
      (prems_cons (.req h_lenP)
      (prems_cons (.req (cx_host host_add000 (litsOkConv_ne (by decide))))
      (prems_cons (.req h_nthP)
      (prems_cons (.req (d_projS (by decide) (by decide) d_mkP))
      (prems_cons (.req (cx_var store_heads (b := 2) mem_P (by decide) (litsOkConv_of rfl rfl rfl)))
        prems_nil)))))))))))
    rfl (litsOkConv_of (by decide) rfl rfl)

theorem projBeta_typed : TypedDefEq true .semEqZero env (fun _ => False) [] .safe Δ
    (.proj kS 0 (.app (.const kSmk []) (.bvar 1))) (.bvar 1) (.sort .zero) := by
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hd⟩ := convExt_sound_monomorphic (eqs := fun _ => False)
    store_heads storeSim storeIndSim storeQuotSim env_mono convCtx derive_projBeta _ _ locals
  have e1 : trTm [0, 1] 0 (.app "Proj" [nS, .code 0, tMkP]) =
      some (.proj kS 0 (.app (.const kSmk []) (.bvar 1))) := by
    simp [trTm, tMkP, tSmk, cT, nS, nmT, fvP, freshAtom, toKName?, toKLevelList?, toNat?, kS, kSmk,
      kN] <;> rfl
  have e2 : trTm [0, 1] 0 fvP = some (.bvar 1) := by simp [trTm, fvP, freshAtom] <;> rfl
  have e3 : trTm [0, 1] 0 tProp = some (.sort .zero) := by simp [trTm, tProp, tZero, toKLevel?]
  rw [e1] at ht; rw [e2] at hs; rw [e3] at hA
  cases ht; cases hs; cases hA
  exact hd



/-! #### Negative controls in the control environment -/

/-- **Negative control, projections: `Nat` is not a structure.** `n.1` for `n : Nat` is refused:
the store's entry for `Nat` has two constructors, so no instance of `cv/proj` projecting out of
`Nat` has derivable premises. -/
theorem projNat_refused {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels 8 store) lpFamHead cvProj inst) {i s s' T : TTerm}
    (hc : inst.concl = .app "conv" [.app "Proj" [tNmNat, i, s], .app "Proj" [tNmNat, i, s'], T]) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable Th ctx p := by
  intro hp
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, _⟩ := inv_prem_atom hp3
  rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp
  have h4 := HelpersAsKernel.prem ConvExtTheory.helpersAsKernel (by decide)
    (hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))
  have hst := env_ind_sound convCtx.fam h4
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce hst
  obtain ⟨⟨hI, -⟩, -⟩ := hce
  rw [← hI] at hst
  simp only [store, sigNat, sigZero, sigSucc, indNat, sigS, sigSmk, indS, ctorSmk, natEntryT,
    entryS, Term.app.injEq, List.cons.injEq, String.reduceEq, false_and, and_false,
    true_and, and_true] at hst
  have hne : tNmNat ≠ nS := by decide
  simp [hne] at hst

/-- **Negative control, projections of a constructor application: the index is bounded.**
`(S.mk P).2` is refused: `S.mk` has one field, so no instance of `cv/projbeta` projecting field `1`
out of `S` has derivable premises. -/
theorem projBeta_out_of_range {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels 8 store) lpFamHead cvProjBeta inst) {e v T : TTerm}
    (hc : inst.concl = .app "conv" [.app "Proj" [nS, .code 1, e], v, T]) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable Th ctx p := by
  intro hp
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, _⟩ := inv_prem_atom hp3
  rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp
  have m1 : ∀ {α} {a : α} {l : List α}, a ∈ a :: l := List.mem_cons_self
  have mS : ∀ {α} {a b : α} {l : List α}, a ∈ l → a ∈ b :: l := List.mem_cons_of_mem _
  have h1 := env_ind_sound convCtx.fam
    (HelpersAsKernel.prem ConvExtTheory.helpersAsKernel (by decide) (hp _ m1))
  have h2 := env_ctor_sound convCtx.fam
    (HelpersAsKernel.prem ConvExtTheory.helpersAsKernel (by decide) (hp _ (mS m1)))
  have h3 := HelpersAsKernel.prem ConvExtTheory.helpersAsKernel (by decide) (hp _ (mS (mS m1)))
  have h4 := HelpersAsKernel.prem ConvExtTheory.helpersAsKernel (by decide)
    (hp _ (mS (mS (mS m1))))
  simp only [List.map_cons, List.map_nil] at h1 h2 h3 h4
  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, Term.app.injEq,
    List.cons.injEq, true_and, and_true] at hce h1 h2 h3 h4
  obtain ⟨⟨hI, hi1, -⟩, -⟩ := hce
  rw [← hI] at h1
  -- the inductive entry of `S` names `S.mk` with no parameters
  simp only [store, sigNat, sigZero, sigSucc, indNat, sigS, sigSmk, indS, ctorSmk, natEntryT,
    entryS, Term.app.injEq, List.cons.injEq, String.reduceEq, false_and, and_false,
    true_and, and_true, false_or, or_false] at h1
  obtain ⟨-, -, -, ⟨hc7, -⟩, -⟩ := h1
  rw [hc7] at h2
  simp only [store, sigNat, sigZero, sigSucc, indNat, sigS, sigSmk, indS, ctorSmk, natEntryT,
    entryS, entrySmk, Term.app.injEq, List.cons.injEq, String.reduceEq, false_and, and_false,
    true_and, and_true, false_or] at h2
  obtain ⟨-, -, ⟨-, hnf⟩, -⟩ := h2
  -- the field index `1` has the successor `2`, and `2 ≤ 1` fails
  rw [← hi1] at h3
  obtain ⟨m, hm1, hm2, _⟩ := nat_succ_sound store_heads convCtx.fam h3
  rw [hm2, hnf] at h4
  obtain ⟨a, b, ha, hb, hab⟩ := nat_ble_sound store_heads convCtx.fam h4
  have e1 := Term.code.inj hm1
  have e2 := Term.code.inj ha
  have e3 := Term.code.inj hb
  have hm : m = 1 := by omega
  have ha' : a = 2 := by omega
  have hb' : b = 1 := by omega
  subst hm ha' hb'
  exact absurd hab (by decide)

end Ctl


/-! ### The string control environment

A string literal unfolds through `Char`, `Char.ofNat`, `List.{u}`, `List.nil.{u}`, `List.cons.{u}`,
`String` and `String.ofList`, declared here as axioms with their Prelude signatures (binders
anonymous), beside the Prelude's `Nat`. Three constants are universe-polymorphic, so the control
discharges `PolyInstConv`; the constructors are `Nat.zero` and `Nat.succ`, so `PolyInstTele` holds.
The context is a safe declaration with no locals. -/

theorem mem_lpRules_of_part2 {r : PaperRule} {i : Nat} (h : lpRulesPart2[i]? = some r) :
    r ∈ lpRules := by
  simp only [lpRules, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (List.mem_of_getElem? h))))))))

namespace StrCtl

def nu : TTerm := nmT "u"
def tLu : TTerm := .app "l-param" [nu]
def tPs : TTerm := .app "cons" [nu, tNil]
def tZs : TTerm := .app "cons" [tZero, tNil]
def tSortSU : TTerm := .app "Sort" [.app "l-succ" [tLu]]
def nList : TTerm := nmT "List"
def nNil : TTerm := nmT2 "List" "nil"
def nCons : TTerm := nmT2 "List" "cons"
def nChar : TTerm := nmT "Char"
def nOfNat : TTerm := nmT2 "Char" "ofNat"
def nString : TTerm := nmT "String"
def nOfList : TTerm := nmT2 "String" "ofList"
def tCharC : TTerm := .app "Const" [nChar, tNil]
def tStringC : TTerm := .app "Const" [nString, tNil]
def tOfNatC : TTerm := .app "Const" [nOfNat, tNil]
def tOfListC : TTerm := .app "Const" [nOfList, tNil]
def tListU : TTerm := .app "Const" [nList, .app "cons" [tLu, tNil]]
def tList0 : TTerm := .app "Const" [nList, tZs]
def tNil0 : TTerm := .app "Const" [nNil, tZs]
def tCons0 : TTerm := .app "Const" [nCons, tZs]
/-- `List.nil.{u} : (α : Type u) → List.{u} α`, and its instance at `0`. -/
def tNilTy : TTerm := .app "Pi" [tSortSU, .lam (.app "App" [tListU, .bvar 0])]
def tNilTy0 : TTerm := .app "Pi" [tSort1, .lam (.app "App" [tList0, .bvar 0])]
/-- The body of `List.cons.{u}`'s type below `α`: `α → List α → List α`. -/
def consBody (L : TTerm) : TTerm :=
  .app "Pi" [.bvar 0, .lam (.app "Pi" [.app "App" [L, .bvar 1], .lam (.app "App" [L, .bvar 2])])]
def tConsTy : TTerm := .app "Pi" [tSortSU, .lam (consBody tListU)]
def tConsTy0 : TTerm := .app "Pi" [tSort1, .lam (consBody tList0)]
def tOfNatTy : TTerm := .app "Pi" [Ctl.tNatC, .lam tCharC]
def tListChar : TTerm := .app "App" [tList0, tCharC]
def tOfListTy : TTerm := .app "Pi" [tListChar, .lam tStringC]

def sigChar : TTerm := .app "env-sig" [nChar, .app "sig" [tNil, tSort1, tSafe]]
def sigOfNat : TTerm := .app "env-sig" [nOfNat, .app "sig" [tNil, tOfNatTy, tSafe]]
def sigNil : TTerm := .app "env-sig" [nNil, .app "sig" [tPs, tNilTy, tSafe]]
def sigCons : TTerm := .app "env-sig" [nCons, .app "sig" [tPs, tConsTy, tSafe]]
def sigString : TTerm := .app "env-sig" [nString, .app "sig" [tNil, tSort1, tSafe]]
def sigOfList : TTerm := .app "env-sig" [nOfList, .app "sig" [tNil, tOfListTy, tSafe]]

def store (a : TTerm) : Prop :=
  a = Ctl.sigNat ∨ a = Ctl.sigZero ∨ a = Ctl.sigSucc ∨ a = Ctl.indNat ∨ a = sigChar ∨ a = sigOfNat ∨ a = sigNil ∨
    a = sigCons ∨ a = sigString ∨ a = sigOfList

def listR (l : KLevel) : RawExpr := .const KName.listName [l]
def listTyR : RawExpr := .forallE an (.sort (.succ (.param uL))) (.sort (.succ (.param uL))) biD
def listNilTyR : RawExpr :=
  .forallE an (.sort (.succ (.param uL))) (.app (listR (.param uL)) (.bvar 0)) biD
def listConsTyR : RawExpr :=
  .forallE an (.sort (.succ (.param uL)))
    (.forallE an (.bvar 0) (.forallE an (.app (listR (.param uL)) (.bvar 1))
      (.app (listR (.param uL)) (.bvar 2)) biD) biD) biD
def charOfNatInfoS : RawConstInfo :=
  .axiomInfo KName.charOfNat [] (.forallE an Ctl.natR (.const KName.charName []) biD) false
def listInfoS : RawConstInfo := .axiomInfo KName.listName [uL] listTyR false
def listNilInfoS : RawConstInfo := .axiomInfo KName.listNilName [uL] listNilTyR false
def listConsInfoS : RawConstInfo := .axiomInfo KName.listConsName [uL] listConsTyR false
def stringOfListInfoS : RawConstInfo :=
  .axiomInfo KName.stringOfList [] (.forallE an listCharTy (.const KName.stringName []) biD) false

def env : RawEnv where
  lookup n :=
    if n = KName.natName then some natPreludeInfo
    else if n = KName.natZeroName then some Ctl.zeroInfo
    else if n = KName.natSuccName then some Ctl.succInfo
    else if n = KName.charName then some charInfo
    else if n = KName.charOfNat then some charOfNatInfoS
    else if n = KName.listName then some listInfoS
    else if n = KName.listNilName then some listNilInfoS
    else if n = KName.listConsName then some listConsInfoS
    else if n = KName.stringName then some stringInfo
    else if n = KName.stringOfList then some stringOfListInfoS
    else none
  quotInit := false

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    ci = natPreludeInfo ∨ ci = Ctl.zeroInfo ∨ ci = Ctl.succInfo ∨ ci = charInfo ∨ ci = charOfNatInfoS ∨
      ci = listInfoS ∨ ci = listNilInfoS ∨ ci = listConsInfoS ∨ ci = stringInfo ∨
      ci = stringOfListInfoS := by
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

theorem env_Nat : env.lookup KName.natName = some natPreludeInfo := rfl
theorem env_zero : env.lookup KName.natZeroName = some Ctl.zeroInfo := rfl
theorem env_succ : env.lookup KName.natSuccName = some Ctl.succInfo := rfl
theorem env_char : env.lookup KName.charName = some charInfo := rfl
theorem env_ofNat : env.lookup KName.charOfNat = some charOfNatInfoS := rfl
theorem env_list : env.lookup KName.listName = some listInfoS := rfl
theorem env_nil : env.lookup KName.listNilName = some listNilInfoS := rfl
theorem env_cons : env.lookup KName.listConsName = some listConsInfoS := rfl
theorem env_string : env.lookup KName.stringName = some stringInfo := rfl
theorem env_ofList : env.lookup KName.stringOfList = some stringOfListInfoS := rfl


theorem store_heads : StoreHeadsOnly store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, by decide⟩

theorem storeSim : StoreSim store env where
  sig := by
    intro c sg h
    simp only [store, Ctl.sigNat, Ctl.sigZero, Ctl.sigSucc, Ctl.indNat, sigChar, sigOfNat, sigNil,
      sigCons, sigString, sigOfList, Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨_, _, tNil, tSort1, tSafe, rfl, env_Nat, rfl, rfl, rfl, rfl,
        by simp [natPreludeInfo, RawConstInfo.isUnsafe],
        by simp [natPreludeInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, Ctl.tNatC, tSafe, rfl, env_zero, rfl, rfl, rfl, rfl,
        by simp [Ctl.zeroInfo, RawConstInfo.isUnsafe], by simp [Ctl.zeroInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, Ctl.tSuccTy, tSafe, rfl, env_succ, rfl, rfl, rfl, rfl,
        by simp [Ctl.succInfo, RawConstInfo.isUnsafe], by simp [Ctl.succInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tSort1, tSafe, rfl, env_char, rfl, rfl, rfl, rfl,
        by simp [charInfo, RawConstInfo.isUnsafe], by simp [charInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tOfNatTy, tSafe, rfl, env_ofNat, rfl, rfl, rfl, rfl,
        by simp [charOfNatInfoS, RawConstInfo.isUnsafe],
        by simp [charOfNatInfoS, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tPs, tNilTy, tSafe, rfl, env_nil, rfl, rfl, rfl, rfl,
        by simp [listNilInfoS, RawConstInfo.isUnsafe],
        by simp [listNilInfoS, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tPs, tConsTy, tSafe, rfl, env_cons, rfl, rfl, rfl, rfl,
        by simp [listConsInfoS, RawConstInfo.isUnsafe],
        by simp [listConsInfoS, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tSort1, tSafe, rfl, env_string, rfl, rfl, rfl, rfl,
        by simp [stringInfo, RawConstInfo.isUnsafe], by simp [stringInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tOfListTy, tSafe, rfl, env_ofList, rfl, rfl, rfl, rfl,
        by simp [stringOfListInfoS, RawConstInfo.isUnsafe],
        by simp [stringOfListInfoS, RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [store, Ctl.sigNat, Ctl.sigZero, Ctl.sigSucc, Ctl.indNat, sigChar, sigOfNat, sigNil,
      sigCons, sigString, sigOfList, Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

theorem storeIndSim : StoreIndSim store env where
  ind := by
    intro I e h
    simp only [store, Ctl.sigNat, Ctl.sigZero, Ctl.sigSucc, Ctl.indNat, sigChar, sigOfNat, sigNil,
      sigCons, sigString, sigOfList, Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨KName.natName, tNil, tSort1, .app "cons" [tNmNat, tNil],
      .app "cons" [tNmNatZero, .app "cons" [tNmNatSucc, tNil]], 0, 0, 0, [],
      .sort (.succ .zero), [KName.natName], [KName.natZeroName, KName.natSuccName], true, false,
      false, rfl, rfl, rfl, rfl, rfl, rfl, rfl, env_Nat⟩
  ctor := by
    intro c e h
    simp only [store, Ctl.sigNat, Ctl.sigZero, Ctl.sigSucc, Ctl.indNat, sigChar, sigOfNat, sigNil,
      sigCons, sigString, sigOfList, Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

theorem storeQuotSim : StoreQuotSim store env := by
  intro h
  simp only [store, Ctl.sigNat, Ctl.sigZero, Ctl.sigSucc, Ctl.indNat, sigChar, sigOfNat, sigNil,
    sigCons, sigString, sigOfList, Term.app.injEq, List.cons.injEq, and_true] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
    ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- A safe declaration with no locals. -/
def ctx : TCtx := [("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

theorem mem_safety : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ ctx := by
  simp [ctx]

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

/-- `List.{l} a : Type l` for `a : Type l`, at level-equivalent instantiations. -/
theorem env_listApp (pg : ProjGuardPolicy) {Γ : List RawLocalDecl} {l l' : KLevel}
    {a a' : RawExpr} (hl : Level.paramsInScope [] l = true) (hl' : Level.paramsInScope [] l' = true)
    (hsem : Level.SemEq l l')
    (ha : TypedDefEq true pg env (fun _ => False) [] .safe Γ a a' (.sort (.succ l))) :
    TypedDefEq true pg env (fun _ => False) [] .safe Γ (.app (.const KName.listName [l]) a)
      (.app (.const KName.listName [l']) a') (.sort (.succ l)) := by
  have hc := TypedDefEq.constDF (ext := true) (pg := pg) (E := env) (eqs := fun _ => False)
    (ps := []) (safety := .safe) (Γ := Γ) (ls := [l]) (ls' := [l']) (c := KName.listName)
    (ci := listInfoS) rfl
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide) (by simpa using hl)
    (by simpa using hl') rfl (.cons hsem .nil)
  simp only [listInfoS, RawConstInfo.levelParams, RawConstInfo.type, listTyR, substLevelsRaw,
    substLevelRaw, Level.lookupParam, beq_self_eq_true, ↓reduceIte, Option.getD_some] at hc
  exact .appDF hc ha

/-- The control environment's universe-polymorphic constants convert at level-equivalent
instantiations. -/
theorem polyInstConv (pg : ProjGuardPolicy) : PolyInstConv true pg env (fun _ => False) [] .safe where
  type := by
    intro Γ c ci ls T hc _ hne hls hlen hal hs
    rcases env_lookup hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        simp only [listInfoS, RawConstInfo.levelParams, RawConstInfo.type, listTyR,
          substLevelsRaw, substLevelRaw, Level.lookupParam, beq_self_eq_true, ↓reduceIte,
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
      | [], hlen, _, _ => simp [listInfoS, RawConstInfo.levelParams] at hlen
      | _ :: _ :: _, hlen, _, _ => simp [listInfoS, RawConstInfo.levelParams] at hlen
    · match ls, hlen, hls, hal with
      | [l], _, hls, hal =>
        have hl : Level.paramsInScope [] l = true := hls l List.mem_cons_self
        have hsl : Level.paramsInScope [] (.succ l) = true := by
          simpa [Level.paramsInScope] using hl
        simp only [listNilInfoS, RawConstInfo.levelParams, RawConstInfo.type, listNilTyR, listR,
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
                    (env_listApp pg hl hs.2 (fun ρ => (h2 ρ).symm) (.bvar .zeroC))⟩
      | [], hlen, _, _ => simp [listNilInfoS, RawConstInfo.levelParams] at hlen
      | _ :: _ :: _, hlen, _, _ => simp [listNilInfoS, RawConstInfo.levelParams] at hlen
    · match ls, hlen, hls, hal with
      | [l], _, hls, hal =>
        have hl : Level.paramsInScope [] l = true := hls l List.mem_cons_self
        have hsl : Level.paramsInScope [] (.succ l) = true := by
          simpa [Level.paramsInScope] using hl
        simp only [listConsInfoS, RawConstInfo.levelParams, RawConstInfo.type, listConsTyR, listR,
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
                                  (env_listApp pg hl hs.2.1 (fun ρ => (h3 ρ).symm)
                                    (.bvar (.succ .zeroC)))
                                  (env_listApp pg hl hs.2.2 (fun ρ => (h4 ρ).symm)
                                    (.bvar (.succ (.succ .zeroC))))))⟩
      | [], hlen, _, _ => simp [listConsInfoS, RawConstInfo.levelParams] at hlen
      | _ :: _ :: _, hlen, _, _ => simp [listConsInfoS, RawConstInfo.levelParams] at hlen
    · exact absurd rfl hne
    · exact absurd rfl hne
  value := by
    intro Γ c ci val ls V hc _ hne hdv
    rcases env_lookup hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hdv

/-- The constructors are `Nat.zero` and `Nat.succ`, universe-monomorphic. -/
theorem polyInstTele (pg : ProjGuardPolicy) : PolyInstTele pg env (fun _ => False) [] .safe :=
  .of_ctorsMonomorphic fun hc _ => by
    rcases env_lookup hc with h | h | h | h | h | h | h | h | h | h <;> cases h <;> rfl


/-! #### Derivations in the string control environment -/

abbrev Th := ConvExtTheory 8 store

theorem goodVal_code (b : Nat) (n : Int) : goodVal b (.code n) = true := by
  simp [goodVal, locallyClosed, noMeta, namesOf, hoIsNormal, hoHasText]

theorem goodVal_natLit (b : Nat) (n : Int) : goodVal b (.app "NatLit" [.code n]) = true := by
  simp [goodVal, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
    hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList]

theorem litsOk_natLit (n : Nat) : litsOk (.app "NatLit" [.code (n : Int)]) = true := by
  simp [litsOk, litsOkList, litPayloadOk, toNat?]

theorem goodVal_succApp (b : Nat) (n : Int) :
    goodVal b (.app "App" [Ctl.tSuccC, .app "NatLit" [.code n]]) = true := by
  simp [goodVal, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
    hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, Ctl.tSuccC, Ctl.nSucc, nmT2, nmT, tNil]

/-- `(Nat.succ n n+1)` below the numeral size of the control theory. -/
theorem host_succ_of {n : Nat} (h : n + 1 < 2 ^ 64) :
    natHostRel 8 (.app "Nat.succ" [.code (n : Int), .code ((n + 1 : Nat) : Int)]) := by
  simp only [natHostRel]
  rw [compute_some_iff]
  refine ⟨n, 0, ?_, ?_, ?_, ?_⟩
  · simp [naturals, NatOp.arity]
  · simp [refusedBefore]
  · have hlog : (n + 1).log2 < 64 := (Nat.log2_lt (by omega)).2 h
    have h0 : (n + 1).log2 / 64 = 0 := Nat.div_eq_of_lt hlog
    simp [refusedAfter, NatOp.value, natSizeBytes, h0]
  · simp [NatOp.result]

section Lits

variable {Γ : TCtx} (hcur : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
include hcur

theorem d_zeroC : SDerivable Th Γ (.app "conv" [Ctl.tZeroC, Ctl.tZeroC, Ctl.tNatC]) :=
  cx_convConst store_heads (b := 0) (Or.inr (Or.inl rfl)) hcur (by decide) (by decide)
    (litsOkConv_of rfl rfl rfl)

theorem d_succC : SDerivable Th Γ (.app "conv" [Ctl.tSuccC, Ctl.tSuccC, Ctl.tSuccTy]) :=
  cx_convConst store_heads (b := 0) (Or.inr (Or.inr (Or.inl rfl))) hcur (by decide) (by decide)
    (litsOkConv_of rfl rfl rfl)

theorem d_lit0 : SDerivable Th Γ (.app "conv" [.app "NatLit" [.code 0], Ctl.tZeroC, Ctl.tNatC]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvNatZero) (vs := []) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) rfl) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (litsOkConv_ne (by decide)))) (prems_cons (.req (d_zeroC hcur)) prems_nil)) rfl
    (litsOkConv_of rfl rfl rfl)

/-- Every literal below `2 ^ 64` converts with itself at `Nat`, through its constructor form
(`cv/natzero`, `cv/natsucc`). -/
theorem d_litRefl : ∀ n : Nat, n < 2 ^ 64 →
    SDerivable Th Γ (.app "conv" [.app "NatLit" [.code (n : Int)], .app "NatLit" [.code (n : Int)],
      Ctl.tNatC])
  | 0, _ => cx_trans (b := 0) (by decide) (d_lit0 hcur)
      (cx_symm (b := 0) (by decide) (d_lit0 hcur) (litsOkConv_of rfl rfl rfl))
      (litsOkConv_of rfl rfl rfl)
  | n + 1, h => by
    have ih := d_litRefl n (by omega)
    have gl := goodVal_natLit 0 (n : Int)
    have gl1 := goodVal_natLit 0 ((n + 1 : Nat) : Int)
    have happ : SDerivable Th Γ (.app "conv" [.app "App" [Ctl.tSuccC, .app "NatLit" [.code (n : Int)]],
        .app "App" [Ctl.tSuccC, .app "NatLit" [.code (n : Int)]], Ctl.tNatC]) :=
      cx_app (Bb := Ctl.tNatC) (b := 0)
        (by simp only [List.all_cons, List.all_nil, gl, Bool.and_true]; decide) (d_succC hcur) ih rfl
        (litsOkConv_of (by simp [litsOk, litsOkList, litPayloadOk, toNat?, Ctl.tSuccC, Ctl.nSucc,
          nmT2, nmT, tNil]) (by simp [litsOk, litsOkList, litPayloadOk, toNat?, Ctl.tSuccC,
          Ctl.nSucc, nmT2, nmT, tNil]) rfl)
    have hs : SDerivable Th Γ (.app "conv" [.app "NatLit" [.code ((n + 1 : Nat) : Int)],
        .app "App" [Ctl.tSuccC, .app "NatLit" [.code (n : Int)]], Ctl.tNatC]) :=
      cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvNatSucc)
        (vs := [.code (n : Int), .code ((n + 1 : Nat) : Int)]) (bound := 0) rfl rfl
        (solWf_tauOf (Nat.le_refl _) (by simp [goodVal_code]))
        (.cons .atom (.cons .atom (.cons .atom .nil)))
        (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          (litsOkConv_ne (by decide))))
          (prems_cons (.req (cx_host (host_succ_of h) (litsOkConv_ne (by decide))))
          (prems_cons (.req happ) prems_nil))) rfl
        (litsOkConv_of (litsOk_natLit _) (by simp [litsOk, litsOkList, litPayloadOk, toNat?,
          Ctl.tSuccC, Ctl.nSucc, nmT2, nmT, tNil]) rfl)
    have hok := litsOk_natLit (n + 1)
    have gs := goodVal_succApp 0 (n : Int)
    exact cx_trans (b := 0)
      (by simp only [List.all_cons, List.all_nil, gl1, gs, Bool.and_true]; decide)
      hs (cx_symm (b := 0)
        (by simp only [List.all_cons, List.all_nil, gl1, gs, Bool.and_true]; decide)
        hs (litsOkConv_of (by simp [litsOk, litsOkList, litPayloadOk, toNat?, Ctl.tSuccC,
          Ctl.nSucc, nmT2, nmT, tNil]) hok rfl)) (litsOkConv_of hok hok rfl)

end Lits

section Levels

variable {Γ : TCtx}

theorem h_lvlOkZero : SDerivable Th Γ (.app "lvl-ok" [tZero]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 0) rfl)) (vs := []) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) rfl) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem h_lvlsOkZs : SDerivable Th Γ (.app "lvls-ok" [tZs]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 6) rfl)) (vs := [tZero, tNil]) (bound := 0) rfl
    rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req h_lvlOkZero) (prems_cons (.req (kit_to_ext store_heads d_lvlsOkNil
      (by decide) (by decide))) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem h_lvlsEqZs : SDerivable Th Γ (.app "lvls-eq" [tZs, tZs]) := by
  have heq : SDerivable Th Γ (.app "lvl-eq" [tZero, tZero]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 61) rfl)) (vs := [tZero]) (bound := 0) rfl rfl
      (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))
  exact cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 64) rfl)) (vs := [tZero, tZero, tNil, tNil])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req heq) (prems_cons (.req (kit_to_ext store_heads d_lvlsEqNil (by decide)
      (by decide))) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem h_len1 {x : TTerm} (hx : goodVal 0 x = true) :
    SDerivable Th Γ (.app "list-len" [.app "cons" [x, tNil], .code 1]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 73) rfl)) (vs := [tNil, .code 0, .code 1, x])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, hx, Bool.and_true]; decide))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (kit_to_ext store_heads d_listLenNil (by decide) (by decide)))
      (prems_cons (.req (cx_host Ctl.host_succ01 (litsOkConv_ne (by decide)))) prems_nil))
    rfl (litsOkConv_ne (by decide))

theorem h_sameZs : SDerivable Th Γ (.app "same-len" [tZs, tPs, .app "tt" []]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 71) rfl))
    (vs := [tZs, .code 1, tPs, .code 1, .app "tt" []]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (h_len1 (x := tZero) (by decide)))
      (prems_cons (.req (h_len1 (x := nu) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads (d_eqB 1) (by decide) (by decide))) prems_nil)))
    rfl (litsOkConv_ne (by decide))

theorem h_subU : SDerivable Th Γ (.app "lvl-subst" [tPs, tZs, tLu, tZero]) := by
  have hlkp : SDerivable Th Γ (.app "lvl-lkp" [nu, tPs, tZs, tZero]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 34) rfl)) (vs := [nu, tNil, tZero, tNil])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
      (litsOkConv_ne (by decide))
  exact cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 37) rfl)) (vs := [nu, tPs, tZs, tZero])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil)
    (prems_cons (.req hlkp) prems_nil) rfl (litsOkConv_ne (by decide))

theorem h_subSU : SDerivable Th Γ (.app "lvl-subst" [tPs, tZs, .app "l-succ" [tLu], tOne]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 38) rfl)) (vs := [tPs, tZs, tLu, tZero, tOne])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req h_subU) (prems_cons (.req (kit_to_ext store_heads d_lvlMkSuccZero (by decide)
      (by decide))) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem h_subsU : SDerivable Th Γ (.app "lvls-subst" [tPs, tZs, .app "cons" [tLu, tNil], tZs]) := by
  have hnil : SDerivable Th Γ (.app "lvls-subst" [tPs, tZs, tNil, tNil]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 41) rfl)) (vs := [tPs, tZs]) (bound := 0) rfl
      rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))
  exact cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 42) rfl))
    (vs := [tPs, tZs, tLu, tZero, tNil, tNil]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req h_subU) (prems_cons (.req hnil) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem i_sort : SDerivable Th Γ (.app "inst-lvls" [tPs, tZs, tSortSU, tSort1]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 1) rfl))
    (vs := [tPs, tZs, .app "l-succ" [tLu], tOne]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) (.cons .atom .nil))
    (prems_cons (.req h_subSU) prems_nil) rfl (litsOkConv_ne (by decide))

theorem i_list : SDerivable Th Γ (.app "inst-lvls" [tPs, tZs, tListU, tList0]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 2) rfl))
    (vs := [tPs, tZs, .app "cons" [tLu, tNil], tZs, nList]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) (.cons .atom .nil))
    (prems_cons (.req h_subsU) prems_nil) rfl (litsOkConv_ne (by decide))

theorem i_var (k : Nat) : SDerivable Th Γ (.app "inst-lvls" [tPs, tZs, freshAtom k, freshAtom k]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 5) rfl)) (vs := [tPs, freshAtom k, tZs])
    (bound := k + 1) rfl rfl (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨rfl, goodVal_fresh (Nat.lt_succ_self k), rfl⟩))
    (.cons (.neq rfl) (.cons .atom .nil)) (prems_cons (.req (cx_isVar k)) prems_nil) rfl
    (litsOkConv_ne (by decide))

theorem goodVal_listApp (L : TTerm) (hL : goodVal 0 L = true) (k : Nat) :
    goodVal (k + 1) (.app "App" [L, freshAtom k]) = true := by
  simp only [goodVal, Bool.and_eq_true] at hL ⊢
  simp_all [freshAtom, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
    hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList]

theorem i_listVar (k : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [tPs, tZs, .app "App" [tListU, freshAtom k],
      .app "App" [tList0, freshAtom k]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
    (vs := [tPs, tZs, tListU, tList0, freshAtom k, freshAtom k]) (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨rfl, rfl, rfl, rfl, goodVal_fresh (Nat.lt_succ_self k),
        goodVal_fresh (Nat.lt_succ_self k)⟩))
    (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req i_list) (prems_cons (.req (i_var k)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

/-- `List.nil.{u}`'s type at `0`. -/
theorem i_nilTy : SDerivable Th Γ (.app "inst-lvls" [tPs, tZs, tNilTy, tNilTy0]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [tPs, tZs, tSortSU, tSort1, tNil, .lam (.app "App" [tListU, .bvar 0]),
      .lam (.app "App" [tList0, .bvar 0])]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req i_sort) (prems_cons (.all [] fun k _ => .req (i_listVar k)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem i_cons3 (k : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [tPs, tZs,
      .app "Pi" [.app "App" [tListU, freshAtom k], .lam (.app "App" [tListU, freshAtom k])],
      .app "Pi" [.app "App" [tList0, freshAtom k], .lam (.app "App" [tList0, freshAtom k])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [tPs, tZs, .app "App" [tListU, freshAtom k], .app "App" [tList0, freshAtom k], tNil,
      .lam (.app "App" [tListU, freshAtom k]), .lam (.app "App" [tList0, freshAtom k])])
    (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      refine ⟨rfl, rfl, goodVal_listApp _ rfl k, goodVal_listApp _ rfl k, rfl, ?_, ?_⟩ <;>
      · simp [goodVal, freshAtom, tListU, tList0, tLu, nu, tZs, nList, nmT, tNil, tZero,
          locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList, hoIsNormal,
          hoIsNormalList, hoHasText, hoHasTextList]))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (i_listVar k)) (prems_cons (.all [] fun _ _ => .req (i_listVar k))
      prems_nil)) rfl (litsOkConv_ne (by decide))

theorem i_cons2 (k : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [tPs, tZs,
      .app "Pi" [freshAtom k, .lam (.app "Pi" [.app "App" [tListU, freshAtom k],
        .lam (.app "App" [tListU, freshAtom k])])],
      .app "Pi" [freshAtom k, .lam (.app "Pi" [.app "App" [tList0, freshAtom k],
        .lam (.app "App" [tList0, freshAtom k])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [tPs, tZs, freshAtom k, freshAtom k, tNil,
      .lam (.app "Pi" [.app "App" [tListU, freshAtom k], .lam (.app "App" [tListU, freshAtom k])]),
      .lam (.app "Pi" [.app "App" [tList0, freshAtom k], .lam (.app "App" [tList0, freshAtom k])])])
    (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      refine ⟨rfl, rfl, goodVal_fresh (Nat.lt_succ_self k), goodVal_fresh (Nat.lt_succ_self k),
        rfl, ?_, ?_⟩ <;>
      · simp [goodVal, freshAtom, tListU, tList0, tLu, nu, tZs, nList, nmT, tNil, tZero,
          locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList, hoIsNormal,
          hoIsNormalList, hoHasText, hoHasTextList]))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (i_var k)) (prems_cons (.all [] fun _ _ => .req (i_cons3 k)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

/-- `List.cons.{u}`'s type at `0`. -/
theorem i_consTy : SDerivable Th Γ (.app "inst-lvls" [tPs, tZs, tConsTy, tConsTy0]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [tPs, tZs, tSortSU, tSort1, tNil, .lam (consBody tListU), .lam (consBody tList0)])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req i_sort) (prems_cons (.all [] fun k _ => .req (i_cons2 k)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

end Levels


/-! #### Positive control: a string literal

`"a" ≡ String.ofList [Char.ofNat 97] : String`, by `cv/strlit`. The expansion is formed by
`cv/app` over the constants; `List.nil.{0}` and `List.cons.{0}` by `cv/const` at the instance `0`
(`inst-lvls`), and the numeral `97` through its constructor form. -/

/-- The list `[Char.ofNat c]`, as the kernel expands it. -/
def listE (c : Nat) : TTerm :=
  .app "App" [.app "App" [.app "App" [tCons0, tCharC],
    .app "App" [tOfNatC, .app "NatLit" [.code (c : Int)]]], .app "App" [tNil0, tCharC]]

theorem goodVal_charOf (b : Nat) (n : Int) :
    goodVal b (.app "App" [tOfNatC, .app "NatLit" [.code n]]) = true := by
  simp [goodVal, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
    hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, tOfNatC, nOfNat, nmT2, nmT, tNil]

theorem litsOk_charOf (n : Nat) :
    litsOk (.app "App" [tOfNatC, .app "NatLit" [.code (n : Int)]]) = true := by
  simp [litsOk, litsOkList, litPayloadOk, toNat?, tOfNatC, nOfNat, nmT2, nmT, tNil]

theorem goodVal_cons2 (b : Nat) (n : Int) :
    goodVal b (.app "App" [.app "App" [tCons0, tCharC],
      .app "App" [tOfNatC, .app "NatLit" [.code n]]]) = true := by
  simp [goodVal, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
    hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, tOfNatC, nOfNat, nmT2, nmT, tNil, tCons0,
    nCons, tZs, tZero, tCharC, nChar]

theorem litsOk_cons2 (n : Nat) :
    litsOk (.app "App" [.app "App" [tCons0, tCharC],
      .app "App" [tOfNatC, .app "NatLit" [.code (n : Int)]]]) = true := by
  simp [litsOk, litsOkList, litPayloadOk, toNat?, tOfNatC, nOfNat, nmT2, nmT, tNil, tCons0, nCons,
    tZs, tZero, tCharC, nChar]

theorem goodVal_listE (b : Nat) (c : Nat) : goodVal b (listE c) = true := by
  simp [listE, goodVal, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf,
    namesOfList, hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, tOfNatC, nOfNat, nmT2, nmT,
    tNil, tCons0, nCons, tZs, tZero, tCharC, nChar, tNil0, nNil]

theorem litsOk_listE (c : Nat) : litsOk (listE c) = true := by
  simp [listE, litsOk, litsOkList, litPayloadOk, toNat?, tOfNatC, nOfNat, nmT2, nmT, tNil, tCons0,
    nCons, tZs, tZero, tCharC, nChar, tNil0, nNil]

theorem litsOk_strE (c : Nat) : litsOk (.app "App" [tOfListC, listE c]) = true := by
  simp [listE, litsOk, litsOkList, litPayloadOk, toNat?, tOfNatC, nOfNat, nmT2, nmT, tNil, tCons0,
    nCons, tZs, tZero, tCharC, nChar, tNil0, nNil, tOfListC, nOfList]

section Expansion

variable {Γ : TCtx} (hcur : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
include hcur

/-- `(conv (Const c [0]) (Const c [0]) T')` for `List.nil` or `List.cons`, whose signature has the
universe parameter `u`, with `inst-lvls` instantiating its type at `0`. -/
theorem d_poly0 {c T T' : TTerm} (hsig : store (.app "env-sig" [c, .app "sig" [tPs, T, tSafe]]))
    (hg : [c, tPs, T, tSafe, tSafe, tZs, tZs, T'].all (goodVal 0) = true)
    (hi : SDerivable Th Γ (.app "inst-lvls" [tPs, tZs, T, T']))
    (hok : LitsOkConv (.app "conv" [.app "Const" [c, tZs], .app "Const" [c, tZs], T'])) :
    SDerivable Th Γ (.app "conv" [.app "Const" [c, tZs], .app "Const" [c, tZs], T']) := by
  have hg1 : [c, .app "sig" [tPs, T, tSafe]].all (goodVal 0) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg ⊢
    refine ⟨hg.1, ?_⟩
    simp only [goodVal, Bool.and_eq_true] at hg ⊢
    simp_all [locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
      hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, tPs, nu, nmT, tNil]
  exact cx_step (mem_cx_conv (by simp [convRules])) (r := cvConst)
    (vs := [c, tPs, T, tSafe, tSafe, tZs, tZs, T']) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) hg)
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))
    (prems_cons (.req (kit_to_ext store_heads (d_constSig (b := 0) hsig hg1) (by decide)
      (by decide)))
      (prems_cons (.req (.assumption hcur))
      (prems_cons (.req (kit_to_ext store_heads (d_safetyOk (saf := tSafe) (b := 0) (by decide))
        (by decide) (by decide)))
      (prems_cons (.req h_sameZs) (prems_cons (.req h_lvlsOkZs) (prems_cons (.req h_lvlsOkZs)
      (prems_cons (.req h_lvlsEqZs) (prems_cons (.req hi) prems_nil)))))))) rfl hok

theorem d_char : SDerivable Th Γ (.app "conv" [tCharC, tCharC, tSort1]) :=
  cx_convConst store_heads (b := 0) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hcur
    (by decide) (by decide) (litsOkConv_of rfl rfl rfl)

theorem d_ofNat : SDerivable Th Γ (.app "conv" [tOfNatC, tOfNatC, tOfNatTy]) :=
  cx_convConst store_heads (b := 0) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hcur
    (by decide) (by decide) (litsOkConv_of rfl rfl rfl)

theorem d_ofList : SDerivable Th Γ (.app "conv" [tOfListC, tOfListC, tOfListTy]) :=
  cx_convConst store_heads (b := 0)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) hcur
    (by decide) (by decide) (litsOkConv_of rfl rfl rfl)

/-- `List.nil.{0} Char : List.{0} Char`. -/
theorem d_nilChar : SDerivable Th Γ (.app "conv" [.app "App" [tNil0, tCharC],
    .app "App" [tNil0, tCharC], tListChar]) :=
  cx_app (Bb := .app "App" [tList0, .bvar 0]) (b := 0) (by decide)
    (d_poly0 hcur (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (by decide)
      i_nilTy (litsOkConv_of rfl rfl rfl))
    (d_char hcur) rfl (litsOkConv_of rfl rfl rfl)

/-- `Char.ofNat c : Char`. -/
theorem d_charOf {c : Nat} (hc : c < 2 ^ 64) : SDerivable Th Γ (.app "conv"
    [.app "App" [tOfNatC, .app "NatLit" [.code (c : Int)]],
     .app "App" [tOfNatC, .app "NatLit" [.code (c : Int)]], tCharC]) := by
  have gl := goodVal_natLit 0 (c : Int)
  exact cx_app (Bb := tCharC) (b := 0)
    (by simp only [List.all_cons, List.all_nil, gl, Bool.and_true]; decide) (d_ofNat hcur)
    (d_litRefl hcur c hc) rfl (litsOkConv_of (litsOk_charOf c) (litsOk_charOf c) rfl)

/-- `[Char.ofNat c] : List.{0} Char`. -/
theorem d_listE {c : Nat} (hc : c < 2 ^ 64) :
    SDerivable Th Γ (.app "conv" [listE c, listE c, tListChar]) := by
  have hcons1 : SDerivable Th Γ (.app "conv" [.app "App" [tCons0, tCharC],
      .app "App" [tCons0, tCharC],
      .app "Pi" [tCharC, .lam (.app "Pi" [tListChar, .lam tListChar])]]) :=
    cx_app (Bb := consBody tList0) (b := 0) (by decide)
      (d_poly0 hcur (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        (by decide) i_consTy (litsOkConv_of rfl rfl rfl))
      (d_char hcur) rfl (litsOkConv_of rfl rfl rfl)
  have gc := goodVal_charOf 0 (c : Int)
  have hcons2 : SDerivable Th Γ (.app "conv"
      [.app "App" [.app "App" [tCons0, tCharC], .app "App" [tOfNatC, .app "NatLit" [.code (c : Int)]]],
       .app "App" [.app "App" [tCons0, tCharC], .app "App" [tOfNatC, .app "NatLit" [.code (c : Int)]]],
       .app "Pi" [tListChar, .lam tListChar]]) :=
    cx_app (Bb := .app "Pi" [tListChar, .lam tListChar]) (b := 0)
      (by simp only [List.all_cons, List.all_nil, gc, Bool.and_true]; decide) hcons1
      (d_charOf hcur hc) rfl (litsOkConv_of (litsOk_cons2 c) (litsOk_cons2 c) rfl)
  have g2 := goodVal_cons2 0 (c : Int)
  exact cx_app (Bb := tListChar) (b := 0)
    (by simp only [List.all_cons, List.all_nil, g2, Bool.and_true]; decide)
    hcons2 (d_nilChar hcur) rfl (litsOkConv_of (litsOk_listE c) (litsOk_listE c) rfl)

/-- The expansion `String.ofList [Char.ofNat c] : String`. -/
theorem d_strE {c : Nat} (hc : c < 2 ^ 64) :
    SDerivable Th Γ (.app "conv" [strToExpr [.code (c : Int)], strToExpr [.code (c : Int)],
      tStringC]) := by
  have gl := goodVal_listE 0 c
  have h : SDerivable Th Γ (.app "conv" [.app "App" [tOfListC, listE c],
      .app "App" [tOfListC, listE c], tStringC]) :=
    cx_app (Bb := tStringC) (b := 0)
      (by simp only [List.all_cons, List.all_nil, gl, Bool.and_true]; decide) (d_ofList hcur)
      (d_listE hcur hc) rfl (litsOkConv_of (litsOk_strE c) (litsOk_strE c) rfl)
  exact h

omit hcur in
/-- `(str-to-expr [c] e)`: the kernel's expansion of the literal. -/
theorem h_strExp (c : Nat) :
    SDerivable Th Γ (.app "str-to-expr" [.app "cons" [.code (c : Int), tNil],
      strToExpr [.code (c : Int)]]) := by
  have hnil : SDerivable Th Γ (.app "str-chars-to-list" [tNil, .app "App" [tNil0, tCharC]]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part2 (i := 16) rfl)) (vs := []) (bound := 0) rfl rfl
      (solWf_tauOf (Nat.le_refl _) rfl) .nil prems_nil rfl (litsOkConv_ne (by decide))
  have gc := goodVal_code 0 (c : Int)
  have hcons : SDerivable Th Γ (.app "str-chars-to-list" [.app "cons" [.code (c : Int), tNil],
      listE c]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part2 (i := 17) rfl))
      (vs := [tNil, .app "App" [tNil0, tCharC], .code (c : Int)]) (bound := 0) rfl rfl
      (solWf_tauOf (Nat.le_refl _) (by
        simp only [List.all_cons, List.all_nil, gc, Bool.and_true]; decide))
      (.cons .atom .nil) (prems_cons (.req hnil) prems_nil) rfl (litsOkConv_ne (by decide))
  have gl := goodVal_listE 0 c
  have gcl : goodVal 0 (.app "cons" [.code (c : Int), tNil]) = true := by
    simp [goodVal, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
      hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, tNil]
  exact cx_step (mem_cx_lp (mem_lpRules_of_part2 (i := 18) rfl))
    (vs := [.app "cons" [.code (c : Int), tNil], listE c]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by simp only [List.all_cons, List.all_nil, gl, gcl,
      Bool.and_true]))
    (.cons .atom .nil) (prems_cons (.req hcons) prems_nil) rfl (litsOkConv_ne (by decide))

/-- The premises of `cv/strlit` for the one-character literal `[c]`. -/
theorem strlit_prems {c : Nat} (hc : c < 2 ^ 64) {R : ScopedInst String TTerm → Prop}
    (hR : ∀ {j}, SDerivable Th Γ j → SDerivable R Γ j) :
    ∀ p ∈ [ScopedPrem.req (.app "const-sig" [nString, .app "sig" [tNil, tSort1, tSafe]]),
      .req (.app "cur-safety" [.app "unit" [], tSafe]), .req (.app "safety-ok" [tSafe, tSafe]),
      .req (.app "str-to-expr" [.app "cons" [.code (c : Int), tNil], strToExpr [.code (c : Int)]]),
      .req (.app "conv" [strToExpr [.code (c : Int)], strToExpr [.code (c : Int)], tStringC])],
      SPremDerivable R Γ p :=
  prems_cons (.req (hR (kit_to_ext store_heads (d_constSig (b := 0)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      (by decide)) (by decide) (by decide))))
    (prems_cons (.req (.assumption hcur))
    (prems_cons (.req (hR (kit_to_ext store_heads (d_safetyOk (saf := tSafe) (b := 0) (by decide))
      (by decide) (by decide))))
    (prems_cons (.req (hR (h_strExp c))) (prems_cons (.req (hR (d_strE hcur hc))) prems_nil))))

end Expansion

/-- The kernel literal with the one character code `c`. -/
def tStrLit (c : Nat) : TTerm := .app "StrLit" [.app "cons" [.code (c : Int), tNil]]

theorem goodVal_strVals (c : Nat) :
    [tNil, tSort1, tSafe, tSafe, .app "cons" [.code (c : Int), tNil], strToExpr [.code (c : Int)]].all
      (goodVal 0) = true := by
  have gl := goodVal_listE 0 c
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp [goodVal, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
      hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, tNil]
  · simp only [goodVal, Bool.and_eq_true] at gl ⊢
    simp_all [strToExpr, strCharsToListExpr, listE, locallyClosed, locallyClosedList, noMeta,
      noMetaList, namesOf, namesOfList, hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList,
      tOfNatC, nOfNat, nmT2, nmT, tNil, tCons0, nCons, tZs, tZero, tCharC, nChar, tNil0, nNil,
      tNmStringOfList, tNmListNil, tNmListCons, tNmChar, tNmCharOfNat, tNm1, tNm2, tNmStr, tNmAnon]

/-- **Positive control, a literal:** `"a" ≡ String.ofList [Char.ofNat 97] : String`
(`cv/strlit`). -/
theorem derive_strA : SDerivable Th ctx (.app "conv" [tStrLit 97, strToExpr [.code 97], tStringC]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvStrLit)
    (vs := [tNil, tSort1, tSafe, tSafe, .app "cons" [.code (97 : Nat), tNil], strToExpr [.code (97 : Nat)]])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (goodVal_strVals 97))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))))
    (strlit_prems mem_safety (c := 97) (by decide) id) rfl
    (litsOkConv_of (by decide) (by decide) rfl)

theorem strA_typed :
    TypedDefEq true .semEqZero env (fun _ => False) [] .safe [] (.strLit (String.ofList ['a']))
      (strLitToRaw (String.ofList ['a'])) (.const KName.stringName []) := by
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hd⟩ := convExt_sound (eqs := fun _ => False)
    store_heads storeSim storeIndSim storeQuotSim (polyInstConv _) (polyInstTele _) convCtx
    derive_strA [] [] .nil
  have hcl : toCharList? (mkTList [.code 97]) = some ['a'] := by decide
  have e1 : trTm [] 0 (tStrLit 97) = some (.strLit (String.ofList ['a'])) := by
    simp only [tStrLit, trTm]
    rw [show (Term.app "cons" [.code ((97 : Nat) : Int), tNil] : TTerm) = mkTList [.code 97] from rfl,
      hcl]
    rfl
  have e2 := trTm_strToExpr (ns := []) (d := 0) hcl
  have e3 : trTm [] 0 tStringC = some (.const KName.stringName []) := by
    simp [trTm, tStringC, nString, nmT, toKName?, toKLevelList?, KName.stringName, KName.mkSimple,
      tNil]
  rw [e1] at ht; rw [e2] at hs; rw [e3] at hA
  cases ht; cases hs; cases hA
  exact hd


/-! #### Negative control: a kernel literal that is no Lean string

The kernel's string literal carries a list of numerals; the one whose payload is the surrogate
code `0xD800` is no Lean string, though its expansion `String.ofList [Char.ofNat 55296]` is a Lean
term. -/

/-- **Negative control, strings: the restriction to Lean terms is necessary.** Without it,
`cv/strlit` derives the conversion of the surrogate literal with its expansion, and that conversion
has no meaning: the literal has no translation. Over Lean terms (`ConvExtTheory`) it is not
derivable. -/
theorem strSurrogate :
    SDerivable (ConvTheory 8 store convExtAll) ctx
        (.app "conv" [tStrLit 55296, strToExpr [.code 55296], tStringC]) ∧
    ¬ ConvMeaning true [] (TypedDefEq true .semEqZero env (fun _ => False) [] .safe) ctx
        (tStrLit 55296) (strToExpr [.code 55296]) tStringC ∧
    ¬ SDerivable Th ctx (.app "conv" [tStrLit 55296, strToExpr [.code 55296], tStringC]) := by
  have hbad : litsOk (tStrLit 55296) = false := by decide
  refine ⟨?_, ?_, ?_⟩
  · exact cu_step (mem_cx_ext (by simp [convExtRules])) (r := cvStrLit)
      (vs := [tNil, tSort1, tSafe, tSafe, .app "cons" [.code ((55296 : Nat) : Int), tNil],
        strToExpr [.code ((55296 : Nat) : Int)]]) (bound := 0) rfl rfl
      (solWf_tauOf (Nat.le_refl _) (goodVal_strVals 55296))
      (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))))
      (strlit_prems mem_safety (c := 55296) (by decide) (fun h => h.mono fun _ hr => hr.1)) rfl
  · intro h
    obtain ⟨t', _, _, ht, _⟩ := h [] [] .nil
    have : trTm [] 0 (tStrLit 55296) = none := by decide
    rw [this] at ht
    cases ht
  · intro hd
    generalize hj : Term.app "conv" [tStrLit 55296, strToExpr [.code 55296], tStringC] = j at hd
    cases hd with
    | assumption hm =>
        subst hj
        exact not_mem_ctx_of_head convCtx.fam (by decide) hm
    | rule hr _ =>
        obtain ⟨_, hok⟩ := hr
        have := (hok _ _ _ hj.symm).1
        rw [hbad] at this
        exact absurd this (by decide)

end StrCtl



/-! ### The quotient control environment

`Eq` and `Eq.refl` with their canonical schemas and the four quotient constants, initialized
(`quotInit`), with binders anonymous and of default information, as the kernel's terms read them.
It reads an `Ordered` lean4lean environment (`venv_ordered`), so its universe-polymorphic constants
convert at level-equivalent instantiations (`polyInstConv_of_wellFormed`). -/

namespace QuotCtl

open Lean4Lean (VEnv VConstant)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPolyInst

def vL : KName := kN "v"

/-- A term with its binder names anonymous and its binder information default. -/
def eraseBI : RawExpr → RawExpr
  | .lam _ t b _ => .lam an (eraseBI t) (eraseBI b) biD
  | .forallE _ t b _ => .forallE an (eraseBI t) (eraseBI b) biD
  | .letE _ t v b nd => .letE an (eraseBI t) (eraseBI v) (eraseBI b) nd
  | .app f a => .app (eraseBI f) (eraseBI a)
  | .proj tn i s => .proj tn i (eraseBI s)
  | e => e

theorem eraseBI_alpha : ∀ e : RawExpr, RawAlphaEq (eraseBI e) e
  | .lam _ t b _ => .lam _ _ _ _ (eraseBI_alpha t) (eraseBI_alpha b)
  | .forallE _ t b _ => .forallE _ _ _ _ (eraseBI_alpha t) (eraseBI_alpha b)
  | .letE _ t v b _ => .letE _ _ _ _ (eraseBI_alpha t) (eraseBI_alpha v) (eraseBI_alpha b)
  | .app f a => .app (eraseBI_alpha f) (eraseBI_alpha a)
  | .proj _ _ s => .proj _ _ (eraseBI_alpha s)
  | .bvar i => .bvar i
  | .fvar i => .fvar i
  | .sort u => RawAlphaEq.refl (.sort u)
  | .const c us => RawAlphaEq.refl (.const c us)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

def eqTyR : RawExpr := eraseBI (canonicalEqType uL)
def eqReflTyR : RawExpr := eraseBI (canonicalEqReflType uL)
def quotTyR : RawExpr := eraseBI (canonicalQuotType uL)
def quotMkTyR : RawExpr := eraseBI (canonicalQuotMkType uL)
def quotLiftTyR : RawExpr := eraseBI (canonicalQuotLiftType uL vL)
def quotIndTyR : RawExpr := eraseBI (canonicalQuotIndType uL)

def eqInfo : RawConstInfo :=
  .inductInfo KName.eqName [uL] eqTyR 2 1 0 [KName.eqName] [eqReflName] false false false
def eqReflInfo : RawConstInfo := .ctorInfo eqReflName [uL] eqReflTyR KName.eqName 0 2 0 false
def quotTInfo : RawConstInfo := .quotInfo KName.quotName [uL] quotTyR .type
def quotMkInfo : RawConstInfo := .quotInfo KName.quotMkName [uL] quotMkTyR .ctor
def quotLiftInfo : RawConstInfo := .quotInfo KName.quotLiftName [uL, vL] quotLiftTyR .lift
def quotIndInfo : RawConstInfo := .quotInfo KName.quotIndName [uL] quotIndTyR .ind

def env : RawEnv where
  lookup n :=
    if n = KName.eqName then some eqInfo
    else if n = eqReflName then some eqReflInfo
    else if n = KName.quotName then some quotTInfo
    else if n = KName.quotMkName then some quotMkInfo
    else if n = KName.quotLiftName then some quotLiftInfo
    else if n = KName.quotIndName then some quotIndInfo
    else none
  quotInit := true

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    (c = KName.eqName ∧ ci = eqInfo) ∨ (c = eqReflName ∧ ci = eqReflInfo) ∨
      (c = KName.quotName ∧ ci = quotTInfo) ∨ (c = KName.quotMkName ∧ ci = quotMkInfo) ∨
      (c = KName.quotLiftName ∧ ci = quotLiftInfo) ∨ (c = KName.quotIndName ∧ ci = quotIndInfo) := by
  simp only [env] at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  split at h
  · cases h; exact .inr (.inl ⟨by assumption, rfl⟩)
  split at h
  · cases h; exact .inr (.inr (.inl ⟨by assumption, rfl⟩))
  split at h
  · cases h; exact .inr (.inr (.inr (.inl ⟨by assumption, rfl⟩)))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr (.inl ⟨by assumption, rfl⟩))))
  split at h
  · cases h; exact .inr (.inr (.inr (.inr (.inr ⟨by assumption, rfl⟩))))
  cases h

theorem env_eq : env.lookup KName.eqName = some eqInfo := rfl
theorem env_refl : env.lookup eqReflName = some eqReflInfo := rfl
theorem env_quot : env.lookup KName.quotName = some quotTInfo := rfl
theorem env_mk : env.lookup KName.quotMkName = some quotMkInfo := rfl
theorem env_lift : env.lookup KName.quotLiftName = some quotLiftInfo := rfl
theorem env_ind : env.lookup KName.quotIndName = some quotIndInfo := rfl

theorem quotInstalled : QuotInstalled env :=
  ⟨rfl, ⟨⟨uL, eqTyR, env_eq, eraseBI_alpha _⟩, ⟨uL, eqReflTyR, env_refl, eraseBI_alpha _⟩⟩,
    ⟨uL, _, env_quot, eraseBI_alpha _⟩, ⟨uL, _, env_mk, eraseBI_alpha _⟩,
    ⟨uL, vL, _, by decide, env_lift, eraseBI_alpha _⟩, ⟨uL, _, env_ind, eraseBI_alpha _⟩⟩

/-- `Eq.refl` in lean4lean. -/
def eqReflConst : VConstant :=
  ⟨1, .forallE (.sort (.param 0)) (.forallE (.bvar 0)
    (.app (.app (.app (.const ``Eq [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))⟩

/-- lean4lean's environment built by adding the six constants. -/
def venv? : Option VEnv :=
  VEnv.empty.addConst ``Eq Lean4Lean.eqConst >>= fun e =>
  e.addConst ``Eq.refl eqReflConst >>= fun e =>
  e.addConst ``Quot Lean4Lean.quotConst >>= fun e =>
  e.addConst ``Quot.mk Lean4Lean.quotMkConst >>= fun e =>
  e.addConst ``Quot.lift Lean4Lean.quotLiftConst >>= fun e =>
  e.addConst ``Quot.ind Lean4Lean.quotIndConst >>= fun e => some e

def venv : VEnv where
  constants n :=
    if ``Quot.ind = n then some Lean4Lean.quotIndConst
    else if ``Quot.lift = n then some Lean4Lean.quotLiftConst
    else if ``Quot.mk = n then some Lean4Lean.quotMkConst
    else if ``Quot = n then some Lean4Lean.quotConst
    else if ``Eq.refl = n then some eqReflConst
    else if ``Eq = n then some Lean4Lean.eqConst
    else none
  defeqs _ := False

theorem venv?_eq : venv? = some venv := by
  simp [venv?, VEnv.addConst, VEnv.empty, venv]

theorem venv_eq : venv.constants (kNameToName KName.eqName) = some Lean4Lean.eqConst := by
  rw [show kNameToName KName.eqName = ``Eq from rfl]; simp [venv]
theorem venv_refl : venv.constants (kNameToName eqReflName) = some eqReflConst := by
  rw [show kNameToName eqReflName = ``Eq.refl from rfl]; simp [venv]
theorem venv_quot : venv.constants (kNameToName KName.quotName) = some Lean4Lean.quotConst := by
  rw [show kNameToName KName.quotName = ``Quot from rfl]; simp [venv]
theorem venv_mk : venv.constants (kNameToName KName.quotMkName) = some Lean4Lean.quotMkConst := by
  rw [show kNameToName KName.quotMkName = ``Quot.mk from rfl]; simp [venv]
theorem venv_lift :
    venv.constants (kNameToName KName.quotLiftName) = some Lean4Lean.quotLiftConst := by
  rw [show kNameToName KName.quotLiftName = ``Quot.lift from rfl]; simp [venv]
theorem venv_ind : venv.constants (kNameToName KName.quotIndName) = some Lean4Lean.quotIndConst := by
  rw [show kNameToName KName.quotIndName = ``Quot.ind from rfl]; simp [venv]

theorem venv_ordered : venv.Ordered := by
  suffices h : ∀ {e' : VEnv}, venv? = some e' → e'.Ordered from h venv?_eq
  intro e'
  refine VEnv.with_addConst (cis := []) (hcis := ⟨⟩) .empty (fun _ => ⟨_, by type_tac⟩)
    fun henv => ?_
  refine VEnv.with_addConst henv (fun ⟨heq, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine VEnv.with_addConst henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine VEnv.with_addConst henv (fun ⟨hquot, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine VEnv.with_addConst henv (fun ⟨_, hquot, _, heq, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine VEnv.with_addConst henv (fun ⟨_, hmk, hquot, _, _, _⟩ => ⟨_, by type_tac⟩)
    fun henv => ?_
  rintro _ ⟨⟩
  exact henv

theorem allowed_of_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    constAllowed .safe ci := by
  rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem envSim : EnvSim env (fun _ => False) .safe venv where
  const_sim h _ := by
    rcases env_lookup h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact ⟨_, rfl, venv_eq.trans rfl⟩
    · exact ⟨_, rfl, venv_refl.trans rfl⟩
    · exact ⟨_, rfl, venv_quot.trans rfl⟩
    · exact ⟨_, rfl, venv_mk.trans rfl⟩
    · exact ⟨_, rfl, venv_lift.trans rfl⟩
    · exact ⟨_, rfl, venv_ind.trans rfl⟩
  delta_sim h _ hdv := by
    rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      cases hdv
  extra_sim h := h.elim

theorem envReadBack : EnvReadBack env (fun _ => False) .safe venv where
  const_back h := by
    simp only [venv] at h
    split at h
    · rename_i hn; subst hn; cases h
      exact ⟨KName.quotIndName, _, rfl, env_ind, allowed_of_lookup env_ind, rfl, rfl⟩
    split at h
    · rename_i hn; subst hn; cases h
      exact ⟨KName.quotLiftName, _, rfl, env_lift, allowed_of_lookup env_lift, rfl, rfl⟩
    split at h
    · rename_i hn; subst hn; cases h
      exact ⟨KName.quotMkName, _, rfl, env_mk, allowed_of_lookup env_mk, rfl, rfl⟩
    split at h
    · rename_i hn; subst hn; cases h
      exact ⟨KName.quotName, _, rfl, env_quot, allowed_of_lookup env_quot, rfl, rfl⟩
    split at h
    · rename_i hn; subst hn; cases h
      exact ⟨eqReflName, _, rfl, env_refl, allowed_of_lookup env_refl, rfl, rfl⟩
    split at h
    · rename_i hn; subst hn; cases h
      exact ⟨KName.eqName, _, rfl, env_eq, allowed_of_lookup env_eq, rfl, rfl⟩
    cases h
  defeq_back h := h.elim

theorem polyInstConv (pg : ProjGuardPolicy) (kps : List KName) :
    PolyInstConv true pg env (fun _ => False) kps .safe :=
  polyInstConv_of_wellFormed venv_ordered envSim envReadBack

/-- The only constructor, `Eq.refl`, has no fields. -/
theorem polyInstTele (pg : ProjGuardPolicy) (kps : List KName) :
    PolyInstTele pg env (fun _ => False) kps .safe :=
  .of_ctorsMonomorphic fun hc hnf => by
    rcases env_lookup hc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    exact absurd hnf (by decide)


/-! #### The quotient control: the store, the context and the derivation

The context is a declaration with universe parameters `u` and `v` and the locals
`α : Sort u`, `r : α → α → Prop`, `β : Sort v`, `f : α → β`,
`h : ∀ a b, r a b → f a = f b` and `a : α`. The store registers the quotient and records the
signatures of `Quot.mk` and `Quot.lift`. -/

def nu : TTerm := nmT "u"
def nv : TTerm := nmT "v"
def tLu : TTerm := .app "l-param" [nu]
def tLv : TTerm := .app "l-param" [nv]
def psL : TTerm := .app "cons" [nu, .app "cons" [nv, tNil]]
def usL : TTerm := .app "cons" [tLu, .app "cons" [tLv, tNil]]
def psM : TTerm := .app "cons" [nu, tNil]
def usM : TTerm := .app "cons" [tLu, tNil]
def tUs1 : TTerm := .app "cons" [tLu, tNil]
def tVs : TTerm := .app "cons" [tLv, tNil]
def nQuotT : TTerm := tNm1 "Quot"
def nEqT : TTerm := tNm1 "Eq"
def nMkT : TTerm := tNm2 "Quot" "mk"
def nLiftT : TTerm := tNm2 "Quot" "lift"
def nIndT : TTerm := tNm2 "Quot" "ind"

/-- `Quot.lift.{u,v}`'s type, as the kernel reads it. -/
def tTL : TTerm := .app "Pi" [.app "Sort" [tLu], .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [.bvar 2, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [.bvar 3, .lam (.app "Pi" [.bvar 4, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 4], .bvar 3], .lam (.bvar 3)])])])])])]
/-- `Quot.mk.{u}`'s type, as the kernel reads it. -/
def tTM : TTerm := .app "Pi" [.app "Sort" [tLu], .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.bvar 1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 2], .bvar 1])])])]
def tB0 : TTerm := .app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [.bvar 2, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [.bvar 3, .lam (.app "Pi" [.bvar 4, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 4], .bvar 3], .lam (.bvar 3)])])])])]
def tB1 : TTerm := .app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom 0, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], .bvar 3], .lam (.bvar 3)])])])]
def tB2 : TTerm := .app "Pi" [.app "Pi" [freshAtom 0, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom 1, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1], .lam (.bvar 3)])])]
def tB3 : TTerm := .app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom 1, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom 2], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1], .lam (freshAtom 2)])]
def tB4 : TTerm := .app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1], .lam (freshAtom 2)]
def tB5 : TTerm := freshAtom 2
def tT1 : TTerm := .app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom 0, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], .bvar 3], .lam (.bvar 3)])])])])]
def tT2 : TTerm := .app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom 0, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom 1, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1], .lam (.bvar 3)])])])]
def tT3 : TTerm := .app "Pi" [.app "Pi" [freshAtom 0, .lam (freshAtom 2)], .lam (.app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom 1, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom 2], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1], .lam (freshAtom 2)])])]
def tT4 : TTerm := .app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom 1, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom 2], .app "App" [freshAtom 3, .bvar 2]], .app "App" [freshAtom 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1], .lam (freshAtom 2)])]
def tT5 : TTerm := .app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1], .lam (freshAtom 2)]
def tMB0 : TTerm := .app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.bvar 1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 2], .bvar 1])])]
def tMB1 : TTerm := .app "Pi" [freshAtom 0, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], .bvar 1])]
def tMB2 : TTerm := .app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1]
def tM1 : TTerm := .app "Pi" [.app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [freshAtom 0, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], .bvar 1])])]
def tM2 : TTerm := .app "Pi" [freshAtom 0, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1])]
def tM3 : TTerm := .app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom 0], freshAtom 1]

def sigLift : TTerm := .app "env-sig" [nLiftT, .app "sig" [psL, tTL, tSafe]]
def sigMk : TTerm := .app "env-sig" [nMkT, .app "sig" [psM, tTM, tSafe]]
def qType : TTerm := .app "env-quot" [nQuotT, .app "qk-type" []]
def qCtor : TTerm := .app "env-quot" [nMkT, .app "qk-ctor" []]
def qLift : TTerm := .app "env-quot" [nLiftT, .app "qk-lift" []]
def qInd : TTerm := .app "env-quot" [nIndT, .app "qk-ind" []]

def store (a : TTerm) : Prop :=
  a = qType ∨ a = qCtor ∨ a = qLift ∨ a = qInd ∨ a = sigLift ∨ a = sigMk

theorem store_heads : StoreHeadsOnly store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem storeSim : StoreSim store env where
  sig := by
    intro c sg h
    simp only [store, qType, qCtor, qLift, qInd, sigLift, sigMk, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨_, _, psL, tTL, tSafe, rfl, env_lift, rfl, rfl, rfl, rfl,
        by simp [quotLiftInfo, RawConstInfo.isUnsafe], by simp [quotLiftInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, psM, tTM, tSafe, rfl, env_mk, rfl, rfl, rfl, rfl,
        by simp [quotMkInfo, RawConstInfo.isUnsafe], by simp [quotMkInfo, RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [store, qType, qCtor, qLift, qInd, sigLift, sigMk, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

theorem storeIndSim : StoreIndSim store env where
  ind := by
    intro I e h
    simp only [store, qType, qCtor, qLift, qInd, sigLift, sigMk, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  ctor := by
    intro c e h
    simp only [store, qType, qCtor, qLift, qInd, sigLift, sigMk, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

theorem storeQuotSim : StoreQuotSim store env := fun _ _ _ _ => quotInstalled

abbrev Th := ConvExtTheory 8 store

/-- The side conditions of rule values with fresh names below the bound. -/
local macro "gv_tac" : tactic =>
  `(tactic| (simp [goodVal, freshAtom, locallyClosed, locallyClosedList, noMeta, noMetaList,
    namesOf, namesOfList, hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, psL, usL, psM,
    usM, tLu, tLv, nu, nv, nmT, tVs, tUs1, nQuotT, nEqT, tNm1, tNm2, tNmStr, tNmAnon, tNil,
    tZero] <;> omega))

section Inst

variable {Γ : TCtx}

theorem L_lkpU : SDerivable Th Γ (.app "lvl-lkp" [nu, psL, usL, tLu]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 34) rfl))
    (vs := [nu, .app "cons" [nv, tNil], tLu, .app "cons" [tLv, tNil]]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem L_lkpV : SDerivable Th Γ (.app "lvl-lkp" [nv, psL, usL, tLv]) := by
  have hit : SDerivable Th Γ
      (.app "lvl-lkp" [nv, .app "cons" [nv, tNil], .app "cons" [tLv, tNil], tLv]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 34) rfl)) (vs := [nv, tNil, tLv, tNil])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
      (litsOkConv_ne (by decide))
  exact cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 35) rfl))
    (vs := [nv, nu, .app "cons" [nv, tNil], .app "cons" [tLv, tNil], tLv, tLu]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) (.cons .atom .nil))
    (prems_cons (.req hit) prems_nil) rfl (litsOkConv_ne (by decide))

theorem M_lkpU : SDerivable Th Γ (.app "lvl-lkp" [nu, psM, usM, tLu]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 34) rfl)) (vs := [nu, tNil, tLu, tNil])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
    (litsOkConv_ne (by decide))

theorem L_subU : SDerivable Th Γ (.app "lvl-subst" [psL, usL, tLu, tLu]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 37) rfl)) (vs := [nu, psL, usL, tLu]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil)
    (prems_cons (.req L_lkpU) prems_nil) rfl (litsOkConv_ne (by decide))

theorem L_subV : SDerivable Th Γ (.app "lvl-subst" [psL, usL, tLv, tLv]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 37) rfl)) (vs := [nv, psL, usL, tLv]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil)
    (prems_cons (.req L_lkpV) prems_nil) rfl (litsOkConv_ne (by decide))

theorem M_subU : SDerivable Th Γ (.app "lvl-subst" [psM, usM, tLu, tLu]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 37) rfl)) (vs := [nu, psM, usM, tLu]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil)
    (prems_cons (.req M_lkpU) prems_nil) rfl (litsOkConv_ne (by decide))

theorem L_subZ : SDerivable Th Γ (.app "lvl-subst" [psL, usL, tZero, tZero]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 36) rfl)) (vs := [psL, usL]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem M_subZ : SDerivable Th Γ (.app "lvl-subst" [psM, usM, tZero, tZero]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 36) rfl)) (vs := [psM, usM]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem L_subsNil : SDerivable Th Γ (.app "lvls-subst" [psL, usL, tNil, tNil]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 41) rfl)) (vs := [psL, usL]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem M_subsNil : SDerivable Th Γ (.app "lvls-subst" [psM, usM, tNil, tNil]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 41) rfl)) (vs := [psM, usM]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem L_subsU : SDerivable Th Γ (.app "lvls-subst" [psL, usL, tUs1, tUs1]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 42) rfl)) (vs := [psL, usL, tLu, tLu, tNil, tNil])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req L_subU) (prems_cons (.req L_subsNil) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem L_subsV : SDerivable Th Γ (.app "lvls-subst" [psL, usL, tVs, tVs]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 42) rfl)) (vs := [psL, usL, tLv, tLv, tNil, tNil])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req L_subV) (prems_cons (.req L_subsNil) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem M_subsU : SDerivable Th Γ (.app "lvls-subst" [psM, usM, tUs1, tUs1]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 42) rfl)) (vs := [psM, usM, tLu, tLu, tNil, tNil])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req M_subU) (prems_cons (.req M_subsNil) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem iL_sortU :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Sort" [tLu], .app "Sort" [tLu]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 1) rfl)) (vs := [psL, usL, tLu, tLu]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq rfl) (.cons .atom .nil))
    (prems_cons (.req L_subU) prems_nil) rfl (litsOkConv_ne (by decide))

theorem iL_sortV :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Sort" [tLv], .app "Sort" [tLv]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 1) rfl)) (vs := [psL, usL, tLv, tLv]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq rfl) (.cons .atom .nil))
    (prems_cons (.req L_subV) prems_nil) rfl (litsOkConv_ne (by decide))

theorem iL_sortZ :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Sort" [tZero], .app "Sort" [tZero]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 1) rfl)) (vs := [psL, usL, tZero, tZero])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq rfl) (.cons .atom .nil))
    (prems_cons (.req L_subZ) prems_nil) rfl (litsOkConv_ne (by decide))

theorem iM_sortU :
    SDerivable Th Γ (.app "inst-lvls" [psM, usM, .app "Sort" [tLu], .app "Sort" [tLu]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 1) rfl)) (vs := [psM, usM, tLu, tLu]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq rfl) (.cons .atom .nil))
    (prems_cons (.req M_subU) prems_nil) rfl (litsOkConv_ne (by decide))

theorem iM_sortZ :
    SDerivable Th Γ (.app "inst-lvls" [psM, usM, .app "Sort" [tZero], .app "Sort" [tZero]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 1) rfl)) (vs := [psM, usM, tZero, tZero])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq rfl) (.cons .atom .nil))
    (prems_cons (.req M_subZ) prems_nil) rfl (litsOkConv_ne (by decide))

theorem iL_cnstQuot : SDerivable Th Γ
    (.app "inst-lvls" [psL, usL, .app "Const" [nQuotT, tUs1], .app "Const" [nQuotT, tUs1]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 2) rfl)) (vs := [psL, usL, tUs1, tUs1, nQuotT])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq rfl) (.cons .atom .nil))
    (prems_cons (.req L_subsU) prems_nil) rfl (litsOkConv_ne (by decide))

theorem iL_cnstEq : SDerivable Th Γ
    (.app "inst-lvls" [psL, usL, .app "Const" [nEqT, tVs], .app "Const" [nEqT, tVs]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 2) rfl)) (vs := [psL, usL, tVs, tVs, nEqT])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq rfl) (.cons .atom .nil))
    (prems_cons (.req L_subsV) prems_nil) rfl (litsOkConv_ne (by decide))

theorem iM_cnstQuot : SDerivable Th Γ
    (.app "inst-lvls" [psM, usM, .app "Const" [nQuotT, tUs1], .app "Const" [nQuotT, tUs1]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 2) rfl)) (vs := [psM, usM, tUs1, tUs1, nQuotT])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq rfl) (.cons .atom .nil))
    (prems_cons (.req M_subsU) prems_nil) rfl (litsOkConv_ne (by decide))

theorem iL_var (k : Nat) : SDerivable Th Γ (.app "inst-lvls" [psL, usL, freshAtom k, freshAtom k]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 5) rfl)) (vs := [psL, freshAtom k, usL])
    (bound := k + 1) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom .nil)) (prems_cons (.req (cx_isVar k)) prems_nil) rfl
    (litsOkConv_ne (by decide))

theorem iM_var (k : Nat) : SDerivable Th Γ (.app "inst-lvls" [psM, usM, freshAtom k, freshAtom k]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 5) rfl)) (vs := [psM, freshAtom k, usM])
    (bound := k + 1) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom .nil)) (prems_cons (.req (cx_isVar k)) prems_nil) rfl
    (litsOkConv_ne (by decide))

theorem qL_6 (k1 k2 k3 k4 k5 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)], .app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, .app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], tNil, .lam (freshAtom k3), .lam (freshAtom k3)])
    (bound := (k1 + k2 + k3 + k4 + k5 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, .app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2, freshAtom k2])
      (bound := (k1 + k2 + k3 + k4 + k5 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, .app "Const" [nQuotT, tUs1], .app "Const" [nQuotT, tUs1], freshAtom k1, freshAtom k1])
      (bound := (k1 + k2 + k3 + k4 + k5 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req iL_cnstQuot)
        (prems_cons (.req (iL_var k1)) prems_nil)) rfl (litsOkConv_ne (by decide))))
        (prems_cons (.req (iL_var k2)) prems_nil)) rfl (litsOkConv_ne (by decide))))
      (prems_cons (.all [] fun k6 _ => .req (iL_var k3)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_9 (k1 k2 k3 k4 k5 k6 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [.app "App" [.app "App" [freshAtom k2, freshAtom k5], freshAtom k6], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, freshAtom k6]])], .app "Pi" [.app "App" [.app "App" [freshAtom k2, freshAtom k5], freshAtom k6], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, freshAtom k6]])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, .app "App" [.app "App" [freshAtom k2, freshAtom k5], freshAtom k6], .app "App" [.app "App" [freshAtom k2, freshAtom k5], freshAtom k6], tNil, .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, freshAtom k6]]), .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, freshAtom k6]])])
    (bound := (k1 + k2 + k3 + k4 + k5 + k6 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, .app "App" [freshAtom k2, freshAtom k5], .app "App" [freshAtom k2, freshAtom k5], freshAtom k6, freshAtom k6])
      (bound := (k1 + k2 + k3 + k4 + k5 + k6 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, freshAtom k2, freshAtom k2, freshAtom k5, freshAtom k5])
      (bound := (k1 + k2 + k3 + k4 + k5 + k6 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req (iL_var k2))
        (prems_cons (.req (iL_var k5)) prems_nil)) rfl (litsOkConv_ne (by decide))))
        (prems_cons (.req (iL_var k6)) prems_nil)) rfl (litsOkConv_ne (by decide))))
      (prems_cons (.all [] fun k7 _ => .req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, .app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, freshAtom k6], .app "App" [freshAtom k4, freshAtom k6]])
      (bound := (k1 + k2 + k3 + k4 + k5 + k6 + k7 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, .app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5], .app "App" [freshAtom k4, freshAtom k5]])
      (bound := (k1 + k2 + k3 + k4 + k5 + k6 + k7 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, .app "Const" [nEqT, tVs], .app "Const" [nEqT, tVs], freshAtom k3, freshAtom k3])
      (bound := (k1 + k2 + k3 + k4 + k5 + k6 + k7 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req iL_cnstEq)
        (prems_cons (.req (iL_var k3)) prems_nil)) rfl (litsOkConv_ne (by decide))))
        (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, freshAtom k4, freshAtom k4, freshAtom k5, freshAtom k5])
      (bound := (k1 + k2 + k3 + k4 + k5 + k6 + k7 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req (iL_var k4))
        (prems_cons (.req (iL_var k5)) prems_nil)) rfl (litsOkConv_ne (by decide)))) prems_nil)) rfl (litsOkConv_ne (by decide))))
        (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psL, usL, freshAtom k4, freshAtom k4, freshAtom k6, freshAtom k6])
      (bound := (k1 + k2 + k3 + k4 + k5 + k6 + k7 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req (iL_var k4))
        (prems_cons (.req (iL_var k6)) prems_nil)) rfl (litsOkConv_ne (by decide)))) prems_nil)) rfl (litsOkConv_ne (by decide)))) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_8 (k1 k2 k3 k4 k5 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, freshAtom k5], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, .bvar 1]])])], .app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, freshAtom k5], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, .bvar 1]])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, freshAtom k1, freshAtom k1, tNil, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, freshAtom k5], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, .bvar 1]])]), .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, freshAtom k5], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, freshAtom k5]], .app "App" [freshAtom k4, .bvar 1]])])])
    (bound := (k1 + k2 + k3 + k4 + k5 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (iL_var k1))
      (prems_cons (.all [] fun k6 _ => .req (qL_9 k1 k2 k3 k4 k5 k6)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_7 (k1 k2 k3 k4 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, .bvar 2]], .app "App" [freshAtom k4, .bvar 1]])])])], .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, .bvar 2]], .app "App" [freshAtom k4, .bvar 1]])])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, freshAtom k1, freshAtom k1, tNil, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, .bvar 2]], .app "App" [freshAtom k4, .bvar 1]])])]), .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, .bvar 2]], .app "App" [freshAtom k4, .bvar 1]])])])])
    (bound := (k1 + k2 + k3 + k4 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (iL_var k1))
      (prems_cons (.all [] fun k5 _ => .req (qL_8 k1 k2 k3 k4 k5)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_5 (k1 k2 k3 k4 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, .bvar 2]], .app "App" [freshAtom k4, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)])], .app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, .bvar 2]], .app "App" [freshAtom k4, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, .bvar 2]], .app "App" [freshAtom k4, .bvar 1]])])])], .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [freshAtom k4, .bvar 2]], .app "App" [freshAtom k4, .bvar 1]])])])], tNil, .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)]), .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)])])
    (bound := (k1 + k2 + k3 + k4 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (qL_7 k1 k2 k3 k4))
      (prems_cons (.all [] fun k5 _ => .req (qL_6 k1 k2 k3 k4 k5)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_10 (k1 k2 k3 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [freshAtom k1, .lam (freshAtom k3)], .app "Pi" [freshAtom k1, .lam (freshAtom k3)]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, freshAtom k1, freshAtom k1, tNil, .lam (freshAtom k3), .lam (freshAtom k3)])
    (bound := (k1 + k2 + k3 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (iL_var k1))
      (prems_cons (.all [] fun k4 _ => .req (iL_var k3)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_4 (k1 k2 k3 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [.app "Pi" [freshAtom k1, .lam (freshAtom k3)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)])])], .app "Pi" [.app "Pi" [freshAtom k1, .lam (freshAtom k3)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, .app "Pi" [freshAtom k1, .lam (freshAtom k3)], .app "Pi" [freshAtom k1, .lam (freshAtom k3)], tNil, .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)])]), .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom k3], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (freshAtom k3)])])])
    (bound := (k1 + k2 + k3 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (qL_10 k1 k2 k3))
      (prems_cons (.all [] fun k4 _ => .req (qL_5 k1 k2 k3 k4)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_3 (k1 k2 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (.bvar 3)])])])], .app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (.bvar 3)])])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, .app "Sort" [tLv], .app "Sort" [tLv], tNil, .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (.bvar 3)])])]), .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [freshAtom k2, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2], .lam (.bvar 3)])])])])
    (bound := (k1 + k2 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req iL_sortV)
      (prems_cons (.all [] fun k3 _ => .req (qL_4 k1 k2 k3)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_12 (k1 k2 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])], .app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, freshAtom k1, freshAtom k1, tNil, .lam (.app "Sort" [tZero]), .lam (.app "Sort" [tZero])])
    (bound := (k1 + k2 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (iL_var k1))
      (prems_cons (.all [] fun k3 _ => .req iL_sortZ) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_11 (k1 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, freshAtom k1, freshAtom k1, tNil, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])]), .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])])
    (bound := (k1 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (iL_var k1))
      (prems_cons (.all [] fun k2 _ => .req (qL_12 k1 k2)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_2 (k1 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .bvar 3], .lam (.bvar 3)])])])])], .app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .bvar 3], .lam (.bvar 3)])])])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], tNil, .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .bvar 3], .lam (.bvar 3)])])])]), .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .bvar 3], .lam (.bvar 3)])])])])])
    (bound := (k1 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (qL_11 k1))
      (prems_cons (.all [] fun k2 _ => .req (qL_3 k1 k2)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qL_1 :
    SDerivable Th Γ (.app "inst-lvls" [psL, usL, .app "Pi" [.app "Sort" [tLu], .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [.bvar 2, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [.bvar 3, .lam (.app "Pi" [.bvar 4, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 4], .bvar 3], .lam (.bvar 3)])])])])])], .app "Pi" [.app "Sort" [tLu], .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [.bvar 2, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [.bvar 3, .lam (.app "Pi" [.bvar 4, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 4], .bvar 3], .lam (.bvar 3)])])])])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psL, usL, .app "Sort" [tLu], .app "Sort" [tLu], tNil, .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [.bvar 2, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [.bvar 3, .lam (.app "Pi" [.bvar 4, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 4], .bvar 3], .lam (.bvar 3)])])])])]), .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.app "Sort" [tLv], .lam (.app "Pi" [.app "Pi" [.bvar 2, .lam (.bvar 1)], .lam (.app "Pi" [.app "Pi" [.bvar 3, .lam (.app "Pi" [.bvar 4, .lam (.app "Pi" [.app "App" [.app "App" [.bvar 4, .bvar 1], .bvar 0], .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], .bvar 4], .app "App" [.bvar 3, .bvar 2]], .app "App" [.bvar 3, .bvar 1]])])])], .lam (.app "Pi" [.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 4], .bvar 3], .lam (.bvar 3)])])])])])])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req iL_sortU)
      (prems_cons (.all [] fun k1 _ => .req (qL_2 k1)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qM_15 (k1 k2 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psM, usM, .app "Pi" [freshAtom k1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2])], .app "Pi" [freshAtom k1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psM, usM, freshAtom k1, freshAtom k1, tNil, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2]), .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2])])
    (bound := (k1 + k2 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (iM_var k1))
      (prems_cons (.all [] fun k3 _ => .req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psM, usM, .app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], freshAtom k2, freshAtom k2])
      (bound := (k1 + k2 + k3 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req (cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 6) rfl))
      (vs := [psM, usM, .app "Const" [nQuotT, tUs1], .app "Const" [nQuotT, tUs1], freshAtom k1, freshAtom k1])
      (bound := (k1 + k2 + k3 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
      (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
      (prems_cons (.req iM_cnstQuot)
        (prems_cons (.req (iM_var k1)) prems_nil)) rfl (litsOkConv_ne (by decide))))
        (prems_cons (.req (iM_var k2)) prems_nil)) rfl (litsOkConv_ne (by decide)))) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qM_17 (k1 k2 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psM, usM, .app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])], .app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psM, usM, freshAtom k1, freshAtom k1, tNil, .lam (.app "Sort" [tZero]), .lam (.app "Sort" [tZero])])
    (bound := (k1 + k2 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (iM_var k1))
      (prems_cons (.all [] fun k3 _ => .req iM_sortZ) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qM_16 (k1 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psM, usM, .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psM, usM, freshAtom k1, freshAtom k1, tNil, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])]), .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])])
    (bound := (k1 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (iM_var k1))
      (prems_cons (.all [] fun k2 _ => .req (qM_17 k1 k2)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qM_14 (k1 : Nat) :
    SDerivable Th Γ (.app "inst-lvls" [psM, usM, .app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [freshAtom k1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .bvar 1])])], .app "Pi" [.app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [freshAtom k1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .bvar 1])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psM, usM, .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], .app "Pi" [freshAtom k1, .lam (.app "Pi" [freshAtom k1, .lam (.app "Sort" [tZero])])], tNil, .lam (.app "Pi" [freshAtom k1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .bvar 1])]), .lam (.app "Pi" [freshAtom k1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], freshAtom k1], .bvar 1])])])
    (bound := (k1 + 1)) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (qM_16 k1))
      (prems_cons (.all [] fun k2 _ => .req (qM_15 k1 k2)) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem qM_13 :
    SDerivable Th Γ (.app "inst-lvls" [psM, usM, .app "Pi" [.app "Sort" [tLu], .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.bvar 1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 2], .bvar 1])])])], .app "Pi" [.app "Sort" [tLu], .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.bvar 1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 2], .bvar 1])])])]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part4 (i := 8) rfl))
    (vs := [psM, usM, .app "Sort" [tLu], .app "Sort" [tLu], tNil, .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.bvar 1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 2], .bvar 1])])]), .lam (.app "Pi" [.app "Pi" [.bvar 0, .lam (.app "Pi" [.bvar 1, .lam (.app "Sort" [tZero])])], .lam (.app "Pi" [.bvar 1, .lam (.app "App" [.app "App" [.app "Const" [nQuotT, tUs1], .bvar 2], .bvar 1])])])])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by gv_tac))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req iM_sortU)
      (prems_cons (.all [] fun k1 _ => .req (qM_14 k1)) prems_nil)) rfl
    (litsOkConv_ne (by decide))


/-- `Quot.lift.{u,v}`'s type instantiated at its own parameters. -/
theorem iL_root : SDerivable Th Γ (.app "inst-lvls" [psL, usL, tTL, tTL]) := qL_1

/-- `Quot.mk.{u}`'s type instantiated at its own parameter. -/
theorem iM_root : SDerivable Th Γ (.app "inst-lvls" [psM, usM, tTM, tTM]) := qM_13

end Inst


/-- `r : α → α → Prop`, `f : α → β`, `h : ∀ a b, r a b → f a = f b`, over the locals `α`, `r`,
`β`, `f` (the generative names `0` to `3`). -/
def tr : TTerm := .app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Sort" [tZero])])]
def tf : TTerm := .app "Pi" [freshAtom 0, .lam (freshAtom 2)]
def th : TTerm :=
  .app "Pi" [freshAtom 0, .lam (.app "Pi" [freshAtom 0, .lam (.app "Pi"
    [.app "App" [.app "App" [freshAtom 1, .bvar 1], .bvar 0],
     .lam (.app "App" [.app "App" [.app "App" [.app "Const" [nEqT, tVs], freshAtom 2],
       .app "App" [freshAtom 3, .bvar 2]], .app "App" [freshAtom 3, .bvar 1]])])])]

def ctx : TCtx :=
  [("Local", .app "local-decl" [freshAtom 5, .app "cdecl" [freshAtom 0]]),
   ("Local", .app "local-decl" [freshAtom 4, .app "cdecl" [th]]),
   ("Local", .app "local-decl" [freshAtom 3, .app "cdecl" [tf]]),
   ("Local", .app "local-decl" [freshAtom 2, .app "cdecl" [.app "Sort" [tLv]]]),
   ("Local", .app "local-decl" [freshAtom 1, .app "cdecl" [tr]]),
   ("Local", .app "local-decl" [freshAtom 0, .app "cdecl" [.app "Sort" [tLu]]]),
   ("LParam", .app "lparam-in" [nu]),
   ("LParam", .app "lparam-in" [nv]),
   ("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

theorem mem_a : ("Local", Term.app "local-decl" [freshAtom 5, .app "cdecl" [freshAtom 0]]) ∈ ctx := by
  simp [ctx]
theorem mem_h : ("Local", Term.app "local-decl" [freshAtom 4, .app "cdecl" [th]]) ∈ ctx := by
  simp [ctx]
theorem mem_f : ("Local", Term.app "local-decl" [freshAtom 3, .app "cdecl" [tf]]) ∈ ctx := by
  simp [ctx]
theorem mem_β : ("Local", Term.app "local-decl" [freshAtom 2, .app "cdecl" [.app "Sort" [tLv]]]) ∈ ctx := by
  simp [ctx]
theorem mem_r : ("Local", Term.app "local-decl" [freshAtom 1, .app "cdecl" [tr]]) ∈ ctx := by
  simp [ctx]
theorem mem_α : ("Local", Term.app "local-decl" [freshAtom 0, .app "cdecl" [.app "Sort" [tLu]]]) ∈ ctx := by
  simp [ctx]
theorem mem_lpU : ("LParam", Term.app "lparam-in" [nu]) ∈ ctx := by simp [ctx]
theorem mem_lpV : ("LParam", Term.app "lparam-in" [nv]) ∈ ctx := by simp [ctx]
theorem mem_safety : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ ctx := by
  simp [ctx]

theorem convCtx : ConvCtx env [uL, vL] .safe ctx where
  fam := by
    simp only [ctx]
    exact ctxOnlyFamHeads_cons (fam := "Local") (ctxOnlyFamHeads_cons (fam := "Local")
      (ctxOnlyFamHeads_cons (fam := "Local") (ctxOnlyFamHeads_cons (fam := "Local")
      (ctxOnlyFamHeads_cons (fam := "Local") (ctxOnlyFamHeads_cons (fam := "Local")
      (ctxOnlyFamHeads_cons (fam := "LParam") (ctxOnlyFamHeads_cons (fam := "LParam")
      (ctxOnlyFamHeads_cons (fam := "CtxSafety") ctxOnlyFamHeads_nil (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  lparams :=
    ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_cons_other (by decide)
      (ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_cons_other (by decide)
      (ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_cons_other (by decide)
      (ctxLParamsIn_cons_lparam (kp := uL) (ctxLParamsIn_cons_lparam (kp := vL)
      (ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_nil [])))))))))
  safety := by
    intro f sv hm
    simp only [ctx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ |
      ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, rfl, -⟩
    all_goals first | exact absurd h (by decide) | rfl
  tmpSig := by
    intro f c sg hm
    simp only [ctx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ |
      ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact absurd h (by decide)

/-- `h`'s type in the translated context. -/
def Rh : RawExpr :=
  .forallE an (.bvar 3) (.forallE an (.bvar 4) (.forallE an (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.const KName.eqName [.param vL]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
      (.app (.bvar 3) (.bvar 1))) biD) biD) biD

/-- The translation of the control context. -/
def Δ : List RawLocalDecl :=
  [.cdecl (.bvar 4), .cdecl Rh, .cdecl (.forallE an (.bvar 2) (.bvar 1) biD),
   .cdecl (.sort (.param vL)),
   .cdecl (.forallE an (.bvar 0) (.forallE an (.bvar 1) (.sort .zero) biD) biD),
   .cdecl (.sort (.param uL))]

theorem locals : LocalsTr true [uL, vL] (ctxLocals ctx) [5, 4, 3, 2, 1, 0] Δ := by
  have h0 : LocalsTr true [uL, vL] [(freshAtom 0, .app "cdecl" [.app "Sort" [tLu]])] [0]
      [.cdecl (.sort (.param uL))] := .cdecl .nil (by simp) rfl rfl
  have h1 := LocalsTr.cdecl (k := 1) (A := tr) h0 (by simp) rfl rfl
  have h2 := LocalsTr.cdecl (k := 2) (A := .app "Sort" [tLv]) h1 (by simp) rfl rfl
  have h3 := LocalsTr.cdecl (k := 3) (A := tf) h2 (by simp) rfl rfl
  have h4 := LocalsTr.cdecl (k := 4) (A := th) h3 (by simp) rfl rfl
  have h5 := LocalsTr.cdecl (k := 5) (A := freshAtom 0) h4 (by simp) rfl rfl
  have hl : ctxLocals ctx = [(freshAtom 5, .app "cdecl" [freshAtom 0]), (freshAtom 4, .app "cdecl" [th]),
      (freshAtom 3, .app "cdecl" [tf]), (freshAtom 2, .app "cdecl" [.app "Sort" [tLv]]),
      (freshAtom 1, .app "cdecl" [tr]), (freshAtom 0, .app "cdecl" [.app "Sort" [tLu]])] := by
    simp [ctx, ctxLocals, localEntry?]
  rw [hl]
  exact h5

/-! The derivation in the control context. -/

theorem host_succ12 : natHostRel 8 (.app "Nat.succ" [.code 1, .code 2]) := by
  simp [natHostRel, compute]; decide

theorem h_ok {n : TTerm} (hm : ("LParam", Term.app "lparam-in" [n]) ∈ ctx)
    (hg : [n].all (goodVal 0) = true) :
    SDerivable Th ctx (.app "lvl-ok" [.app "l-param" [n]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 1) rfl)) (vs := [n]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil) (prems_cons (.req (.assumption hm)) prems_nil)
    rfl (litsOkConv_ne (by decide))

theorem h_oks1 {l : TTerm} (hg : [l, tNil].all (goodVal 0) = true)
    (h : SDerivable Th ctx (.app "lvl-ok" [l])) :
    SDerivable Th ctx (.app "lvls-ok" [.app "cons" [l, tNil]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 6) rfl)) (vs := [l, tNil]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req h) (prems_cons (.req (kit_to_ext store_heads d_lvlsOkNil (by decide)
      (by decide))) prems_nil)) rfl (litsOkConv_ne (by decide))

theorem h_oksL : SDerivable Th ctx (.app "lvls-ok" [usL]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 6) rfl)) (vs := [tLu, tVs]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (h_ok mem_lpU (by decide)))
      (prems_cons (.req (h_oks1 (by decide) (h_ok mem_lpV (by decide)))) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem h_eq1 {l : TTerm} (hg : [l].all (goodVal 0) = true) :
    SDerivable Th ctx (.app "lvl-eq" [l, l]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 61) rfl)) (vs := [l]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) hg) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem h_eqs1 {l : TTerm} (hg : [l, l, tNil, tNil].all (goodVal 0) = true) :
    SDerivable Th ctx (.app "lvls-eq" [.app "cons" [l, tNil], .app "cons" [l, tNil]]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 64) rfl)) (vs := [l, l, tNil, tNil]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (h_eq1 (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg ⊢
      exact hg.1)))
      (prems_cons (.req (kit_to_ext store_heads d_lvlsEqNil (by decide) (by decide))) prems_nil))
    rfl (litsOkConv_ne (by decide))

theorem h_eqsL : SDerivable Th ctx (.app "lvls-eq" [usL, usL]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 64) rfl)) (vs := [tLu, tLu, tVs, tVs]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (h_eq1 (by decide))) (prems_cons (.req (h_eqs1 (by decide))) prems_nil)) rfl
    (litsOkConv_ne (by decide))

theorem h_len1 {x : TTerm} (hx : [x].all (goodVal 0) = true) :
    SDerivable Th ctx (.app "list-len" [.app "cons" [x, tNil], .code 1]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 73) rfl)) (vs := [tNil, .code 0, .code 1, x])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hx ⊢; simp [hx]; decide))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (kit_to_ext store_heads d_listLenNil (by decide) (by decide)))
      (prems_cons (.req (cx_host Ctl.host_succ01 (litsOkConv_ne (by decide)))) prems_nil))
    rfl (litsOkConv_ne (by decide))

theorem h_len2 {x y : TTerm} (hg : [x, y].all (goodVal 0) = true) :
    SDerivable Th ctx (.app "list-len" [.app "cons" [x, .app "cons" [y, tNil]], .code 2]) := by
  have hy : [y].all (goodVal 0) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg ⊢; exact hg.2
  have hx : goodVal 0 x = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg; exact hg.1
  exact cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 73) rfl))
    (vs := [.app "cons" [y, tNil], .code 1, .code 2, x]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hy ⊢
      refine ⟨?_, by decide, by decide, hx⟩
      simp [goodVal, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf, namesOfList,
        hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, tNil] at hy ⊢
      exact hy))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (h_len1 hy))
      (prems_cons (.req (cx_host host_succ12 (litsOkConv_ne (by decide)))) prems_nil))
    rfl (litsOkConv_ne (by decide))

theorem h_sameL : SDerivable Th ctx (.app "same-len" [usL, psL, .app "tt" []]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 71) rfl))
    (vs := [usL, .code 2, psL, .code 2, .app "tt" []]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (h_len2 (by decide))) (prems_cons (.req (h_len2 (by decide)))
      (prems_cons (.req (kit_to_ext store_heads (d_eqB 2) (by decide) (by decide))) prems_nil)))
    rfl (litsOkConv_ne (by decide))

theorem h_sameM : SDerivable Th ctx (.app "same-len" [usM, psM, .app "tt" []]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 71) rfl))
    (vs := [usM, .code 1, psM, .code 1, .app "tt" []]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (h_len1 (by decide))) (prems_cons (.req (h_len1 (by decide)))
      (prems_cons (.req (kit_to_ext store_heads (d_eqB 1) (by decide) (by decide))) prems_nil)))
    rfl (litsOkConv_ne (by decide))

/-- `(conv (Const c us) (Const c us) T)` for a quotient constant at its own parameters. -/
theorem d_cnst {c ps us T : TTerm} (hsig : store (.app "env-sig" [c, .app "sig" [ps, T, tSafe]]))
    (hg : [c, ps, T, tSafe, tSafe, us, us, T].all (goodVal 0) = true)
    (hg1 : [c, .app "sig" [ps, T, tSafe]].all (goodVal 0) = true)
    (hsame : SDerivable Th ctx (.app "same-len" [us, ps, .app "tt" []]))
    (hoks : SDerivable Th ctx (.app "lvls-ok" [us]))
    (heqs : SDerivable Th ctx (.app "lvls-eq" [us, us]))
    (hi : SDerivable Th ctx (.app "inst-lvls" [ps, us, T, T]))
    (hok : LitsOkConv (.app "conv" [.app "Const" [c, us], .app "Const" [c, us], T])) :
    SDerivable Th ctx (.app "conv" [.app "Const" [c, us], .app "Const" [c, us], T]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvConst) (vs := [c, ps, T, tSafe, tSafe, us, us, T])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) hg)
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))
    (prems_cons (.req (kit_to_ext store_heads (d_constSig (b := 0) hsig hg1) (by decide) (by decide)))
      (prems_cons (.req (.assumption mem_safety))
      (prems_cons (.req (kit_to_ext store_heads (d_safetyOk (saf := tSafe) (b := 0) (by decide))
        (by decide) (by decide)))
      (prems_cons (.req hsame) (prems_cons (.req hoks) (prems_cons (.req hoks)
      (prems_cons (.req heqs) (prems_cons (.req hi) prems_nil)))))))) rfl hok

def tLiftC : TTerm := .app "Const" [nLiftT, usL]
def tMkC : TTerm := .app "Const" [nMkT, usM]
def lift1 : TTerm := .app "App" [tLiftC, freshAtom 0]
def lift2 : TTerm := .app "App" [lift1, freshAtom 1]
def lift3 : TTerm := .app "App" [lift2, freshAtom 2]
def lift4 : TTerm := .app "App" [lift3, freshAtom 3]
def lift5 : TTerm := .app "App" [lift4, freshAtom 4]
def mk1 : TTerm := .app "App" [tMkC, freshAtom 0]
def mk2 : TTerm := .app "App" [mk1, freshAtom 1]
def mk3 : TTerm := .app "App" [mk2, freshAtom 5]
/-- `Quot.lift.{u,v} α r β f h (Quot.mk.{u} α r a)`. -/
def lift6 : TTerm := .app "App" [lift5, mk3]

theorem d_liftC : SDerivable Th ctx (.app "conv" [tLiftC, tLiftC, tTL]) :=
  d_cnst (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide) (by decide) h_sameL h_oksL
    h_eqsL iL_root (litsOkConv_of (by decide) (by decide) (by decide))

theorem d_mkC : SDerivable Th ctx (.app "conv" [tMkC, tMkC, tTM]) :=
  d_cnst (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by decide) (by decide) h_sameM
    (h_oks1 (by decide) (h_ok mem_lpU (by decide))) (h_eqs1 (by decide)) iM_root
    (litsOkConv_of (by decide) (by decide) (by decide))

theorem d_var {x A : TTerm} (hm : ("Local", Term.app "local-decl" [x, .app "cdecl" [A]]) ∈ ctx)
    (hg : [x, A].all (goodVal 6) = true) (hok : LitsOkConv (.app "conv" [x, x, A])) :
    SDerivable Th ctx (.app "conv" [x, x, A]) :=
  cx_var store_heads (b := 6) hm hg hok

theorem d_lift1 : SDerivable Th ctx (.app "conv" [lift1, lift1, tT1]) :=
  cx_app (Bb := tB0) (b := 6) (by decide) d_liftC
    (d_var mem_α (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))
theorem d_lift2 : SDerivable Th ctx (.app "conv" [lift2, lift2, tT2]) :=
  cx_app (Bb := tB1) (b := 6) (by decide) d_lift1
    (d_var mem_r (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))
theorem d_lift3 : SDerivable Th ctx (.app "conv" [lift3, lift3, tT3]) :=
  cx_app (Bb := tB2) (b := 6) (by decide) d_lift2
    (d_var mem_β (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))
theorem d_lift4 : SDerivable Th ctx (.app "conv" [lift4, lift4, tT4]) :=
  cx_app (Bb := tB3) (b := 6) (by decide) d_lift3
    (d_var mem_f (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))
theorem d_lift5 : SDerivable Th ctx (.app "conv" [lift5, lift5, tT5]) :=
  cx_app (Bb := tB4) (b := 6) (by decide) d_lift4
    (d_var mem_h (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))
theorem d_mk1 : SDerivable Th ctx (.app "conv" [mk1, mk1, tM1]) :=
  cx_app (Bb := tMB0) (b := 6) (by decide) d_mkC
    (d_var mem_α (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))
theorem d_mk2 : SDerivable Th ctx (.app "conv" [mk2, mk2, tM2]) :=
  cx_app (Bb := tMB1) (b := 6) (by decide) d_mk1
    (d_var mem_r (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))
theorem d_mk3 : SDerivable Th ctx (.app "conv" [mk3, mk3, tM3]) :=
  cx_app (Bb := tMB2) (b := 6) (by decide) d_mk2
    (d_var mem_a (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))
theorem d_lift6 : SDerivable Th ctx (.app "conv" [lift6, lift6, freshAtom 2]) :=
  cx_app (Bb := tB5) (b := 6) (by decide) d_lift5 d_mk3 rfl
    (litsOkConv_of (by decide) (by decide) (by decide))

/-- `f a : β`. -/
theorem d_fa : SDerivable Th ctx
    (.app "conv" [.app "App" [freshAtom 3, freshAtom 5], .app "App" [freshAtom 3, freshAtom 5], freshAtom 2]) :=
  cx_app (Bb := freshAtom 2) (b := 6) (by decide)
    (d_var mem_f (by decide) (litsOkConv_of (by decide) (by decide) (by decide)))
    (d_var mem_a (by decide) (litsOkConv_of (by decide) (by decide) (by decide))) rfl
    (litsOkConv_of (by decide) (by decide) (by decide))

theorem mem_lpRules_of_part8a {r : PaperRule} {i : Nat} (h : lpRulesPart8a[i]? = some r) :
    r ∈ lpRules := by
  simp only [lpRules, List.mem_append]
  exact .inl (.inl (.inr (List.mem_of_getElem? h)))

/-- `(quot-ready unit tt)`: the store registers the four quotient constants (`qr/y`). -/
theorem h_quotReady : SDerivable Th ctx (.app "quot-ready" [.app "unit" [], .app "tt" []]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part8a (i := 80) rfl)) (vs := []) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) rfl) (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil))))
    (prems_cons (.req (cx_store (Or.inl rfl) (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_store (Or.inr (Or.inl rfl)) (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inl rfl))) (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (litsOkConv_ne (by decide))))
        prems_nil)))) rfl (litsOkConv_ne (by decide))

/-- **Positive control, a quotient computation:** `Quot.lift f h (Quot.mk r a) ≡ f a : β`
(`cv/quot`). -/
theorem derive_quot : SDerivable Th ctx
    (.app "conv" [lift6, .app "App" [freshAtom 3, freshAtom 5], freshAtom 2]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvQuot)
    (vs := [tLu, tLv, freshAtom 0, freshAtom 1, freshAtom 2, freshAtom 3, freshAtom 4, freshAtom 5])
    (bound := 6) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom .nil)))))
    (prems_cons (.req h_quotReady) (prems_cons (.req (h_ok mem_lpU (by decide)))
      (prems_cons (.req (h_ok mem_lpV (by decide))) (prems_cons (.req d_lift6)
      (prems_cons (.req d_fa) prems_nil))))) rfl (litsOkConv_of (by decide) (by decide) (by decide))

/-- `Quot.lift.{u,v} α r β f h (Quot.mk.{u} α r a)` in the translated context. -/
def lhsR : RawExpr :=
  .app (.app (.app (.app (.app (.app (.const KName.quotLiftName [.param uL, .param vL]) (.bvar 5))
    (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
    (.app (.app (.app (.const KName.quotMkName [.param uL]) (.bvar 5)) (.bvar 4)) (.bvar 0))

/-- The derivation means `quotLiftBeta` in the control environment. -/
theorem quot_typed : TypedDefEq true .semEqZero env (fun _ => False) [uL, vL] .safe Δ lhsR
    (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hd⟩ := convExt_sound (eqs := fun _ => False)
    store_heads storeSim storeIndSim storeQuotSim (polyInstConv _ _) (polyInstTele _ _) convCtx
    derive_quot _ _ locals
  have e1 : trTm [5, 4, 3, 2, 1, 0] 0 lift6 = some lhsR := by
    simp [trTm, lift6, lift5, lift4, lift3, lift2, lift1, mk3, mk2, mk1, tLiftC, tMkC, nLiftT,
      nMkT, usL, usM, tLu, tLv, nu, nv, nmT, tNm1, tNm2, tNmStr, tNmAnon, tNil, freshAtom,
      toKName?, toKLevelList?, toKLevel?, lhsR, KName.quotLiftName, KName.quotMkName,
      KName.mkStr2, uL, vL, kN] <;> decide
  have e2 : trTm [5, 4, 3, 2, 1, 0] 0 (.app "App" [freshAtom 3, freshAtom 5]) =
      some (.app (.bvar 2) (.bvar 0)) := by
    simp [trTm, freshAtom] <;> decide
  have e3 : trTm [5, 4, 3, 2, 1, 0] 0 (freshAtom 2) = some (.bvar 3) := by
    simp [trTm, freshAtom] <;> decide
  rw [e1] at ht; rw [e2] at hs; rw [e3] at hA
  cases ht; cases hs; cases hA
  exact hd

/-- **Negative control, quotients:** in the string control store, which registers no quotient,
`cv/quot` never fires. -/
theorem quot_refused_without_init {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels 8 StrCtl.store) lpFamHead cvQuot inst) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable StrCtl.Th StrCtl.ctx p :=
  quot_needs_init StrCtl.store_heads StrCtl.convCtx.fam (by
    intro h
    simp only [StrCtl.store, Ctl.sigNat, Ctl.sigZero, Ctl.sigSucc, Ctl.indNat, StrCtl.sigChar,
      StrCtl.sigOfNat, StrCtl.sigNil, StrCtl.sigCons, StrCtl.sigString, StrCtl.sigOfList,
      Term.app.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)) hi

end QuotCtl


/-! ### The structure-eta control environment

`P2 : Type` is a structure with two fields, `P2.mk : Prop → Prop → P2`. Beside it, three inductive
types the kernel's structure eta excludes, each for one reason: `B : Type` has two constructors,
`Ix : Prop → Type` has an index, and `R : Type` is recursive (its constructor takes an `R`). The
context has `x : P2`, in a safe declaration. The store holds the signatures of `P2` and `P2.mk`, the
inductive entries of the four types and the constructor entry of `P2.mk`; binders are anonymous,
as the kernel reads them. -/

namespace EtaCtl

def kP : KName := kN "P2"
def kPmk : KName := kN "P2.mk"
def kB : KName := kN "B"
def kIx : KName := kN "Ix"
def kR : KName := kN "R"
def nP : TTerm := nmT "P2"
def nPmk : TTerm := nmT "P2.mk"
def nB : TTerm := nmT "B"
def nIx : TTerm := nmT "Ix"
def nR : TTerm := nmT "R"
def tP : TTerm := cT "P2"
def tPmk : TTerm := cT "P2.mk"
/-- `Prop → P2`. -/
def tPmkTy1 : TTerm := .app "Pi" [tProp, .lam tP]
/-- `Prop → Prop → P2`. -/
def tPmkTy : TTerm := .app "Pi" [tProp, .lam tPmkTy1]
def tFFF : TTerm := .app "ind-flags" [.app "ff" [], .app "ff" [], .app "ff" []]
def entryP : TTerm := .app "ind-entry" [.app "ihdr" [nP, tNil, tSort1],
  .app "ind-counts" [.code 0, .code 0, .code 0],
  .app "imeta" [.app "cons" [nP, tNil], .app "cons" [nPmk, tNil], tFFF]]
def entryPmk : TTerm := .app "ctor-entry" [.app "ihdr" [nPmk, tNil, tPmkTy], nP,
  .app "cinfo" [.code 0, .app "pair" [.code 0, .code 2], .app "ff" []]]
/-- Two constructors. -/
def entryB : TTerm := .app "ind-entry" [.app "ihdr" [nB, tNil, tSort1],
  .app "ind-counts" [.code 0, .code 0, .code 0],
  .app "imeta" [.app "cons" [nB, tNil], .app "cons" [nmT "B.t", .app "cons" [nmT "B.f", tNil]],
    tFFF]]
/-- One index. -/
def entryIx : TTerm := .app "ind-entry" [.app "ihdr" [nIx, tNil, .app "Pi" [tProp, .lam tSort1]],
  .app "ind-counts" [.code 0, .code 1, .code 0],
  .app "imeta" [.app "cons" [nIx, tNil], .app "cons" [nmT "Ix.mk", tNil], tFFF]]
/-- The recursive flag. -/
def entryR : TTerm := .app "ind-entry" [.app "ihdr" [nR, tNil, tSort1],
  .app "ind-counts" [.code 0, .code 0, .code 0],
  .app "imeta" [.app "cons" [nR, tNil], .app "cons" [nmT "R.mk", tNil],
    .app "ind-flags" [.app "tt" [], .app "ff" [], .app "ff" []]]]

def sigP : TTerm := .app "env-sig" [nP, .app "sig" [tNil, tSort1, tSafe]]
def sigPmk : TTerm := .app "env-sig" [nPmk, .app "sig" [tNil, tPmkTy, tSafe]]
def indP : TTerm := .app "env-ind" [nP, entryP]
def ctorPmk : TTerm := .app "env-ctor" [nPmk, entryPmk]
def indB : TTerm := .app "env-ind" [nB, entryB]
def indIx : TTerm := .app "env-ind" [nIx, entryIx]
def indR : TTerm := .app "env-ind" [nR, entryR]

def store (a : TTerm) : Prop :=
  a = sigP ∨ a = sigPmk ∨ a = indP ∨ a = ctorPmk ∨ a = indB ∨ a = indIx ∨ a = indR

def pR : RawExpr := .const kP []
def pmkTyR : RawExpr := .forallE an (.sort .zero) (.forallE an (.sort .zero) pR biD) biD
def pInfo : RawConstInfo :=
  .inductInfo kP [] (.sort (.succ .zero)) 0 0 0 [kP] [kPmk] false false false
def pmkInfo : RawConstInfo := .ctorInfo kPmk [] pmkTyR kP 0 0 2 false
def bInfo : RawConstInfo :=
  .inductInfo kB [] (.sort (.succ .zero)) 0 0 0 [kB] [kN "B.t", kN "B.f"] false false false
def ixInfo : RawConstInfo :=
  .inductInfo kIx [] (.forallE an (.sort .zero) (.sort (.succ .zero)) biD) 0 1 0 [kIx]
    [kN "Ix.mk"] false false false
def rInfo : RawConstInfo :=
  .inductInfo kR [] (.sort (.succ .zero)) 0 0 0 [kR] [kN "R.mk"] true false false

def env : RawEnv where
  lookup n :=
    if n = kP then some pInfo
    else if n = kPmk then some pmkInfo
    else if n = kB then some bInfo
    else if n = kIx then some ixInfo
    else if n = kR then some rInfo
    else none
  quotInit := false

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    ci = pInfo ∨ ci = pmkInfo ∨ ci = bInfo ∨ ci = ixInfo ∨ ci = rInfo := by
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

theorem env_P : env.lookup kP = some pInfo := by simp [env]
theorem env_Pmk : env.lookup kPmk = some pmkInfo := by simp [env, kP, kPmk, kN]
theorem env_B : env.lookup kB = some bInfo := by simp [env, kP, kPmk, kB, kN]
theorem env_Ix : env.lookup kIx = some ixInfo := by simp [env, kP, kPmk, kB, kIx, kN]
theorem env_R : env.lookup kR = some rInfo := by simp [env, kP, kPmk, kB, kIx, kR, kN]

theorem env_mono : ∀ c ci, env.lookup c = some ci → ci.levelParams = [] := by
  intro c ci h
  rcases env_lookup h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem store_heads : StoreHeadsOnly store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem storeSim : StoreSim store env where
  sig := by
    intro c sg h
    simp only [store, sigP, sigPmk, indP, ctorPmk, indB, indIx, indR, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨_, _, tNil, tSort1, tSafe, rfl, env_P, rfl, rfl, rfl, rfl,
        by simp [pInfo, RawConstInfo.isUnsafe], by simp [pInfo, RawConstInfo.isPartial]⟩
    · exact ⟨_, _, tNil, tPmkTy, tSafe, rfl, env_Pmk, rfl, rfl, rfl, rfl,
        by simp [pmkInfo, RawConstInfo.isUnsafe], by simp [pmkInfo, RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [store, sigP, sigPmk, indP, ctorPmk, indB, indIx, indR, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact absurd h (by decide)

theorem storeIndSim : StoreIndSim store env where
  ind := by
    intro I e h
    simp only [store, sigP, sigPmk, indP, ctorPmk, indB, indIx, indR, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨kP, tNil, tSort1, .app "cons" [nP, tNil], .app "cons" [nPmk, tNil], 0, 0, 0, [],
        .sort (.succ .zero), [kP], [kPmk], false, false, false, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        env_P⟩
    · exact ⟨kB, tNil, tSort1, .app "cons" [nB, tNil],
        .app "cons" [nmT "B.t", .app "cons" [nmT "B.f", tNil]], 0, 0, 0, [], .sort (.succ .zero),
        [kB], [kN "B.t", kN "B.f"], false, false, false, rfl, rfl, rfl, rfl, rfl, rfl, rfl, env_B⟩
    · exact ⟨kIx, tNil, .app "Pi" [tProp, .lam tSort1], .app "cons" [nIx, tNil],
        .app "cons" [nmT "Ix.mk", tNil], 0, 1, 0, [],
        .forallE an (.sort .zero) (.sort (.succ .zero)) biD, [kIx], [kN "Ix.mk"], false, false,
        false, rfl, rfl, rfl, rfl, rfl, rfl, rfl, env_Ix⟩
    · exact ⟨kR, tNil, tSort1, .app "cons" [nR, tNil], .app "cons" [nmT "R.mk", tNil], 0, 0, 0,
        [], .sort (.succ .zero), [kR], [kN "R.mk"], true, false, false, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, env_R⟩
  ctor := by
    intro c e h
    simp only [store, sigP, sigPmk, indP, ctorPmk, indB, indIx, indR, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kPmk, kP, tNil, tPmkTy, nP, 0, 0, 2, [], pmkTyR, false, rfl, rfl, rfl, rfl, rfl, rfl,
      env_Pmk⟩

theorem storeQuotSim : StoreQuotSim store env := by
  intro h
  simp only [store, sigP, sigPmk, indP, ctorPmk, indB, indIx, indR, Term.app.injEq,
    List.cons.injEq, and_true] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    exact absurd h (by decide)

def fvX : TTerm := freshAtom 0

/-- `x : P2`, in a safe declaration. -/
def ctx : TCtx :=
  [("Local", .app "local-decl" [fvX, .app "cdecl" [tP]]),
   ("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

theorem convCtx : ConvCtx env [] .safe ctx where
  fam := ctxOnlyFamHeads_cons (fam := "Local")
    (ctxOnlyFamHeads_cons (fam := "CtxSafety") ctxOnlyFamHeads_nil (by decide)) (by decide)
  lparams := ctxLParamsIn_cons_other (by decide)
    (ctxLParamsIn_cons_other (by decide) (ctxLParamsIn_nil []))
  safety := by
    intro f sv hm
    simp only [ctx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, -, -, rfl, -⟩
    · exact absurd h (by decide)
    · rfl
  tmpSig := by
    intro f c sg hm
    simp only [ctx, List.mem_cons, Prod.mk.injEq, Term.app.injEq, List.cons.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact absurd h (by decide)

theorem locals : LocalsTr true [] (ctxLocals ctx) [0] [.cdecl pR] := by
  have h0 : LocalsTr true [] [(fvX, .app "cdecl" [tP])] [0] [.cdecl pR] :=
    .cdecl .nil (by simp) (by simp [tP, cT, nmT, trTm, toKName?, toKLevelList?, pR, kP, kN]) rfl
  simpa [ctx, ctxLocals, localEntry?, fvX] using h0

theorem mem_safety : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ ctx := by
  simp [ctx]
theorem mem_x : ("Local", Term.app "local-decl" [fvX, .app "cdecl" [tP]]) ∈ ctx := by simp [ctx]

abbrev Th := ConvExtTheory 8 store

theorem host_succ12 : natHostRel 8 (.app "Nat.succ" [.code 1, .code 2]) := by
  simp [natHostRel, compute]; decide
theorem host_ble12 : natHostRel 8 (.app "Nat.ble" [.code 1, .code 2, .app "tt" []]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩
theorem host_ble22 : natHostRel 8 (.app "Nat.ble" [.code 2, .code 2, .app "tt" []]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩

section Helpers

variable {Γ : TCtx}

theorem h_lvlOkZero : SDerivable Th Γ (.app "lvl-ok" [tZero]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 0) rfl)) (vs := []) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) rfl) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem h_lvlEqZero : SDerivable Th Γ (.app "lvl-eq" [tZero, tZero]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 61) rfl)) (vs := [tZero]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) rfl) .nil prems_nil rfl (litsOkConv_ne (by decide))

theorem h_lvlNormOne : SDerivable Th Γ (.app "lvl-norm" [tOne, tOne]) :=
  kit_to_ext store_heads (d_lvlNormOne (maxNat := 8) (store := store) (ts := []) (Γ := Γ))
    (by decide) (by decide)

/-- `(lvl-norm (l-imax 1 1) 1)`. -/
theorem h_lvlNormImaxOne :
    SDerivable Th Γ (.app "lvl-norm" [.app "l-imax" [tOne, tOne], tOne]) := by
  have hmax : SDerivable Th Γ (.app "lvl-mk-max" [tOne, tOne, tOne]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 16) rfl)) (vs := [tOne]) (bound := 0) rfl rfl
      (solWf_tauOf (Nat.le_refl _) rfl) .nil prems_nil rfl (litsOkConv_ne (by decide))
  have him : SDerivable Th Γ (.app "lvl-norm-imax" [tOne, tOne, tOne]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 21) rfl)) (vs := [tOne, tZero, tOne])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) rfl) (.cons .atom .nil)
      (prems_cons (.req hmax) prems_nil) rfl (litsOkConv_ne (by decide))
  exact cx_step (mem_cx_lp (mem_lpRules_of_part3 (i := 32) rfl))
    (vs := [tOne, tOne, tOne, tOne, tOne]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) rfl)
    (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req h_lvlNormOne) (prems_cons (.req h_lvlNormOne) (prems_cons (.req him)
      prems_nil))) rfl (litsOkConv_ne (by decide))

/-- `Prop : Type` (`cv/sort`). -/
theorem d_prop : SDerivable Th Γ (.app "conv" [tProp, tProp, tSort1]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvSort) (vs := [tZero, tZero]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) rfl) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req h_lvlOkZero) (prems_cons (.req h_lvlOkZero) (prems_cons (.req h_lvlEqZero)
      prems_nil))) rfl (litsOkConv_of rfl rfl rfl)

/-- `P2 : Type`. -/
theorem d_P (hcur : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ) :
    SDerivable Th Γ (.app "conv" [tP, tP, tSort1]) :=
  cx_convConst store_heads (b := 0) (Or.inl rfl) hcur (by decide) (by decide)
    (litsOkConv_of rfl rfl rfl)

/-- `Prop → P2 : Type` (`cv/pi`). -/
theorem d_pmkTy1 (hcur : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ) :
    SDerivable Th Γ (.app "conv" [tPmkTy1, tPmkTy1, tSort1]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvPi)
    (vs := [tProp, tProp, tOne, tNil, .lam tP, .lam tP, tOne, tOne]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons premInst_freshWith (.cons .atom .nil)))
    (prems_cons (.req d_prop)
      (prems_cons (.all [] fun _ _ => .withAssump (.req (d_P (List.mem_cons_of_mem _ hcur))))
      (prems_cons (.req h_lvlNormImaxOne) prems_nil))) rfl (litsOkConv_of rfl rfl rfl)

/-- `Prop → Prop → P2 : Type` (`cv/pi`). -/
theorem d_pmkTy (hcur : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ) :
    SDerivable Th Γ (.app "conv" [tPmkTy, tPmkTy, tSort1]) :=
  cx_step (mem_cx_conv (by simp [convRules])) (r := cvPi)
    (vs := [tProp, tProp, tOne, tNil, .lam tPmkTy1, .lam tPmkTy1, tOne, tOne]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons premInst_freshWith (.cons .atom .nil)))
    (prems_cons (.req d_prop)
      (prems_cons (.all [] fun _ _ => .withAssump (.req (d_pmkTy1 (List.mem_cons_of_mem _ hcur))))
      (prems_cons (.req h_lvlNormImaxOne) prems_nil))) rfl (litsOkConv_of rfl rfl rfl)

end Helpers

/-! #### Positive control: structure eta at a local

`x ≡ P2.mk x.1 x.2 : P2` for `x : P2`, by `cv/structeta`. Its premises type `x` and the
constructor application; the two projections are typed by `cv/proj`, whose walk reaches field `0`
at once and field `1` after one step (the structure's sort is `Type`). -/

def p0 : TTerm := .app "Proj" [nP, .code 0, fvX]
def p1 : TTerm := .app "Proj" [nP, .code 1, fvX]
/-- The projections of `x`. -/
def fsP : TTerm := .app "cons" [p0, .app "cons" [p1, tNil]]
/-- `P2.mk x.1 x.2`. -/
def sP : TTerm := .app "App" [.app "App" [tPmk, p0], p1]

theorem d_params : SDerivable Th ctx (.app "cvp-params" [tPmkTy, tNil, tPmkTy]) :=
  cx_step (mem_cx_walk (by simp [projWalkRules])) (r := cvpNil) (vs := [tPmkTy]) (bound := 0) rfl
    rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

/-- The walk at field `1`: its type is `Prop` (`cvw/hit-ff`). -/
theorem d_walkAt1 {s : TTerm} (hs : goodVal 1 s = true) :
    SDerivable Th ctx (.app "cvp-walk" [nP, s, .app "ff" [], .code 1, .code 1, tPmkTy1, tProp]) :=
  cx_step (mem_cx_walk (by simp [projWalkRules])) (r := cvwHitFF)
    (vs := [tPmkTy1, tProp, .lam tP, tOne, tOne, nP, s, .code 1]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, hs, by decide⟩))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (d_pmkTy1 mem_safety)) (prems_cons (.req d_prop) prems_nil)) rfl
    (litsOkConv_ne (by decide))

/-- The walk reaches field `0` at once (`cvw/hit-ff`). -/
theorem d_walk0 {s : TTerm} (hs : goodVal 1 s = true) :
    SDerivable Th ctx (.app "cvp-walk" [nP, s, .app "ff" [], .code 0, .code 0, tPmkTy, tProp]) :=
  cx_step (mem_cx_walk (by simp [projWalkRules])) (r := cvwHitFF)
    (vs := [tPmkTy, tProp, .lam tPmkTy1, tOne, tOne, nP, s, .code 0]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, hs, by decide⟩))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (d_pmkTy mem_safety)) (prems_cons (.req d_prop) prems_nil)) rfl
    (litsOkConv_ne (by decide))

/-- The walk reaches field `1` past field `0`, instantiated with its projection (`cvw/step-ff`). -/
theorem d_walk1 {s : TTerm} (hs : goodVal 1 s = true) :
    SDerivable Th ctx (.app "cvp-walk" [nP, s, .app "ff" [], .code 0, .code 1, tPmkTy, tProp]) :=
  cx_step (mem_cx_walk (by simp [projWalkRules])) (r := cvwStepFF)
    (vs := [tPmkTy, tProp, .lam tPmkTy1, tOne, .code 0, .code 1, nP, s, .code 1, tProp])
    (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hs,
        by decide, by decide⟩))
    (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (d_pmkTy mem_safety))
      (prems_cons (.req (cx_host Ctl.host_succ01 (litsOkConv_ne (by decide))))
      (prems_cons (.req (d_walkAt1 hs)) prems_nil))) rfl (litsOkConv_ne (by decide))

theorem h_spineP : SDerivable Th ctx (.app "e-spine" [tP, tNil, tP, tNil]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 56) rfl)) (vs := [tP, tNil, tNil, tNil])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) .nil)
    prems_nil rfl (litsOkConv_ne (by decide))

/-- `(conv (Proj P2 i s) (Proj P2 i s) Prop)` for a term `s : P2`, given the walk to field `i`
(`cv/proj`). -/
theorem d_projP {s : TTerm} {i : Nat} (hg : goodVal 1 s = true) (hlit : litsOk s = true)
    (hs : SDerivable Th ctx (.app "conv" [s, s, tP]))
    (hsucc : natHostRel 8 (.app "Nat.succ" [.code (i : Int), .code ((i + 1 : Nat) : Int)]))
    (hble : natHostRel 8 (.app "Nat.ble" [.code ((i + 1 : Nat) : Int), .code 2, .app "tt" []]))
    (hw : SDerivable Th ctx
      (.app "cvp-walk" [nP, s, .app "ff" [], .code 0, .code (i : Int), tPmkTy, tProp])) :
    SDerivable Th ctx (.app "conv" [.app "Proj" [nP, .code (i : Int), s],
      .app "Proj" [nP, .code (i : Int), s], tProp]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvProj)
    (vs := [s, s, tP, tOne, nP, tNil, tNil, tNil, tSort1, .code 0, .code 0, .code 0,
      .app "cons" [nP, tNil], nPmk, tFFF, tNil, tPmkTy, .code 2, .app "ff" [], .code 0,
      .code (i : Int), .code ((i + 1 : Nat) : Int), .app "ff" [], tNil, tPmkTy, tPmkTy, tProp])
    (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      refine ⟨hg, hg, ?_⟩
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, StrCtl.goodVal_code _ _, StrCtl.goodVal_code _ _, by decide,
        by decide, by decide, by decide, by decide⟩))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom .nil)))))))))))))))))
    (prems_cons (.req hs) (prems_cons (.req (d_P mem_safety)) (prems_cons (.req h_spineP)
      (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inl rfl))) (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        (litsOkConv_ne (by decide))))
      (prems_cons (.req (kit_to_ext store_heads d_sameLenNil (by decide) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads d_sameLenNil (by decide) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads d_lvlsOkNil (by decide) (by decide)))
      (prems_cons (.req (cx_host Ctl.host_add000 (litsOkConv_ne (by decide))))
      (prems_cons (.req (kit_to_ext store_heads d_listLenNil (by decide) (by decide)))
      (prems_cons (.req (cx_host hsucc (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_host hble (litsOkConv_ne (by decide))))
      (prems_cons (.req (kit_to_ext store_heads d_lvlIsZeroOne (by decide) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads (d_listTakeZero (xs := tNil) (b := 0) (by decide))
        (by decide) (by decide)))
      (prems_cons (.req (kit_to_ext store_heads (d_instNil (e := tPmkTy) (b := 0) (by decide))
        (by decide) (by decide)))
      (prems_cons (.req d_params) (prems_cons (.req hw) prems_nil)))))))))))))))))
    rfl (litsOkConv_of (by simp [litsOk, litsOkList, litPayloadOk, hlit, nP, nmT])
      (by simp [litsOk, litsOkList, litPayloadOk, hlit, nP, nmT]) rfl)

theorem d_x : SDerivable Th ctx (.app "conv" [fvX, fvX, tP]) :=
  cx_var store_heads (b := 1) mem_x (by decide) (litsOkConv_of rfl rfl rfl)

/-- `x.1 : Prop`. -/
theorem d_p0 : SDerivable Th ctx (.app "conv" [p0, p0, tProp]) :=
  d_projP (i := 0) (by decide) (by decide) d_x Ctl.host_succ01 host_ble12 (d_walk0 (by decide))

/-- `x.2 : Prop`. -/
theorem d_p1 : SDerivable Th ctx (.app "conv" [p1, p1, tProp]) :=
  d_projP (i := 1) (by decide) (by decide) d_x host_succ12 host_ble22 (d_walk1 (by decide))

theorem d_pmk : SDerivable Th ctx (.app "conv" [tPmk, tPmk, tPmkTy]) :=
  cx_convConst store_heads (b := 0) (Or.inr (Or.inl rfl)) mem_safety (by decide) (by decide)
    (litsOkConv_of rfl rfl rfl)

/-- `P2.mk x.1 : Prop → P2`. -/
theorem d_app1 : SDerivable Th ctx
    (.app "conv" [.app "App" [tPmk, p0], .app "App" [tPmk, p0], tPmkTy1]) :=
  cx_app (Bb := tPmkTy1) (b := 1) (by decide) d_pmk d_p0 rfl
    (litsOkConv_of (by decide) (by decide) (by decide))

/-- `P2.mk x.1 x.2 : P2`. -/
theorem d_sP : SDerivable Th ctx (.app "conv" [sP, sP, tP]) :=
  cx_app (Bb := tP) (b := 1) (by decide) d_app1 d_p1 rfl
    (litsOkConv_of (by decide) (by decide) (by decide))

theorem h_len0 : SDerivable Th ctx (.app "list-len" [tNil, .code 0]) :=
  kit_to_ext store_heads d_listLenNil (by decide) (by decide)

/-- `(build-projs P2 x 2 2 nil)` (`bpj/end`). -/
theorem h_bpj2 : SDerivable Th ctx (.app "build-projs" [nP, fvX, .code 2, .code 2, tNil]) :=
  cx_step (mem_cx_lp (QuotCtl.mem_lpRules_of_part8a (i := 113) rfl)) (vs := [nP, fvX, .code 2])
    (bound := 1) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
    (litsOkConv_ne (by decide))

/-- `(build-projs P2 x 1 2 (cons x.2 nil))` (`bpj/s`). -/
theorem h_bpj1 : SDerivable Th ctx
    (.app "build-projs" [nP, fvX, .code 1, .code 2, .app "cons" [p1, tNil]]) :=
  cx_step (mem_cx_lp (QuotCtl.mem_lpRules_of_part8a (i := 114) rfl))
    (vs := [.code 1, .code 2, .code 2, nP, fvX, tNil]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (cx_host host_succ12 (litsOkConv_ne (by decide))))
      (prems_cons (.req h_bpj2) prems_nil)) rfl (litsOkConv_ne (by decide))

/-- `(build-projs P2 x 0 2 (cons x.1 (cons x.2 nil)))` (`bpj/s`). -/
theorem h_bpj0 : SDerivable Th ctx (.app "build-projs" [nP, fvX, .code 0, .code 2, fsP]) :=
  cx_step (mem_cx_lp (QuotCtl.mem_lpRules_of_part8a (i := 114) rfl))
    (vs := [.code 0, .code 2, .code 1, nP, fvX, .app "cons" [p1, tNil]]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (cx_host Ctl.host_succ01 (litsOkConv_ne (by decide))))
      (prems_cons (.req h_bpj1) prems_nil)) rfl (litsOkConv_ne (by decide))

/-- `(list-app nil fs fs)` (`lapp/nil`). -/
theorem h_app : SDerivable Th ctx (.app "list-app" [tNil, fsP, fsP]) :=
  cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 85) rfl)) (vs := [fsP]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))

/-- `(e-mk-apps P2.mk (cons x.1 (cons x.2 nil)) (P2.mk x.1 x.2))` (`mka/cons`, `mka/nil`). -/
theorem h_mk : SDerivable Th ctx (.app "e-mk-apps" [tPmk, fsP, sP]) := by
  have h2 : SDerivable Th ctx (.app "e-mk-apps" [sP, tNil, sP]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 57) rfl)) (vs := [sP]) (bound := 1) rfl rfl
      (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl (litsOkConv_ne (by decide))
  have h1 : SDerivable Th ctx
      (.app "e-mk-apps" [.app "App" [tPmk, p0], .app "cons" [p1, tNil], sP]) :=
    cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 58) rfl))
      (vs := [.app "App" [tPmk, p0], p1, tNil, sP]) (bound := 1) rfl rfl
      (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil) (prems_cons (.req h2) prems_nil)
      rfl (litsOkConv_ne (by decide))
  exact cx_step (mem_cx_lp (mem_lpRules_of_part9 (i := 58) rfl))
    (vs := [tPmk, p0, .app "cons" [p1, tNil], sP]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil) (prems_cons (.req h1) prems_nil)
    rfl (litsOkConv_ne (by decide))

/-- **Positive control, structure eta:** `x ≡ P2.mk x.1 x.2 : P2` for `x : P2` (`cv/structeta`). -/
theorem derive_eta : SDerivable Th ctx (.app "conv" [fvX, sP, tP]) :=
  cx_step (mem_cx_ext (by simp [convExtRules])) (r := cvStructEta)
    (vs := [nP, tNil, tSort1, .code 0, .code 0, .app "cons" [nP, tNil], nPmk, .app "ff" [],
      .app "ff" [], tNil, tPmkTy, .code 2, .app "ff" [], tP, tNil, tNil, fvX, fsP, fsP, sP])
    (bound := 1) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom .nil)))))))))
    (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inl rfl))) (litsOkConv_ne (by decide))))
      (prems_cons (.req (cx_store (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        (litsOkConv_ne (by decide))))
      (prems_cons (.req h_spineP) (prems_cons (.req h_len0) (prems_cons (.req h_bpj0)
      (prems_cons (.req h_app) (prems_cons (.req h_mk) (prems_cons (.req d_x)
      (prems_cons (.req d_sP) prems_nil)))))))))
    rfl (litsOkConv_of (by decide) (by decide) (by decide))

/-- The derivation means `structEta` in the control environment: `x ≡ P2.mk x.1 x.2 : P2`, with the
fields `0` and `1` of `x` (index `0`). -/
theorem eta_typed : TypedDefEq true .semEqZero env (fun _ => False) [] .safe [.cdecl pR] (.bvar 0)
    (.app (.app (.const kPmk []) (.proj kP 0 (.bvar 0))) (.proj kP 1 (.bvar 0))) pR := by
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hd⟩ := convExt_sound_monomorphic (eqs := fun _ => False)
    store_heads storeSim storeIndSim storeQuotSim env_mono convCtx derive_eta _ _ locals
  have e1 : trTm [0] 0 fvX = some (.bvar 0) := by simp [trTm, fvX, freshAtom] <;> rfl
  have e2 : trTm [0] 0 sP =
      some (.app (.app (.const kPmk []) (.proj kP 0 (.bvar 0))) (.proj kP 1 (.bvar 0))) := by
    simp [trTm, sP, p0, p1, tPmk, cT, nP, nmT, fvX, freshAtom, toKName?, toKLevelList?,
      toNat?, kP, kPmk, kN] <;> rfl
  have e3 : trTm [0] 0 tP = some pR := by
    simp [trTm, tP, cT, nmT, toKName?, toKLevelList?, pR, kP, kN]
  rw [e1] at ht; rw [e2] at hs; rw [e3] at hA
  cases ht; cases hs; cases hA
  exact hd

/-- The same judgment is the constructor's own form: the constructor applied to the parameters
(none) and to the projections `0` and `1` of `x`. -/
theorem eta_typed_form :
    RawExpr.mkAppList (.const kPmk [])
        ([] ++ (List.range 2).map (fun j => RawExpr.proj kP j (.bvar 0))) =
      .app (.app (.const kPmk []) (.proj kP 0 (.bvar 0))) (.proj kP 1 (.bvar 0)) := rfl

/-! #### Negative controls: no structure eta where the kernel refuses it -/

/-- **The record premise of `structEta`** in the control environment: an inductive record with one
constructor, no index and the recursive flag off. It holds for `P2` and fails for `B` (two
constructors), `Ix` (an index) and `R` (recursive), as the first premise of `cv/structeta` does
on their store entries below. -/
theorem structEta_records :
    env.lookup kP = some (.inductInfo kP [] (.sort (.succ .zero)) 0 0 0 [kP] [kPmk] false false
      false) ∧
    (∀ lps ty nP nN alls c isRefl u,
      env.lookup kB ≠ some (.inductInfo kB lps ty nP 0 nN alls [c] false isRefl u)) ∧
    (∀ lps ty nP nN alls c isRefl u,
      env.lookup kIx ≠ some (.inductInfo kIx lps ty nP 0 nN alls [c] false isRefl u)) ∧
    (∀ lps ty nP nN alls c isRefl u,
      env.lookup kR ≠ some (.inductInfo kR lps ty nP 0 nN alls [c] false isRefl u)) := by
  refine ⟨env_P, ?_, ?_, ?_⟩ <;> intro lps ty nP nN alls c isRefl u h
  · rw [env_B] at h; simp [bInfo] at h
  · rw [env_Ix] at h; simp [ixInfo] at h
  · rw [env_R] at h; simp [rInfo] at h

/-- **Negative control, structure eta: two constructors.** The store's entry for `B` lists the
constructors `B.t` and `B.f`, so no instance of `cv/structeta` at the type `B` has derivable
premises. -/
theorem etaTwoCtors_refused {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels 8 store) lpFamHead cvStructEta inst) {e s : TTerm}
    (hc : inst.concl = .app "conv" [e, s, cT "B"]) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable Th ctx p := by
  intro hp
  obtain ⟨I, us, psL, hdr, np, nn, alls, c, fl, fl', hT, hst⟩ :=
    structEta_entry store_heads convCtx.fam hi hp hc
  have hI : I = nB := mkTApps_const_inj (bs := []) hT
  subst hI
  simp [store, sigP, sigPmk, indP, ctorPmk, indB, indIx, indR, entryP, entryB, entryIx, entryR,
    nP, nB, nIx, nR, nmT, tFFF, tNil] at hst

/-- **Negative control, structure eta: an index.** The store's entry for `Ix : Prop → Type` has one
constructor and counts one index, so no instance of `cv/structeta` at a type `Ix a` has derivable
premises. -/
theorem etaIndexed_refused {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels 8 store) lpFamHead cvStructEta inst) {e s a : TTerm}
    (hc : inst.concl = .app "conv" [e, s, .app "App" [cT "Ix", a]]) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable Th ctx p := by
  intro hp
  obtain ⟨I, us, psL, hdr, np, nn, alls, c, fl, fl', hT, hst⟩ :=
    structEta_entry store_heads convCtx.fam hi hp hc
  have hI : I = nIx := mkTApps_const_inj (bs := [a]) hT
  subst hI
  simp [store, sigP, sigPmk, indP, ctorPmk, indB, indIx, indR, entryP, entryB, entryIx, entryR,
    nP, nB, nIx, nR, nmT, tFFF] at hst

/-- **Negative control, structure eta: recursion.** The store's entry for `R` has one constructor
and no index but carries the recursive flag (`R.mk` takes an `R`), so no instance of
`cv/structeta` at the type `R` has derivable premises. -/
theorem etaRecursive_refused {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels 8 store) lpFamHead cvStructEta inst) {e s : TTerm}
    (hc : inst.concl = .app "conv" [e, s, cT "R"]) :
    ¬ ∀ p ∈ inst.prems, SPremDerivable Th ctx p := by
  intro hp
  obtain ⟨I, us, psL, hdr, np, nn, alls, c, fl, fl', hT, hst⟩ :=
    structEta_entry store_heads convCtx.fam hi hp hc
  have hI : I = nR := mkTApps_const_inj (bs := []) hT
  subst hI
  simp [store, sigP, sigPmk, indP, ctorPmk, indB, indIx, indR, entryP, entryB, entryIx, entryR,
    nP, nB, nIx, nR, nmT, tFFF] at hst

end EtaCtl


/-! ## 10. Environment equations: a candidate gap

`TypedDefEq.extra` relates the closed sides of an equation of `eqs`, at an instance of its universe
parameters. lean4lean states Lean's iota rules and structure eta as such closed equations: a
λ-telescope over a recursor's parameters, motives, minor premises and fields, applying the
recursor to a constructor application, beside its reduct and its type. The kernel's store keeps,
for each recursor rule, only the constructor, its number of fields and the closed right side
(`rec-rule c nf rhs` in an `env-rec` entry); no table holds the left sides or the types of the
equations, so no rule over the store states the conversions of `extra`. Structure eta could not go
through `extra` at all: the kernel states it with projections, while every equation of `eqs`
erases to lean4lean, which has none (`envSim_eqs_noProj`). It is therefore the constructor
`structEta` of the typed specification, transcribed by `cv/structeta`. -/

/-- lean4lean's erasure has no projections. -/
theorem noProj_of_rawToVExpr {ps : List KName} :
    ∀ {e : RawExpr} {v : Lean4Lean.VExpr}, rawToVExpr ps e = some v → noProj e = true
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .fvar _, _, _ => rfl
  | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .letE .., _, h | .proj .., _, h => by simp [rawToVExpr] at h
  | .app f a, _, h => by
      simp only [rawToVExpr] at h
      cases hf : rawToVExpr ps f with
      | none => simp [hf] at h
      | some _ =>
        cases ha : rawToVExpr ps a with
        | none => simp [hf, ha] at h
        | some _ => simp [noProj, noProj_of_rawToVExpr hf, noProj_of_rawToVExpr ha]
  | .lam _ t b _, _, h => by
      simp only [rawToVExpr] at h
      cases ht : rawToVExpr ps t with
      | none => simp [ht] at h
      | some _ =>
        cases hb : rawToVExpr ps b with
        | none => simp [ht, hb] at h
        | some _ => simp [noProj, noProj_of_rawToVExpr ht, noProj_of_rawToVExpr hb]
  | .forallE _ t b _, _, h => by
      simp only [rawToVExpr] at h
      cases ht : rawToVExpr ps t with
      | none => simp [ht] at h
      | some _ =>
        cases hb : rawToVExpr ps b with
        | none => simp [ht, hb] at h
        | some _ => simp [noProj, noProj_of_rawToVExpr ht, noProj_of_rawToVExpr hb]

/-- **The witness for structure eta.** Under the environment simulation, every equation of `eqs`
is projection-free; the kernel's structure eta, `e ≡ S.mk e.1 … e.n`, is not one of them. -/
theorem envSim_eqs_noProj {E : RawEnv} {eqs : RawDefEq → Prop} {safety : Safety}
    {venv : Lean4Lean.VEnv} (h : EnvSim E eqs safety venv) {df : RawDefEq} (hdf : eqs df) :
    noProj df.lhs = true ∧ noProj df.rhs = true ∧ noProj df.type = true := by
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := h.extra_sim hdf
  exact ⟨noProj_of_rawToVExpr h1, noProj_of_rawToVExpr h2, noProj_of_rawToVExpr h3⟩

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConvExt
