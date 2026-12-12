module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPure
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec
public import Lean4Lean.Theory.Typing.Strong
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader

/-!
# The Typed Conversion Rules of `LeanKernel.tcalc` §4g: Soundness for `TypedDefEq` and lean4lean

The draft section 4g of `LeanKernel.tcalc` states the declarative typed conversion
`(conv t s A)` as fifteen paper rules (Carneiro's typed definitional equality plus Lean's `let`
extensions). This module embeds that text verbatim, decodes it with the kernel's own reader
(`RuleFileReader.decodePaperRule`), and proves its derivations sound.

* **Embedding.** `convKernelText` decodes to exactly `convRules` (build-time `#guard`). The
  conversion theory is the kernel's rule list extended by `convRules`, and every judgment that is
  not a conversion has the same derivations as in `LeanKernelRules.LeanTheory`
  (`conv_conservative`), so every helper premise is read through its proved meaning in
  `LeanKernelExpr`, `LeanKernelLevels`, `LeanKernelLists`, `LeanKernelFold` and `LeanKernelPure`.
* **Reading kernel terms.** `trTm ns d` reads a locally nameless kernel term below `d` binders,
  over the eigenvariables `ns` of the local context, as a de Bruijn `RawExpr`; opening a binder by
  a fresh eigenvariable reads as the body below one binder (`trTm_open_iff`), and opening by a
  term instantiates (`trTm_subst`).
* **Scope of the level helpers.** `lvl-norm`, `lvl-subst`, `lvls-subst` and `inst-lvls` never
  introduce a universe parameter (`lvl_norm_scope`, `inst_lvls_tr`); `inst-lvls` instantiates up
  to level equivalence (`RawAlphaEq`) of the plain instantiation `substLevelsRaw`, and is the
  identity without parameters (`inst_lvls_nil`).
* **Soundness for any judgment with the transcribed laws** (`ConvLaws`, `conv_sound_laws`).
* **`TypedDefEq`.** `conv_sound`, `convRules_sound`, `convCoreRules_sound`: every derived
  conversion means `TypedDefEq`, given `PolyInstConv`: `inst-lvls` instantiates with normalized
  levels where `TypedDefEq` instantiates plainly, so a universe-polymorphic constant's normalized
  instantiation must convert with the plain one. Monomorphic environments need nothing
  (`convRules_sound_monomorphic`); `convCoreRules_toLean4Lean` composes with
  `TypedDefEq.toLean4Lean`.
* **lean4lean.** `ConvLaws.ofLean4Lean`, `convCoreRules_sound_lean4lean`: without `let`
  reduction, every derived conversion is `Lean4Lean.VEnv.IsDefEq` of the erased terms in every
  well-formed (`Ordered`) environment simulating the environment and every well-formed context,
  with no assumption on instantiation (`VEnv.IsDefEq.eqUpToLevels` discharges it).
* **Controls.** Positive and negative translation examples, `no_conv_without_4g`, and a concrete
  derivation (`derive_conv_prop`) carried through soundness (`conv_prop_typedDefEq`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConv

open TCalcSpec TCalcSpec.Text TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel TCalcSpec.LeanKernel.Spec
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct

/-! ## 1. The §4g text and its decoded rules -/

/-- Section 4g of `LeanKernel.tcalc`, verbatim (not yet installed in the kernel file). -/
def convKernelText : String :=
";; 4g. Declarative typed conversion (Carneiro's thirteen rules + Lean's extensions).
;;     (conv t s A): t and s are convertible at the formed type A in the current scope.
;;     Formation is its diagonal: e is formed at A exactly when (conv e e A).
(infer cv/var    (var-type $x $A) --- (conv $x $x $A))
(infer cv/symm   (conv $t $s $A) --- (conv $s $t $A))
(infer cv/trans  (conv $t $m $A) (conv $m $s $A) --- (conv $t $s $A))
(infer cv/sort   (lvl-ok $u) (lvl-ok $v) (lvl-eq $u $v)
                 --- (conv (Sort $u) (Sort $v) (Sort (l-succ $u))))
(infer cv/const  (const-sig $c (sig $ps $T $csaf)) (cur-safety unit $saf) (safety-ok $csaf $saf)
                 (same-len $us $ps tt) (lvls-ok $us) (lvls-ok $vs) (lvls-eq $us $vs)
                 (inst-lvls $ps $us $T $T')
                 --- (conv (Const $c $us) (Const $c $vs) $T'))
(infer cv/app    (conv $f $g (Pi $A (x. ($B x)))) (conv $a $b $A)
                 --- (conv (App $f $a) (App $g $b) ($B $a)))
(infer cv/lam    (conv $A $A' (Sort $u))
                 (fresh $x (with (Local $x (cdecl $A)) (conv ($b $x) ($b' $x) ($B $x))))
                 --- (conv (Lam $A (x. ($b x))) (Lam $A' (x. ($b' x))) (Pi $A (x. ($B x)))))
(infer cv/pi     (conv $A $A' (Sort $u))
                 (fresh $x (with (Local $x (cdecl $A)) (conv ($B $x) ($B' $x) (Sort $v))))
                 (lvl-norm (l-imax $u $v) $w)
                 --- (conv (Pi $A (x. ($B x))) (Pi $A' (x. ($B' x))) (Sort $w)))
(infer cv/retype (conv $A $B (Sort $u)) (conv $t $s $A) --- (conv $t $s $B))
(infer cv/beta   (fresh $x (with (Local $x (cdecl $A)) (conv ($b $x) ($b $x) ($B $x))))
                 (conv $a $a $A)
                 --- (conv (App (Lam $A (x. ($b x))) $a) ($b $a) ($B $a)))
(infer cv/eta    (conv $f $f (Pi $A (x. ($B x))))
                 --- (conv (Lam $A (x. (App $f x))) $f (Pi $A (x. ($B x)))))
(infer cv/irrel  (conv $P $P (Sort l-zero)) (conv $h $h $P) (conv $h' $h' $P)
                 --- (conv $h $h' $P))
(infer cv/delta  (env-def $c (def-info $ps $val $_)) (const-sig $c (sig $ps $T $csaf))
                 (cur-safety unit $saf) (safety-ok $csaf $saf) (same-len $us $ps tt) (lvls-ok $us)
                 (inst-lvls $ps $us $val $val') (inst-lvls $ps $us $T $T')
                 --- (conv (Const $c $us) $val' $T'))
;; Lean's extensions: lean4lean's `extra` slot, each a typed law with formation premises.
(infer cv/zeta   (conv $A $A (Sort $u)) (conv $v $v $A)
                 (fresh $x (with (Local $x (ldecl $A $v)) (conv ($b $x) ($b $x) ($B $x))))
                 --- (conv (Let $A $v (x. ($b x))) ($b $v) ($B $v)))
(infer cv/zvar   (local-decl $x (ldecl $A $v)) --- (conv $x $v $A))
"

def cvVar : PaperRule :=
  { kind := .infer, name := "cv/var", localNames := ["$x", "$A"],
    prems := [.atom "var-type" [(.loc 0), (.loc 1)]],
    concls := [(.app "conv" [(.loc 0), (.loc 0), (.loc 1)])] }

def cvSymm : PaperRule :=
  { kind := .infer, name := "cv/symm", localNames := ["$t", "$s", "$A"],
    prems := [.atom "conv" [(.loc 0), (.loc 1), (.loc 2)]],
    concls := [(.app "conv" [(.loc 1), (.loc 0), (.loc 2)])] }

def cvTrans : PaperRule :=
  { kind := .infer, name := "cv/trans", localNames := ["$t", "$m", "$A", "$s"],
    prems := [.atom "conv" [(.loc 0), (.loc 1), (.loc 2)],
      .atom "conv" [(.loc 1), (.loc 3), (.loc 2)]],
    concls := [(.app "conv" [(.loc 0), (.loc 3), (.loc 2)])] }

def cvSort : PaperRule :=
  { kind := .infer, name := "cv/sort", localNames := ["$u", "$v"],
    prems := [.atom "lvl-ok" [(.loc 0)], .atom "lvl-ok" [(.loc 1)],
      .atom "lvl-eq" [(.loc 0), (.loc 1)]],
    concls := [(.app "conv" [(.app "Sort" [(.loc 0)]), (.app "Sort" [(.loc 1)]),
      (.app "Sort" [(.app "l-succ" [(.loc 0)])])])] }

def cvConst : PaperRule :=
  { kind := .infer, name := "cv/const",
    localNames := ["$c", "$ps", "$T", "$csaf", "$saf", "$us", "$vs", "$T'"],
    prems := [.atom "const-sig" [(.loc 0), (.app "sig" [(.loc 1), (.loc 2), (.loc 3)])],
      .atom "cur-safety" [(.app "unit" []), (.loc 4)], .atom "safety-ok" [(.loc 3), (.loc 4)],
      .atom "same-len" [(.loc 5), (.loc 1), (.app "tt" [])], .atom "lvls-ok" [(.loc 5)],
      .atom "lvls-ok" [(.loc 6)], .atom "lvls-eq" [(.loc 5), (.loc 6)],
      .atom "inst-lvls" [(.loc 1), (.loc 5), (.loc 2), (.loc 7)]],
    concls := [(.app "conv" [(.app "Const" [(.loc 0), (.loc 5)]),
      (.app "Const" [(.loc 0), (.loc 6)]), (.loc 7)])] }

def cvApp : PaperRule :=
  { kind := .infer, name := "cv/app", localNames := ["$f", "$g", "$A", "$B", "$a", "$b"],
    prems := [.atom "conv" [(.loc 0), (.loc 1),
        (.app "Pi" [(.loc 2), (.lam (.app "@apply" [(.loc 3), (.bvar 0)]))])],
      .atom "conv" [(.loc 4), (.loc 5), (.loc 2)]],
    concls := [(.app "conv" [(.app "App" [(.loc 0), (.loc 4)]), (.app "App" [(.loc 1), (.loc 5)]),
      (.app "@apply" [(.loc 3), (.loc 4)])])] }

def cvLam : PaperRule :=
  { kind := .infer, name := "cv/lam", localNames := ["$A", "$A'", "$u", "", "$b", "$b'", "$B"],
    prems := [.atom "conv" [(.loc 0), (.loc 1), (.app "Sort" [(.loc 2)])],
      .fresh 3 [.withAssump "Local" [(.loc 3), (.app "cdecl" [(.loc 0)])]
        [.atom "conv" [(.app "@apply" [(.loc 4), (.loc 3)]), (.app "@apply" [(.loc 5), (.loc 3)]),
          (.app "@apply" [(.loc 6), (.loc 3)])]]]],
    concls := [(.app "conv" [(.app "Lam" [(.loc 0), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))]),
      (.app "Lam" [(.loc 1), (.lam (.app "@apply" [(.loc 5), (.bvar 0)]))]),
      (.app "Pi" [(.loc 0), (.lam (.app "@apply" [(.loc 6), (.bvar 0)]))])])] }

def cvPi : PaperRule :=
  { kind := .infer, name := "cv/pi", localNames := ["$A", "$A'", "$u", "", "$B", "$B'", "$v", "$w"],
    prems := [.atom "conv" [(.loc 0), (.loc 1), (.app "Sort" [(.loc 2)])],
      .fresh 3 [.withAssump "Local" [(.loc 3), (.app "cdecl" [(.loc 0)])]
        [.atom "conv" [(.app "@apply" [(.loc 4), (.loc 3)]), (.app "@apply" [(.loc 5), (.loc 3)]),
          (.app "Sort" [(.loc 6)])]]],
      .atom "lvl-norm" [(.app "l-imax" [(.loc 2), (.loc 6)]), (.loc 7)]],
    concls := [(.app "conv" [(.app "Pi" [(.loc 0), (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))]),
      (.app "Pi" [(.loc 1), (.lam (.app "@apply" [(.loc 5), (.bvar 0)]))]),
      (.app "Sort" [(.loc 7)])])] }

def cvRetype : PaperRule :=
  { kind := .infer, name := "cv/retype", localNames := ["$A", "$B", "$u", "$t", "$s"],
    prems := [.atom "conv" [(.loc 0), (.loc 1), (.app "Sort" [(.loc 2)])],
      .atom "conv" [(.loc 3), (.loc 4), (.loc 0)]],
    concls := [(.app "conv" [(.loc 3), (.loc 4), (.loc 1)])] }

def cvBeta : PaperRule :=
  { kind := .infer, name := "cv/beta", localNames := ["", "$A", "$b", "$B", "$a"],
    prems := [.fresh 0 [.withAssump "Local" [(.loc 0), (.app "cdecl" [(.loc 1)])]
        [.atom "conv" [(.app "@apply" [(.loc 2), (.loc 0)]), (.app "@apply" [(.loc 2), (.loc 0)]),
          (.app "@apply" [(.loc 3), (.loc 0)])]]],
      .atom "conv" [(.loc 4), (.loc 4), (.loc 1)]],
    concls := [(.app "conv" [(.app "App" [(.app "Lam" [(.loc 1),
        (.lam (.app "@apply" [(.loc 2), (.bvar 0)]))]), (.loc 4)]),
      (.app "@apply" [(.loc 2), (.loc 4)]), (.app "@apply" [(.loc 3), (.loc 4)])])] }

def cvEta : PaperRule :=
  { kind := .infer, name := "cv/eta", localNames := ["$f", "$A", "$B"],
    prems := [.atom "conv" [(.loc 0), (.loc 0),
      (.app "Pi" [(.loc 1), (.lam (.app "@apply" [(.loc 2), (.bvar 0)]))])]],
    concls := [(.app "conv" [(.app "Lam" [(.loc 1), (.lam (.app "App" [(.loc 0), (.bvar 0)]))]),
      (.loc 0), (.app "Pi" [(.loc 1), (.lam (.app "@apply" [(.loc 2), (.bvar 0)]))])])] }

def cvIrrel : PaperRule :=
  { kind := .infer, name := "cv/irrel", localNames := ["$P", "$h", "$h'"],
    prems := [.atom "conv" [(.loc 0), (.loc 0), (.app "Sort" [(.app "l-zero" [])])],
      .atom "conv" [(.loc 1), (.loc 1), (.loc 0)], .atom "conv" [(.loc 2), (.loc 2), (.loc 0)]],
    concls := [(.app "conv" [(.loc 1), (.loc 2), (.loc 0)])] }

def cvDelta : PaperRule :=
  { kind := .infer, name := "cv/delta",
    localNames := ["$c", "$ps", "$val", "$_", "$T", "$csaf", "$saf", "$us", "$val'", "$T'"],
    prems := [.atom "env-def" [(.loc 0), (.app "def-info" [(.loc 1), (.loc 2), (.loc 3)])],
      .atom "const-sig" [(.loc 0), (.app "sig" [(.loc 1), (.loc 4), (.loc 5)])],
      .atom "cur-safety" [(.app "unit" []), (.loc 6)], .atom "safety-ok" [(.loc 5), (.loc 6)],
      .atom "same-len" [(.loc 7), (.loc 1), (.app "tt" [])], .atom "lvls-ok" [(.loc 7)],
      .atom "inst-lvls" [(.loc 1), (.loc 7), (.loc 2), (.loc 8)],
      .atom "inst-lvls" [(.loc 1), (.loc 7), (.loc 4), (.loc 9)]],
    concls := [(.app "conv" [(.app "Const" [(.loc 0), (.loc 7)]), (.loc 8), (.loc 9)])] }

def cvZeta : PaperRule :=
  { kind := .infer, name := "cv/zeta", localNames := ["$A", "$u", "$v", "", "$b", "$B"],
    prems := [.atom "conv" [(.loc 0), (.loc 0), (.app "Sort" [(.loc 1)])],
      .atom "conv" [(.loc 2), (.loc 2), (.loc 0)],
      .fresh 3 [.withAssump "Local" [(.loc 3), (.app "ldecl" [(.loc 0), (.loc 2)])]
        [.atom "conv" [(.app "@apply" [(.loc 4), (.loc 3)]), (.app "@apply" [(.loc 4), (.loc 3)]),
          (.app "@apply" [(.loc 5), (.loc 3)])]]]],
    concls := [(.app "conv" [(.app "Let" [(.loc 0), (.loc 2),
        (.lam (.app "@apply" [(.loc 4), (.bvar 0)]))]),
      (.app "@apply" [(.loc 4), (.loc 2)]), (.app "@apply" [(.loc 5), (.loc 2)])])] }

def cvZvar : PaperRule :=
  { kind := .infer, name := "cv/zvar", localNames := ["$x", "$A", "$v"],
    prems := [.atom "local-decl" [(.loc 0), (.app "ldecl" [(.loc 1), (.loc 2)])]],
    concls := [(.app "conv" [(.loc 0), (.loc 2), (.loc 1)])] }

/-- The fifteen decoded rules of §4g, in the order of the text. -/
def convRules : List PaperRule :=
  [cvVar, cvSymm, cvTrans, cvSort, cvConst, cvApp, cvLam, cvPi, cvRetype, cvBeta, cvEta,
   cvIrrel, cvDelta, cvZeta, cvZvar]

/-- The rules of §4g without `let` reduction: the fragment whose judgments are lean4lean's. -/
def convCoreRules : List PaperRule :=
  [cvVar, cvSymm, cvTrans, cvSort, cvConst, cvApp, cvLam, cvPi, cvRetype, cvBeta, cvEta,
   cvIrrel, cvDelta, cvZvar]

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

-- Build-time check (evaluation): the kernel's reader decodes the embedded text to `convRules`.
#guard match readFile convKernelText with
  | .ok es =>
      match decodeRules (.spine "cons" "nil") es with
      | some rs => es.length == 15 && rs.length == 15 && ruleListBeq rs convRules
      | none => false
  | .error _ => false

/-- Kernel-checked counts of the embedded rules. -/
theorem convRules_counts :
    convRules.length = 15 ∧ convCoreRules.length = 14 ∧
    (convRules.filter (·.kind == .infer)).length = 15 := by
  decide

/-! ## 2. The conversion theory and its conservativity over the kernel -/

/-- The kernel's paper theory with the conversion rules `rs` added: the semantics of
`LeanKernel.tcalc` once §4g (or a sublist of it) is installed. -/
abbrev ConvTheory (maxNat : Nat) (store : TTerm → Prop) (rs : List PaperRule) :=
  PaperTheory (withNatHostRels maxNat store) lpFamHead (lpRules ++ rs)

mutual
/-- No atom of the premise has the judgment head `h`. -/
def premAvoids (h : String) : PaperPrem → Bool
  | .atom p _ => p != h
  | .equal .. | .neq .. | .absent _ | .empty _ => true
  | .fresh _ body => premsAvoid h body
  | .each _ _ _ body => premAvoids h body
  | .withAssump _ _ body => premsAvoid h body
  | .reset _ body => premsAvoid h body

/-- No atom of the premises has the judgment head `h`. -/
def premsAvoid (h : String) : List PaperPrem → Bool
  | [] => true
  | p :: ps => premAvoids h p && premsAvoid h ps
end

/-- Every judgment a scoped premise asks for avoids the head `h` (cofinitely under `all`). -/
def LeavesAvoid (h : String) : ScopedPrem String TTerm → Prop
  | .req j => ∀ args, j ≠ .app h args
  | .withAssump _ _ p => LeavesAvoid h p
  | .reset _ p => LeavesAvoid h p
  | .empty _ => True
  | .all p => ∃ L : List Nat, ∀ x, x ∉ L → LeavesAvoid h (p x)

mutual
theorem premInst_leaves {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool}
    {h : String} :
    ∀ {bound : Nat} {τ : HOSolution} {p : PaperPrem} {ips : List (ScopedPrem String TTerm)},
      PremInst st fh wild bound τ p ips → premAvoids h p = true → ∀ q ∈ ips, LeavesAvoid h q
  | _, _, _, _, .atom, hp, q, hq => by
      simp only [List.mem_singleton] at hq; subst hq
      simp only [premAvoids, bne_iff_ne, ne_eq] at hp
      intro args heq
      exact hp (Term.app.inj heq).1
  | _, _, _, _, .equal _, _, _, hq => (List.not_mem_nil hq).elim
  | _, _, _, _, .neq _, _, _, hq => (List.not_mem_nil hq).elim
  | _, _, _, _, .absent _, _, _, hq => (List.not_mem_nil hq).elim
  | bound, _, _, _, .fresh (children := children) opened, hp, q, hq => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      refine ⟨List.range bound, fun k hk => ?_⟩
      have hbk : bound ≤ k := Nat.le_of_not_lt fun hlt => hk (List.mem_range.mpr hlt)
      exact premListInst_leaves (opened k hbk) hp _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  | _, _, _, _, .each _ heach, hp, q, hq => eachPremInst_leaves heach hp q hq
  | _, _, _, _, .withAssump hbody, hp, q, hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact premListInst_leaves hbody hp q' hq'
  | _, _, _, _, .reset hbody, hp, q, hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact premListInst_leaves hbody hp q' hq'
  | _, _, _, _, .empty, _, q, hq => by
      simp only [List.mem_singleton] at hq; subst hq; trivial

theorem eachPremInst_leaves {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool}
    {h : String} :
    ∀ {bound : Nat} {τ : HOSolution} {e : Nat} {body : PaperPrem} {ms : List TTerm}
      {ips : List (ScopedPrem String TTerm)},
      EachPremInst st fh wild bound τ e body ms ips → premAvoids h body = true →
        ∀ q ∈ ips, LeavesAvoid h q
  | _, _, _, _, _, _, .nil, _, _, hq => (List.not_mem_nil hq).elim
  | _, _, _, _, _, _, .cons hm hms, hb, q, hq => by
      rcases List.mem_append.mp hq with h1 | h2
      · exact premInst_leaves hm hb q h1
      · exact eachPremInst_leaves hms hb q h2

theorem premListInst_leaves {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool}
    {h : String} :
    ∀ {bound : Nat} {τ : HOSolution} {ps : List PaperPrem} {ips : List (ScopedPrem String TTerm)},
      PremListInst st fh wild bound τ ps ips → premsAvoid h ps = true → ∀ q ∈ ips, LeavesAvoid h q
  | _, _, _, _, .nil, _, _, hq => (List.not_mem_nil hq).elim
  | _, _, _, _, .cons hp hps, hall, q, hq => by
      simp only [premsAvoid, Bool.and_eq_true] at hall
      rcases List.mem_append.mp hq with h1 | h2
      · exact premInst_leaves hp hall.1 q h1
      · exact premListInst_leaves hps hall.2 q h2
end

theorem sprem_of_holds {R : ScopedInst String TTerm → Prop} {M : TCtx → TTerm → Prop}
    {h : String} (hM : ∀ Γ j, M Γ j → (∀ args, j ≠ .app h args) → SDerivable R Γ j) :
    ∀ {Γ : TCtx} {p : ScopedPrem String TTerm},
      PremHoldsCtx M Γ p → LeavesAvoid h p → SPremDerivable R Γ p
  | _, .req _, hm, ha => .req (hM _ _ hm ha)
  | _, .withAssump _ _ _, hm, ha => .withAssump (sprem_of_holds hM hm ha)
  | _, .reset _ _, hm, ha => .reset (sprem_of_holds hM hm ha)
  | _, .empty _, hm, _ => .empty hm
  | _, .all _, ⟨L₁, hm⟩, ⟨L₂, ha⟩ =>
      .all (L₁ ++ L₂) fun x hx =>
        sprem_of_holds hM (hm x fun h₁ => hx (List.mem_append_left _ h₁))
          (ha x fun h₂ => hx (List.mem_append_right _ h₂))

private theorem lpRules_avoid_conv : lpRules.all (fun r => premsAvoid "conv" r.prems) = true := by
  simp only [lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem lpRules_no_conv_concl : noInferHeadIn ["conv"] lpRules = true :=
  noInferHeadIn_lpRules (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A rule list all of whose rules conclude a conversion. -/
def ConcludesConv (rs : List PaperRule) : Prop :=
  ∀ r ∈ rs, ∃ args, r.concls = [.app "conv" args]

theorem convRules_concludeConv : ConcludesConv convRules := by
  intro r hr
  simp only [convRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> exact ⟨_, rfl⟩

theorem ConcludesConv.sublist {rs rs' : List PaperRule} (h : ConcludesConv rs')
    (hsub : ∀ r ∈ rs, r ∈ rs') : ConcludesConv rs :=
  fun r hr => h r (hsub r hr)

/-- **Conservativity.** Adding conversion rules derives no new judgment other than conversions:
every derivation of a non-conversion judgment is a derivation in the kernel's own theory. -/
theorem conv_conservative {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule}
    (hrs : ConcludesConv rs) {Γ : TCtx} {j : TTerm}
    (hd : SDerivable (ConvTheory maxNat store rs) Γ j) (hj : ∀ args, j ≠ .app "conv" args) :
    SDerivable (LeanTheory maxNat store) Γ j := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    (∀ args, j ≠ .app "conv" args) → SDerivable (LeanTheory maxNat store) Γ j
  have hall : M Γ j := sderivable_ind_ctx (M := M)
    (fun _ _ _ hm _ => .assumption hm)
    (fun Γ' inst hr _ hhold hconc => by
      cases hr with
      | storeFact hs => exact .rule (.storeFact hs) (fun _ hp => (List.not_mem_nil hp).elim)
      | inferRule hmem hi =>
          rcases List.mem_append.mp hmem with hlp | hcv
          · refine .rule (.inferRule hlp hi) fun p hp => ?_
            obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi
            have hav : premsAvoid "conv" _ = true := List.all_eq_true.mp lpRules_avoid_conv _ hlp
            exact sprem_of_holds (M := M) (fun _ _ hm ha => hm ha) (hhold p hp)
              (premListInst_leaves hpi hav p hp)
          · exfalso
            obtain ⟨args, hargs⟩ := hrs _ hcv
            obtain ⟨c, τ, _, _, hcs, _, _, hce⟩ := hi
            rw [hargs] at hcs; cases hcs
            exact hconc (args.map (hoSW τ 0))
              (by rw [hce]; simp [hoSW, hoSWAppFrom, HigherOrder.hoSWList_eq_map]))
    hd
  exact hall hj

/-- The rule that concludes a derived conversion is one of the conversion rules. -/
theorem conv_rule_of_concl {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule}
    (hS : StoreHeadsOnly store) {inst : ScopedInst String TTerm}
    (hr : ConvTheory maxNat store rs inst) {args : List TTerm}
    (hc : inst.concl = .app "conv" args) :
    ∃ r ∈ rs, InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hc; rw [hc] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS (by decide) h).elim
      · exact (not_natHostRel_of_head (by decide) h).elim
  | inferRule hmem hi =>
      rcases List.mem_append.mp hmem with hlp | hcv
      · exact (inferInst_not_head_of_list lpRules_no_conv_concl hlp hi List.mem_cons_self hc).elim
      · exact ⟨_, hcv, hi⟩

/-! ## 3. Kernel terms as de Bruijn `RawExpr`s

The kernel's terms are locally nameless: bound variables are indices under `.lam`, and a binder is
opened by the eigenvariable `freshAtom k` that a `fresh` premise mints. `trTm ns d` reads such a
term below `d` binders as a `RawExpr`: an index below `d` stays, and the eigenvariable at position
`i` of `ns` (innermost first) becomes the index `d + i`. -/

open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLevels
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelFold
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelExpr
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPure
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec

/-- A kernel term below `d` binders, read as a de Bruijn `RawExpr` over the eigenvariables `ns`. -/
def trTm (ns : List Nat) (d : Nat) : TTerm → Option RawExpr
  | .bvar i => if i < d then some (.bvar i) else none
  | .app "fv" [.app "lv" [.name k]] => (ns.idxOf? k).map fun i => .bvar (d + i)
  | .app "Sort" [u] => (toKLevel? u).map .sort
  | .app "Const" [c, us] => do pure (.const (← toKName? c) (← toKLevelList? us))
  | .app "App" [f, a] => do pure (.app (← trTm ns d f) (← trTm ns d a))
  | .app "Lam" [A, .lam b] => do pure (.lam an (← trTm ns d A) (← trTm ns (d + 1) b) biD)
  | .app "Pi" [A, .lam b] => do pure (.forallE an (← trTm ns d A) (← trTm ns (d + 1) b) biD)
  | .app "Let" [A, v, .lam b] =>
      do pure (.letE an (← trTm ns d A) (← trTm ns d v) (← trTm ns (d + 1) b) false)
  | .app "NatLit" [n] => (toNat? n).map .natLit
  | .app "StrLit" [cs] => (toCharList? cs).map fun l => .strLit (String.ofList l)
  | .app "Proj" [I, i, s] => do pure (.proj (← toKName? I) (← toNat? i) (← trTm ns d s))
  | _ => none

theorem trTm_freshAtom (ns : List Nat) (d k : Nat) :
    trTm ns d (freshAtom k) = (ns.idxOf? k).map fun i => .bvar (d + i) := by
  simp [freshAtom, trTm]

theorem trTm_none_of {ns : List Nat} {d : Nat} {t : TTerm}
    (h1 : ∀ i, t = .bvar i → False)
    (h2 : ∀ k, t = .app "fv" [.app "lv" [.name k]] → False)
    (h3 : ∀ u, t = .app "Sort" [u] → False)
    (h4 : ∀ c us, t = .app "Const" [c, us] → False)
    (h5 : ∀ f a, t = .app "App" [f, a] → False)
    (h6 : ∀ A b, t = .app "Lam" [A, .lam b] → False)
    (h7 : ∀ A b, t = .app "Pi" [A, .lam b] → False)
    (h8 : ∀ A v b, t = .app "Let" [A, v, .lam b] → False)
    (h9 : ∀ n, t = .app "NatLit" [n] → False)
    (h10 : ∀ cs, t = .app "StrLit" [cs] → False)
    (h11 : ∀ I i s, t = .app "Proj" [I, i, s] → False) :
    trTm ns d t = none := by
  unfold trTm
  split <;> first | rfl | simp_all

/-! ### Data terms: levels, names, numbers and strings carry no index and no eigenvariable -/

/-- A term with no index pointing outside it and no generative name. -/
def DataTm (t : TTerm) : Prop := hoClosedAt 0 t = true ∧ namesOf t = []

theorem dataTm_list : ∀ {args : List TTerm}, (∀ a ∈ args, DataTm a) →
    hoClosedAtList 0 args = true ∧ namesOfList args = []
  | [], _ => ⟨rfl, rfl⟩
  | a :: as, h => by
      have ha := h a List.mem_cons_self
      have hs := dataTm_list (args := as) (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [hoClosedAtList, namesOfList, ha.1, hs.1, ha.2, hs.2, Bool.and_self,
        List.append_nil, and_self]

theorem dataTm_app {f : String} {args : List TTerm} (h : ∀ a ∈ args, DataTm a) :
    DataTm (.app f args) := by
  have := dataTm_list h
  exact ⟨by simp only [hoClosedAt, this.1], by simp only [namesOf, this.2]⟩

theorem dataTm_mkKName : ∀ n : KName, DataTm (mkKName n)
  | .anonymous => dataTm_app (by simp)
  | .str p s => dataTm_app (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact dataTm_mkKName p
      · exact ⟨rfl, rfl⟩)
  | .num p k => dataTm_app (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact dataTm_mkKName p
      · exact ⟨rfl, rfl⟩)

theorem dataTm_mkKLevel : ∀ l : KLevel, DataTm (mkKLevel l)
  | .zero => dataTm_app (by simp)
  | .succ u => dataTm_app (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; exact dataTm_mkKLevel u)
  | .max u v => dataTm_app (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact dataTm_mkKLevel u
      · exact dataTm_mkKLevel v)
  | .imax u v => dataTm_app (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact dataTm_mkKLevel u
      · exact dataTm_mkKLevel v)
  | .param p => dataTm_app (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; exact dataTm_mkKName p)

theorem dataTm_of_toKName? {t : TTerm} {n : KName} (h : toKName? t = some n) : DataTm t :=
  mkKName_of_toKName? h ▸ dataTm_mkKName n

theorem dataTm_of_toKLevel? {t : TTerm} {l : KLevel} (h : toKLevel? t = some l) : DataTm t :=
  mkKLevel_of_toKLevel? h ▸ dataTm_mkKLevel l

theorem dataTm_of_toKLevelList? {t : TTerm} {ls : List KLevel}
    (h : toKLevelList? t = some ls) : DataTm t := by
  induction t using toKLevelList?.induct generalizing ls with
  | case1 => exact ⟨rfl, rfl⟩
  | case2 x xs l ls' hxs hx ih =>
      refine dataTm_app ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact dataTm_of_toKLevel? hx
      · exact ih hxs
  | case3 x xs hno _ =>
      exfalso; revert h
      simp only [toKLevelList?]
      intro h; cases h
  | case4 t h1 h2 =>
      exfalso; revert h
      unfold toKLevelList?
      split <;> simp_all

theorem dataTm_of_toNat? {t : TTerm} {n : Nat} (h : toNat? t = some n) : DataTm t := by
  rw [code_of_toNat? h]; exact ⟨rfl, rfl⟩

theorem dataTm_of_toCharList? {t : TTerm} {cs : List Char}
    (h : toCharList? t = some cs) : DataTm t := by
  induction t using toCharList?.induct generalizing cs with
  | case1 => exact ⟨rfl, rfl⟩
  | case2 c rest hc u hval ih =>
      simp only [toCharList?, hc, ↓reduceIte] at h
      split at h
      case isFalse hn => exact absurd hval hn
      obtain ⟨cs', hr, _⟩ := Option.map_eq_some_iff.mp h
      refine dataTm_app ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ih hr
  | case3 c rest hc u hval =>
      simp only [toCharList?, hc, ↓reduceIte] at h
      split at h
      · next hp => exact absurd hp hval
      · cases h
  | case4 c rest hc => simp [toCharList?, hc] at h
  | case5 t h1 h2 =>
      exfalso; revert h
      unfold toCharList?
      split <;> simp_all

mutual
theorem locallyClosed_eq_hoClosedAt : ∀ (d : Nat) (t : TTerm), locallyClosed d t = hoClosedAt d t
  | _, .bvar _ => rfl
  | d, .lam b => locallyClosed_eq_hoClosedAt (d + 1) b
  | d, .app _ args => locallyClosedList_eq_hoClosedAtList d args
  | _, .code _ | _, .str _ | _, .name _ | _, .var _ | _, .loc _ | _, .fresh _ => rfl

theorem locallyClosedList_eq_hoClosedAtList :
    ∀ (d : Nat) (ts : List TTerm), locallyClosedList d ts = hoClosedAtList d ts
  | _, [] => rfl
  | d, t :: ts => by
      simp only [locallyClosedList, hoClosedAtList, locallyClosed_eq_hoClosedAt d t,
        locallyClosedList_eq_hoClosedAtList d ts]
end

mutual
/-- A substitution that fixes the indices below `n` fixes every term closed below `n`. -/
theorem hoSubst_of_closed {S : Nat → TTerm} :
    ∀ (n : Nat) (t : TTerm), (∀ i, i < n → S i = .bvar i) → hoClosedAt n t = true →
      hoSubst S t = t
  | _, .bvar i, hS, h => by
      simp only [hoClosedAt, decide_eq_true_eq] at h
      simp [hoSubst, hS i h]
  | n, .lam b, hS, h => by
      simp only [hoClosedAt] at h
      have hup : ∀ i, i < n + 1 → hoUpS S i = .bvar i := by
        intro i hi
        cases i with
        | zero => rfl
        | succ j => simp [hoUpS, hS j (by omega), hoRen]
      simp only [hoSubst, Term.lam.injEq]
      exact hoSubst_of_closed (S := hoUpS S) (n + 1) b hup h
  | n, .app f args, hS, h => by
      simp only [hoClosedAt] at h
      simp only [hoSubst, Term.app.injEq, true_and]
      exact hoSubstList_of_closed n args hS h
  | _, .code _, _, _ | _, .str _, _, _ | _, .name _, _, _ | _, .var _, _, _ | _, .loc _, _, _
  | _, .fresh _, _, _ => rfl

theorem hoSubstList_of_closed {S : Nat → TTerm} :
    ∀ (n : Nat) (ts : List TTerm), (∀ i, i < n → S i = .bvar i) → hoClosedAtList n ts = true →
      hoSubstList S ts = ts
  | _, [], _, _ => rfl
  | n, t :: ts, hS, h => by
      simp only [hoClosedAtList, Bool.and_eq_true] at h
      simp only [hoSubstList, hoSubst_of_closed n t hS h.1, hoSubstList_of_closed n ts hS h.2]
end

mutual
/-- A renaming that fixes the indices below `n` fixes every term closed below `n`. -/
theorem hoRen_of_closed {F : Nat → Nat} :
    ∀ (n : Nat) (t : TTerm), (∀ i, i < n → F i = i) → hoClosedAt n t = true → hoRen F t = t
  | _, .bvar i, hF, h => by
      simp only [hoClosedAt, decide_eq_true_eq] at h
      simp [hoRen, hF i h]
  | n, .lam b, hF, h => by
      simp only [hoClosedAt] at h
      have hup : ∀ i, i < n + 1 → hoUp F i = i := by
        intro i hi
        cases i with
        | zero => rfl
        | succ j => simp [hoUp, hF j (by omega)]
      simp only [hoRen, Term.lam.injEq]
      exact hoRen_of_closed (F := hoUp F) (n + 1) b hup h
  | n, .app f args, hF, h => by
      simp only [hoClosedAt] at h
      simp only [hoRen, Term.app.injEq, true_and]
      exact hoRenList_of_closed n args hF h
  | _, .code _, _, _ | _, .str _, _, _ | _, .name _, _, _ | _, .var _, _, _ | _, .loc _, _, _
  | _, .fresh _, _, _ => rfl

theorem hoRenList_of_closed {F : Nat → Nat} :
    ∀ (n : Nat) (ts : List TTerm), (∀ i, i < n → F i = i) → hoClosedAtList n ts = true →
      hoRenList F ts = ts
  | _, [], _, _ => rfl
  | n, t :: ts, hF, h => by
      simp only [hoClosedAtList, Bool.and_eq_true] at h
      simp only [hoRenList, hoRen_of_closed n t hF h.1, hoRenList_of_closed n ts hF h.2]
end

theorem hoSubst_data {S : Nat → TTerm} {t : TTerm} (h : DataTm t) : hoSubst S t = t :=
  hoSubst_of_closed 0 t (fun _ hi => absurd hi (Nat.not_lt_zero _)) h.1

theorem freshAtom_closed (k : Nat) : hoClosedAt 0 (freshAtom k) = true := rfl

/-- `S` opens the binder `d` binders out with `u`: indices below `d` stay, the index `d` becomes
`u`, and the indices above `d` move one down. -/
def OpensAt (S : Nat → TTerm) (d : Nat) (u : TTerm) : Prop :=
  (∀ i, i < d → S i = .bvar i) ∧ S d = u ∧ ∀ i, S (d + 1 + i) = .bvar (d + i)

theorem opensAt_hoBetaMap (u : TTerm) : OpensAt (hoBetaMap 0 [u]) 0 u := by
  refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), rfl, fun i => ?_⟩
  simp [hoBetaMap]

theorem opensAt_hoUpS {S : Nat → TTerm} {d : Nat} {u : TTerm} (h : OpensAt S d u)
    (hu : hoClosedAt 0 u = true) : OpensAt (hoUpS S) (d + 1) u := by
  obtain ⟨hlt, hd, hgt⟩ := h
  refine ⟨fun i hi => ?_, ?_, fun i => ?_⟩
  · cases i with
    | zero => rfl
    | succ j => simp [hoUpS, hlt j (by omega), hoRen]
  · simp only [hoUpS, hd]
    exact hoRen_of_closed 0 u (fun _ hi => absurd hi (Nat.not_lt_zero _)) hu
  · have : d + 1 + 1 + i = (d + 1 + i) + 1 := by omega
    rw [this]
    simp only [hoUpS, hgt i, hoRen, Term.bvar.injEq]
    omega

/-! ### Lifting and instantiating `RawExpr`s -/

theorem RawExpr.lift_zero : ∀ (e : RawExpr) (c : Nat), e.lift 0 c = e
  | .bvar i, c => by simp [RawExpr.lift]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, c => by simp [RawExpr.lift, RawExpr.lift_zero f c, RawExpr.lift_zero a c]
  | .lam _ t b _, c => by simp [RawExpr.lift, RawExpr.lift_zero t c, RawExpr.lift_zero b (c + 1)]
  | .forallE _ t b _, c => by
      simp [RawExpr.lift, RawExpr.lift_zero t c, RawExpr.lift_zero b (c + 1)]
  | .letE _ t v b _, c => by
      simp [RawExpr.lift, RawExpr.lift_zero t c, RawExpr.lift_zero v c, RawExpr.lift_zero b (c + 1)]
  | .proj _ _ s, c => by simp [RawExpr.lift, RawExpr.lift_zero s c]

theorem RawExpr.inst1_bvar (i d : Nat) (U : RawExpr) :
    (RawExpr.bvar i).inst1 U d =
      if i < d then .bvar i else if i = d then (if d > 0 then U.lift d 0 else U) else .bvar (i - 1) := by
  simp only [RawExpr.inst1, RawExpr.instRev, List.length_singleton]
  by_cases hlt : i < d
  · simp [hlt]
  · by_cases heq : i = d
    · subst heq; simp
    · have h1 : ¬ i - d < 1 := by omega
      simp [hlt, heq, h1]

/-- Lifting the indices above a binder and then instantiating that binder by index `0` is the
identity. -/
theorem RawExpr.inst1_lift_succ : ∀ (e : RawExpr) (d : Nat), (e.lift 1 (d + 1)).inst1 (.bvar 0) d = e
  | .bvar i, d => by
      simp only [RawExpr.lift]
      by_cases h : i ≥ d + 1
      · simp only [h, ↓reduceIte, RawExpr.inst1_bvar]
        have h1 : ¬ i + 1 < d := by omega
        have h2 : ¬ i + 1 = d := by omega
        simp [h1, h2]
      · simp only [h, ↓reduceIte, RawExpr.inst1_bvar]
        by_cases hlt : i < d
        · simp [hlt]
        · have hid : i = d := by omega
          subst hid
          by_cases hd : i > 0
          · simp [hd, RawExpr.lift]
          · have : i = 0 := by omega
            subst this; simp
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, d => by
      simp only [RawExpr.lift, RawExpr.inst1, RawExpr.instRev] at *
      rw [show (f.lift 1 (d + 1)).instRev [RawExpr.bvar 0] d = f from RawExpr.inst1_lift_succ f d,
        show (a.lift 1 (d + 1)).instRev [RawExpr.bvar 0] d = a from RawExpr.inst1_lift_succ a d]
  | .lam _ t b _, d => by
      simp only [RawExpr.lift, RawExpr.inst1, RawExpr.instRev] at *
      rw [show (t.lift 1 (d + 1)).instRev [RawExpr.bvar 0] d = t from RawExpr.inst1_lift_succ t d,
        show (b.lift 1 (d + 1 + 1)).instRev [RawExpr.bvar 0] (d + 1) = b from
          RawExpr.inst1_lift_succ b (d + 1)]
  | .forallE _ t b _, d => by
      simp only [RawExpr.lift, RawExpr.inst1, RawExpr.instRev] at *
      rw [show (t.lift 1 (d + 1)).instRev [RawExpr.bvar 0] d = t from RawExpr.inst1_lift_succ t d,
        show (b.lift 1 (d + 1 + 1)).instRev [RawExpr.bvar 0] (d + 1) = b from
          RawExpr.inst1_lift_succ b (d + 1)]
  | .letE _ t v b _, d => by
      simp only [RawExpr.lift, RawExpr.inst1, RawExpr.instRev] at *
      rw [show (t.lift 1 (d + 1)).instRev [RawExpr.bvar 0] d = t from RawExpr.inst1_lift_succ t d,
        show (v.lift 1 (d + 1)).instRev [RawExpr.bvar 0] d = v from RawExpr.inst1_lift_succ v d,
        show (b.lift 1 (d + 1 + 1)).instRev [RawExpr.bvar 0] (d + 1) = b from
          RawExpr.inst1_lift_succ b (d + 1)]
  | .proj _ _ s, d => by
      simp only [RawExpr.lift, RawExpr.inst1, RawExpr.instRev] at *
      rw [show (s.lift 1 (d + 1)).instRev [RawExpr.bvar 0] d = s from RawExpr.inst1_lift_succ s d]

/-! ### Weakening, substitution and opening of translated terms -/

theorem idxOf?_append_of_not_mem {pre ns : List Nat} {k : Nat} (h : k ∉ pre) :
    (pre ++ ns).idxOf? k = (ns.idxOf? k).map (pre.length + ·) := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
      simp only [List.mem_cons, not_or] at h
      have hak : (a == k) = false := by
        cases hb : (a == k)
        · rfl
        · exact absurd (beq_iff_eq.mp hb).symm h.1
      simp only [List.cons_append, List.idxOf?_cons, hak, Bool.false_eq_true, ↓reduceIte,
        ih h.2, Option.map_map, List.length_cons]
      congr 1
      funext i
      simp only [Function.comp_apply]
      omega

theorem mem_of_idxOf?_eq_some {ns : List Nat} {k i : Nat} (h : ns.idxOf? k = some i) : k ∈ ns := by
  cases hm : decide (k ∈ ns) with
  | true => exact of_decide_eq_true hm
  | false =>
      rw [List.idxOf?_eq_none_iff.mpr (of_decide_eq_false hm)] at h
      cases h

/-- **Weakening and shifting.** Reading a term below `n` more binders and over more eigenvariables
lifts its translation. -/
theorem trTm_weaken {pre ns : List Nat} (hdisj : ∀ m ∈ ns, m ∉ pre) (n : Nat) :
    ∀ (e : Nat) (t : TTerm) (R : RawExpr), trTm ns e t = some R →
      trTm (pre ++ ns) (n + e) t = some (R.lift (n + pre.length) e) := by
  intro e t
  induction e, t using trTm.induct with
  | case1 d i hi =>
      intro R h
      simp only [trTm, hi, ↓reduceIte, Option.some.injEq] at h
      subst h
      have h1 : i < n + d := by omega
      have h2 : ¬ i ≥ d := by omega
      simp [trTm, RawExpr.lift, h1, h2]
  | case2 d i hi => intro R h; simp [trTm, hi] at h
  | case3 d k =>
      intro R h
      simp only [trTm] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      have hk := hdisj k (mem_of_idxOf?_eq_some hj)
      simp only [trTm, idxOf?_append_of_not_mem hk, hj, Option.map_some, RawExpr.lift,
        Option.some.injEq]
      have h2 : d + j ≥ d := by omega
      simp only [h2, ↓reduceIte, RawExpr.bvar.injEq]
      omega
  | case4 d u =>
      intro R h
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [trTm, hl, RawExpr.lift]
  | case5 d c us =>
      intro R h
      simp only [trTm] at h
      cases hc : toKName? c with
      | none => simp [hc] at h
      | some kc =>
          cases hus : toKLevelList? us with
          | none => simp [hc, hus] at h
          | some kus =>
              simp only [hc, hus, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              simp [trTm, hc, hus, RawExpr.lift]
  | case6 d f a ihf iha =>
      intro R h
      simp only [trTm] at h
      cases hf : trTm ns d f with
      | none => simp [hf] at h
      | some F =>
          cases ha : trTm ns d a with
          | none => simp [hf, ha] at h
          | some A =>
              simp only [hf, ha, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              simp [trTm, ihf F hf, iha A ha, RawExpr.lift]
  | case7 d A b ihA ihb =>
      intro R h
      simp only [trTm] at h
      cases hA : trTm ns d A with
      | none => simp [hA] at h
      | some RA =>
          cases hb : trTm ns (d + 1) b with
          | none => simp [hA, hb] at h
          | some Rb =>
              simp only [hA, hb, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              have hb' : trTm (pre ++ ns) (n + d + 1) b =
                  some (Rb.lift (n + pre.length) (d + 1)) := ihb Rb hb
              simp [trTm, ihA RA hA, hb', RawExpr.lift]
  | case8 d A b ihA ihb =>
      intro R h
      simp only [trTm] at h
      cases hA : trTm ns d A with
      | none => simp [hA] at h
      | some RA =>
          cases hb : trTm ns (d + 1) b with
          | none => simp [hA, hb] at h
          | some Rb =>
              simp only [hA, hb, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              have hb' : trTm (pre ++ ns) (n + d + 1) b =
                  some (Rb.lift (n + pre.length) (d + 1)) := ihb Rb hb
              simp [trTm, ihA RA hA, hb', RawExpr.lift]
  | case9 d A v b ihA ihv ihb =>
      intro R h
      simp only [trTm] at h
      cases hA : trTm ns d A with
      | none => simp [hA] at h
      | some RA =>
          cases hv : trTm ns d v with
          | none => simp [hA, hv] at h
          | some RV =>
              cases hb : trTm ns (d + 1) b with
              | none => simp [hA, hv, hb] at h
              | some Rb =>
                  simp only [hA, hv, hb, bind, Option.bind, pure, Option.some.injEq] at h
                  subst h
                  have hb' : trTm (pre ++ ns) (n + d + 1) b =
                      some (Rb.lift (n + pre.length) (d + 1)) := ihb Rb hb
                  simp [trTm, ihA RA hA, ihv RV hv, hb', RawExpr.lift]
  | case10 d m =>
      intro R h
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [trTm, hl, RawExpr.lift]
  | case11 d cs =>
      intro R h
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [trTm, hl, RawExpr.lift]
  | case12 d I i s ihs =>
      intro R h
      simp only [trTm] at h
      cases hI : toKName? I with
      | none => simp [hI] at h
      | some kI =>
          cases hi : toNat? i with
          | none => simp [hI, hi] at h
          | some ki =>
              cases hs : trTm ns d s with
              | none => simp [hI, hi, hs] at h
              | some RS =>
                  simp only [hI, hi, hs, bind, Option.bind, pure, Option.some.injEq] at h
                  subst h
                  simp [trTm, hI, hi, ihs RS hs, RawExpr.lift]
  | case13 t d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      intro R h
      rw [trTm_none_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11] at h
      cases h

/-- **Substitution.** Opening a binder by a closed term instantiates the translation. -/
theorem trTm_subst {ns : List Nat} {u : TTerm} {U : RawExpr} (hu : trTm ns 0 u = some U)
    (hcl : hoClosedAt 0 u = true) :
    ∀ (e : Nat) (t : TTerm) (R : RawExpr), trTm ns e t = some R →
      ∀ (d : Nat) (S : Nat → TTerm), e = d + 1 → OpensAt S d u →
        trTm ns d (hoSubst S t) = some (R.inst1 U d) := by
  intro e t
  induction e, t using trTm.induct with
  | case1 e i hi =>
      intro R h d S he hS
      simp only [trTm, hi, ↓reduceIte, Option.some.injEq] at h
      subst h; subst he
      obtain ⟨hlt, hd, _⟩ := hS
      simp only [hoSubst]
      by_cases hid : i < d
      · rw [hlt i hid]; simp [trTm, hid, RawExpr.inst1_bvar]
      · have hi' : i = d := by omega
        subst hi'
        have hw := trTm_weaken (pre := []) (ns := ns) (fun _ _ h => (List.not_mem_nil h).elim)
          i 0 u U hu
        simp only [List.nil_append, Nat.add_zero, List.length_nil] at hw
        rw [hd, RawExpr.inst1_bvar]
        by_cases hpos : i > 0
        · simp [hpos, hw]
        · have : i = 0 := by omega
          subst this; simpa using hu
  | case2 e i hi => intro R h; simp [trTm, hi] at h
  | case3 e k =>
      intro R h d S he hS
      subst he
      simp only [trTm] at h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      have hsub : hoSubst S (.app "fv" [.app "lv" [.name k]]) = .app "fv" [.app "lv" [.name k]] := by
        simp [hoSubst, hoSubstList]
      rw [hsub, RawExpr.inst1_bvar]
      have h1 : ¬ d + 1 + j < d := by omega
      have h2 : ¬ d + 1 + j = d := by omega
      simp only [h1, h2, ↓reduceIte, trTm, hj, Option.map_some, Option.some.injEq,
        RawExpr.bvar.injEq]
      omega
  | case4 e u' =>
      intro R h d S _ _
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      have hu' := hoSubst_data (S := S) (dataTm_of_toKLevel? hl)
      simp [hoSubst, hoSubstList, hu', trTm, hl, RawExpr.inst1, RawExpr.instRev]
  | case5 e c us =>
      intro R h d S _ _
      simp only [trTm] at h
      cases hc : toKName? c with
      | none => simp [hc] at h
      | some kc =>
          cases hus : toKLevelList? us with
          | none => simp [hc, hus] at h
          | some kus =>
              simp only [hc, hus, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              have h1 := hoSubst_data (S := S) (dataTm_of_toKName? hc)
              have h2 := hoSubst_data (S := S) (dataTm_of_toKLevelList? hus)
              simp [hoSubst, hoSubstList, h1, h2, trTm, hc, hus, RawExpr.inst1, RawExpr.instRev]
  | case6 e f a ihf iha =>
      intro R h d S he hS
      simp only [trTm] at h
      cases hf : trTm ns e f with
      | none => simp [hf] at h
      | some F =>
          cases ha : trTm ns e a with
          | none => simp [hf, ha] at h
          | some A =>
              simp only [hf, ha, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              have e1 := ihf F hf d S he hS
              have e2 := iha A ha d S he hS
              simp only [RawExpr.inst1] at e1 e2
              simp [hoSubst, hoSubstList, trTm, e1, e2, RawExpr.inst1, RawExpr.instRev]
  | case7 e A b ihA ihb =>
      intro R h d S he hS
      simp only [trTm] at h
      cases hA : trTm ns e A with
      | none => simp [hA] at h
      | some RA =>
          cases hb : trTm ns (e + 1) b with
          | none => simp [hA, hb] at h
          | some Rb =>
              simp only [hA, hb, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              have e1 := ihA RA hA d S he hS
              have e2 := ihb Rb hb (d + 1) (hoUpS S) (by omega) (opensAt_hoUpS hS hcl)
              simp only [RawExpr.inst1] at e1 e2
              simp [hoSubst, hoSubstList, trTm, e1, e2, RawExpr.inst1, RawExpr.instRev]
  | case8 e A b ihA ihb =>
      intro R h d S he hS
      simp only [trTm] at h
      cases hA : trTm ns e A with
      | none => simp [hA] at h
      | some RA =>
          cases hb : trTm ns (e + 1) b with
          | none => simp [hA, hb] at h
          | some Rb =>
              simp only [hA, hb, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              have e1 := ihA RA hA d S he hS
              have e2 := ihb Rb hb (d + 1) (hoUpS S) (by omega) (opensAt_hoUpS hS hcl)
              simp only [RawExpr.inst1] at e1 e2
              simp [hoSubst, hoSubstList, trTm, e1, e2, RawExpr.inst1, RawExpr.instRev]
  | case9 e A v b ihA ihv ihb =>
      intro R h d S he hS
      simp only [trTm] at h
      cases hA : trTm ns e A with
      | none => simp [hA] at h
      | some RA =>
          cases hv : trTm ns e v with
          | none => simp [hA, hv] at h
          | some RV =>
              cases hb : trTm ns (e + 1) b with
              | none => simp [hA, hv, hb] at h
              | some Rb =>
                  simp only [hA, hv, hb, bind, Option.bind, pure, Option.some.injEq] at h
                  subst h
                  have e1 := ihA RA hA d S he hS
                  have e2 := ihv RV hv d S he hS
                  have e3 := ihb Rb hb (d + 1) (hoUpS S) (by omega) (opensAt_hoUpS hS hcl)
                  simp only [RawExpr.inst1] at e1 e2 e3
                  simp [hoSubst, hoSubstList, trTm, e1, e2, e3, RawExpr.inst1, RawExpr.instRev]
  | case10 e m =>
      intro R h d S _ _
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      have hm := hoSubst_data (S := S) (dataTm_of_toNat? hl)
      simp [hoSubst, hoSubstList, hm, trTm, hl, RawExpr.inst1, RawExpr.instRev]
  | case11 e cs =>
      intro R h d S _ _
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      have hm := hoSubst_data (S := S) (dataTm_of_toCharList? hl)
      simp [hoSubst, hoSubstList, hm, trTm, hl, RawExpr.inst1, RawExpr.instRev]
  | case12 e I i s ihs =>
      intro R h d S he hS
      simp only [trTm] at h
      cases hI : toKName? I with
      | none => simp [hI] at h
      | some kI =>
          cases hi : toNat? i with
          | none => simp [hI, hi] at h
          | some ki =>
              cases hs : trTm ns e s with
              | none => simp [hI, hi, hs] at h
              | some RS =>
                  simp only [hI, hi, hs, bind, Option.bind, pure, Option.some.injEq] at h
                  subst h
                  have e1 := ihs RS hs d S he hS
                  have h1 := hoSubst_data (S := S) (dataTm_of_toKName? hI)
                  have h2 := hoSubst_data (S := S) (dataTm_of_toNat? hi)
                  simp only [RawExpr.inst1] at e1
                  simp [hoSubst, hoSubstList, h1, h2, trTm, hI, hi, e1, RawExpr.inst1,
                    RawExpr.instRev]
  | case13 t e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      intro R h
      rw [trTm_none_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11] at h
      cases h

/-- The application `f args` is the eigenvariable `freshAtom k`. -/
def isAtomOf (k : Nat) : String → List TTerm → Bool
  | "fv", [.app "lv" [.name m]] => m == k
  | _, _ => false

mutual
/-- Closing the eigenvariable `freshAtom k` below `d` binders into the index `d`. -/
def closeAt (k : Nat) : Nat → TTerm → TTerm
  | d, .bvar i => if i < d then .bvar i else .bvar (i + 1)
  | d, .lam b => .lam (closeAt k (d + 1) b)
  | d, .app f args => if isAtomOf k f args then .bvar d else .app f (closeAtList k d args)
  | _, t => t

def closeAtList (k : Nat) : Nat → List TTerm → List TTerm
  | _, [] => []
  | d, t :: ts => closeAt k d t :: closeAtList k d ts
end

theorem isAtomOf_eq_true {k : Nat} {f : String} {args : List TTerm} :
    isAtomOf k f args = true → f = "fv" ∧ args = [.app "lv" [.name k]] := by
  unfold isAtomOf
  split
  · intro h; simp only [beq_iff_eq] at h; subst h; exact ⟨rfl, rfl⟩
  · intro h; cases h

mutual
theorem closeAt_of_closed {k : Nat} :
    ∀ (d : Nat) (t : TTerm), hoClosedAt d t = true → k ∉ namesOf t → closeAt k d t = t
  | d, .bvar i, h, _ => by
      simp only [hoClosedAt, decide_eq_true_eq] at h
      simp [closeAt, h]
  | d, .lam b, h, hk => by
      simp only [hoClosedAt] at h
      simp only [namesOf] at hk
      simp only [closeAt, Term.lam.injEq]
      exact closeAt_of_closed (d + 1) b h hk
  | d, .app f args, h, hk => by
      simp only [hoClosedAt] at h
      simp only [namesOf] at hk
      have hna : isAtomOf k f args = false := by
        cases hb : isAtomOf k f args
        · rfl
        · obtain ⟨rfl, rfl⟩ := isAtomOf_eq_true hb
          exact absurd (by simp [namesOfList, namesOf]) hk
      simp only [closeAt, hna, Bool.false_eq_true, ↓reduceIte, Term.app.injEq, true_and]
      exact closeAtList_of_closed d args h hk
  | _, .code _, _, _ | _, .str _, _, _ | _, .name _, _, _ | _, .var _, _, _ | _, .loc _, _, _
  | _, .fresh _, _, _ => rfl

theorem closeAtList_of_closed {k : Nat} :
    ∀ (d : Nat) (ts : List TTerm), hoClosedAtList d ts = true → k ∉ namesOfList ts →
      closeAtList k d ts = ts
  | _, [], _, _ => rfl
  | d, t :: ts, h, hk => by
      simp only [hoClosedAtList, Bool.and_eq_true] at h
      simp only [namesOfList, List.mem_append, not_or] at hk
      simp only [closeAtList, closeAt_of_closed d t h.1 hk.1, closeAtList_of_closed d ts h.2 hk.2]
end

theorem closeAt_data {k d : Nat} {t : TTerm} (h : DataTm t) : closeAt k d t = t := by
  refine closeAt_of_closed d t ?_ (by rw [h.2]; exact List.not_mem_nil)
  have := locallyClosed_mono (Nat.zero_le d) t (by rw [locallyClosed_eq_hoClosedAt]; exact h.1)
  rwa [locallyClosed_eq_hoClosedAt] at this

/-- **Closing.** Closing the innermost eigenvariable into an index keeps the translation. -/
theorem trTm_closeAt {ns : List Nat} {k : Nat} :
    ∀ (e : Nat) (w : TTerm) (R : RawExpr), trTm (k :: ns) e w = some R →
      trTm ns (e + 1) (closeAt k e w) = some R := by
  intro e w
  induction e, w using trTm.induct with
  | case1 e i hi =>
      intro R h
      simp only [trTm, hi, ↓reduceIte, Option.some.injEq] at h
      subst h
      have : i < e + 1 := by omega
      simp [closeAt, hi, trTm, this]
  | case2 e i hi => intro R h; simp [trTm, hi] at h
  | case3 e m =>
      intro R h
      simp only [trTm, List.idxOf?_cons] at h
      by_cases hmk : m = k
      · subst hmk
        simp only [beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at h
        subst h
        simp [closeAt, isAtomOf, trTm]
      · have hkm : (k == m) = false := by
          cases hb : (k == m)
          · rfl
          · exact absurd (beq_iff_eq.mp hb).symm hmk
        simp only [hkm, Bool.false_eq_true, ↓reduceIte, Option.map_map] at h
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        have hc : closeAt k e (.app "fv" [.app "lv" [.name m]]) =
            .app "fv" [.app "lv" [.name m]] :=
          closeAt_of_closed e _ rfl (by
            simp only [namesOf, namesOfList, List.append_nil, List.mem_singleton]
            exact fun h => hmk h.symm)
        have ht : trTm ns (e + 1) (.app "fv" [.app "lv" [.name m]]) = some (.bvar (e + 1 + j)) := by
          simp [trTm, hj]
        rw [hc, ht]
        simp only [Function.comp_apply, Option.some.injEq, RawExpr.bvar.injEq]
        omega
  | case4 e u =>
      intro R h
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      have hu := closeAt_data (k := k) (d := e) (dataTm_of_toKLevel? hl)
      simp [closeAt, isAtomOf, closeAtList, hu, trTm, hl]
  | case5 e c us =>
      intro R h
      simp only [trTm] at h
      cases hc : toKName? c with
      | none => simp [hc] at h
      | some kc =>
          cases hus : toKLevelList? us with
          | none => simp [hc, hus] at h
          | some kus =>
              simp only [hc, hus, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              have h1 := closeAt_data (k := k) (d := e) (dataTm_of_toKName? hc)
              have h2 := closeAt_data (k := k) (d := e) (dataTm_of_toKLevelList? hus)
              simp [closeAt, isAtomOf, closeAtList, h1, h2, trTm, hc, hus]
  | case6 e f a ihf iha =>
      intro R h
      simp only [trTm] at h
      cases hf : trTm (k :: ns) e f with
      | none => simp [hf] at h
      | some F =>
          cases ha : trTm (k :: ns) e a with
          | none => simp [hf, ha] at h
          | some A =>
              simp only [hf, ha, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              simp [closeAt, isAtomOf, closeAtList, trTm, ihf F hf, iha A ha]
  | case7 e A b ihA ihb =>
      intro R h
      simp only [trTm] at h
      cases hA : trTm (k :: ns) e A with
      | none => simp [hA] at h
      | some RA =>
          cases hb : trTm (k :: ns) (e + 1) b with
          | none => simp [hA, hb] at h
          | some Rb =>
              simp only [hA, hb, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              simp [closeAt, isAtomOf, closeAtList, trTm, ihA RA hA, ihb Rb hb]
  | case8 e A b ihA ihb =>
      intro R h
      simp only [trTm] at h
      cases hA : trTm (k :: ns) e A with
      | none => simp [hA] at h
      | some RA =>
          cases hb : trTm (k :: ns) (e + 1) b with
          | none => simp [hA, hb] at h
          | some Rb =>
              simp only [hA, hb, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              simp [closeAt, isAtomOf, closeAtList, trTm, ihA RA hA, ihb Rb hb]
  | case9 e A v b ihA ihv ihb =>
      intro R h
      simp only [trTm] at h
      cases hA : trTm (k :: ns) e A with
      | none => simp [hA] at h
      | some RA =>
          cases hv : trTm (k :: ns) e v with
          | none => simp [hA, hv] at h
          | some RV =>
              cases hb : trTm (k :: ns) (e + 1) b with
              | none => simp [hA, hv, hb] at h
              | some Rb =>
                  simp only [hA, hv, hb, bind, Option.bind, pure, Option.some.injEq] at h
                  subst h
                  simp [closeAt, isAtomOf, closeAtList, trTm, ihA RA hA, ihv RV hv, ihb Rb hb]
  | case10 e m =>
      intro R h
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      have hm := closeAt_data (k := k) (d := e) (dataTm_of_toNat? hl)
      simp [closeAt, isAtomOf, closeAtList, hm, trTm, hl]
  | case11 e cs =>
      intro R h
      simp only [trTm] at h
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      have hm := closeAt_data (k := k) (d := e) (dataTm_of_toCharList? hl)
      simp [closeAt, isAtomOf, closeAtList, hm, trTm, hl]
  | case12 e I i s ihs =>
      intro R h
      simp only [trTm] at h
      cases hI : toKName? I with
      | none => simp [hI] at h
      | some kI =>
          cases hi : toNat? i with
          | none => simp [hI, hi] at h
          | some ki =>
              cases hs : trTm (k :: ns) e s with
              | none => simp [hI, hi, hs] at h
              | some RS =>
                  simp only [hI, hi, hs, bind, Option.bind, pure, Option.some.injEq] at h
                  subst h
                  have h1 := closeAt_data (k := k) (d := e) (dataTm_of_toKName? hI)
                  have h2 := closeAt_data (k := k) (d := e) (dataTm_of_toNat? hi)
                  simp [closeAt, isAtomOf, closeAtList, h1, h2, trTm, hI, hi, ihs RS hs]
  | case13 t e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      intro R h
      rw [trTm_none_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11] at h
      cases h

theorem opensAt_values {S : Nat → TTerm} {d k : Nat} (hS : OpensAt S d (freshAtom k)) (j : Nat) :
    (∃ i, S j = .bvar i) ∨ S j = freshAtom k := by
  obtain ⟨hlt, hd, hgt⟩ := hS
  by_cases h1 : j < d
  · exact .inl ⟨j, hlt j h1⟩
  · by_cases h2 : j = d
    · subst h2; exact .inr hd
    · have : j = d + 1 + (j - d - 1) := by omega
      rw [this, hgt]; exact .inl ⟨_, rfl⟩

theorem not_isAtomOf_hoSubst {S : Nat → TTerm} {d k : Nat} (hS : OpensAt S d (freshAtom k))
    {f : String} {args : List TTerm} (hk : k ∉ namesOfList args) :
    isAtomOf k f (hoSubstList S args) = false := by
  cases hb : isAtomOf k f (hoSubstList S args) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨_, hargs⟩ := isAtomOf_eq_true hb
      cases args with
      | nil => simp [hoSubstList] at hargs
      | cons w rest =>
          cases rest with
          | cons _ _ => simp [hoSubstList] at hargs
          | nil =>
              simp only [hoSubstList, List.cons.injEq, and_true] at hargs
              simp only [namesOfList, List.append_nil] at hk
              cases w with
              | bvar j =>
                  simp only [hoSubst] at hargs
                  rcases opensAt_values hS j with ⟨i, hi⟩ | hi <;> rw [hi] at hargs
                  · cases hargs
                  · simp [freshAtom] at hargs
              | app g ws =>
                  simp only [hoSubst, Term.app.injEq] at hargs
                  obtain ⟨rfl, hws⟩ := hargs
                  cases ws with
                  | nil => simp [hoSubstList] at hws
                  | cons w' rest' =>
                      cases rest' with
                      | cons _ _ => simp [hoSubstList] at hws
                      | nil =>
                          simp only [hoSubstList, List.cons.injEq, and_true] at hws
                          cases w' with
                          | bvar j =>
                              simp only [hoSubst] at hws
                              rcases opensAt_values hS j with ⟨i, hi⟩ | hi <;> rw [hi] at hws
                              · cases hws
                              · simp [freshAtom] at hws
                          | name m =>
                              simp only [hoSubst, Term.name.injEq] at hws
                              subst hws
                              exact hk (by simp [namesOf, namesOfList])
                          | lam _ => simp [hoSubst] at hws
                          | app _ _ => simp [hoSubst] at hws
                          | code _ | str _ | var _ | loc _ | fresh _ => simp [hoSubst] at hws
              | lam _ => simp [hoSubst] at hargs
              | code _ | str _ | name _ | var _ | loc _ | fresh _ => simp [hoSubst] at hargs

mutual
/-- **Closing undoes opening** by an eigenvariable the term does not mention. -/
theorem closeAt_hoSubst {k : Nat} :
    ∀ (d : Nat) (S : Nat → TTerm) (t : TTerm), OpensAt S d (freshAtom k) → k ∉ namesOf t →
      closeAt k d (hoSubst S t) = t
  | d, S, .bvar i, hS, _ => by
      obtain ⟨hlt, hd, hgt⟩ := hS
      simp only [hoSubst]
      by_cases h1 : i < d
      · rw [hlt i h1]; simp [closeAt, h1]
      · by_cases h2 : i = d
        · subst h2; rw [hd]; simp [closeAt, freshAtom, isAtomOf]
        · have : i = d + 1 + (i - d - 1) := by omega
          rw [this, hgt]
          have h3 : ¬ d + (i - d - 1) < d := by omega
          simp only [closeAt, h3, ↓reduceIte, Term.bvar.injEq]
          omega
  | d, S, .lam b, hS, hk => by
      simp only [namesOf] at hk
      simp only [hoSubst, closeAt, Term.lam.injEq]
      exact closeAt_hoSubst (d + 1) (hoUpS S) b (opensAt_hoUpS hS (freshAtom_closed k)) hk
  | d, S, .app f args, hS, hk => by
      simp only [namesOf] at hk
      simp only [hoSubst, closeAt, not_isAtomOf_hoSubst hS hk, Bool.false_eq_true, ↓reduceIte,
        Term.app.injEq, true_and]
      exact closeAtList_hoSubstList d S args hS hk
  | _, _, .code _, _, _ | _, _, .str _, _, _ | _, _, .name _, _, _ | _, _, .var _, _, _
  | _, _, .loc _, _, _ | _, _, .fresh _, _, _ => rfl

theorem closeAtList_hoSubstList {k : Nat} :
    ∀ (d : Nat) (S : Nat → TTerm) (ts : List TTerm), OpensAt S d (freshAtom k) →
      k ∉ namesOfList ts → closeAtList k d (hoSubstList S ts) = ts
  | _, _, [], _, _ => rfl
  | d, S, t :: ts, hS, hk => by
      simp only [namesOfList, List.mem_append, not_or] at hk
      simp only [hoSubstList, closeAtList, closeAt_hoSubst d S t hS hk.1,
        closeAtList_hoSubstList d S ts hS hk.2]
end

/-- **Opening a binder by a fresh eigenvariable** translates exactly as the body below one
binder. -/
theorem trTm_open_iff {ns : List Nat} {k : Nat} {b : TTerm} {R : RawExpr}
    (hk : k ∉ namesOf b) (hkn : k ∉ ns) :
    trTm (k :: ns) 0 (openLam b (freshAtom k)) = some R ↔ trTm ns 1 b = some R := by
  constructor
  · intro h
    have := trTm_closeAt 0 _ R h
    rwa [closeAt_hoSubst 0 _ b (opensAt_hoBetaMap (freshAtom k)) hk] at this
  · intro h
    have hw := trTm_weaken (pre := [k]) (ns := ns)
      (fun m hm hmk => hkn (by simp only [List.mem_singleton] at hmk; exact hmk ▸ hm)) 0 1 b R h
    simp only [List.singleton_append, Nat.zero_add, List.length_singleton] at hw
    have hu : trTm (k :: ns) 0 (freshAtom k) = some (.bvar 0) := by
      simp [trTm_freshAtom, List.idxOf?_cons]
    have := trTm_subst hu (freshAtom_closed k) 1 b _ hw 0 (hoBetaMap 0 [freshAtom k]) rfl
      (opensAt_hoBetaMap _)
    rwa [RawExpr.inst1_lift_succ] at this

/-! ### Universe scope of `RawExpr`s -/

theorem exprLevelsInScope_lift (A : List KName) :
    ∀ (e : RawExpr) (n c : Nat), exprLevelsInScope A (e.lift n c) = exprLevelsInScope A e
  | .bvar i, n, c => by simp only [RawExpr.lift]; split <;> rfl
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, n, c => by
      simp [RawExpr.lift, exprLevelsInScope, exprLevelsInScope_lift A f, exprLevelsInScope_lift A a]
  | .lam _ t b _, n, c => by
      simp [RawExpr.lift, exprLevelsInScope, exprLevelsInScope_lift A t, exprLevelsInScope_lift A b]
  | .forallE _ t b _, n, c => by
      simp [RawExpr.lift, exprLevelsInScope, exprLevelsInScope_lift A t, exprLevelsInScope_lift A b]
  | .letE _ t v b _, n, c => by
      simp [RawExpr.lift, exprLevelsInScope, exprLevelsInScope_lift A t,
        exprLevelsInScope_lift A v, exprLevelsInScope_lift A b]
  | .proj _ _ s, n, c => by simp [RawExpr.lift, exprLevelsInScope, exprLevelsInScope_lift A s]

theorem exprLevelsInScope_inst1 {A : List KName} {u : RawExpr} (hu : exprLevelsInScope A u = true) :
    ∀ (e : RawExpr) (c : Nat), exprLevelsInScope A e = true →
      exprLevelsInScope A (e.inst1 u c) = true
  | .bvar i, c, _ => by
      rw [RawExpr.inst1_bvar]
      split
      · rfl
      · split
        · split
          · rw [exprLevelsInScope_lift]; exact hu
          · exact hu
        · rfl
  | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => h
  | .app f a, c, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h
      have e1 := exprLevelsInScope_inst1 hu f c h.1
      have e2 := exprLevelsInScope_inst1 hu a c h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, exprLevelsInScope, e1, e2]
  | .lam _ t b _, c, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h
      have e1 := exprLevelsInScope_inst1 hu t c h.1
      have e2 := exprLevelsInScope_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, exprLevelsInScope, e1, e2]
  | .forallE _ t b _, c, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h
      have e1 := exprLevelsInScope_inst1 hu t c h.1
      have e2 := exprLevelsInScope_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, exprLevelsInScope, e1, e2]
  | .letE _ t v b _, c, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h
      have e1 := exprLevelsInScope_inst1 hu t c h.1.1
      have e2 := exprLevelsInScope_inst1 hu v c h.1.2
      have e3 := exprLevelsInScope_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2 e3
      simp [RawExpr.inst1, RawExpr.instRev, exprLevelsInScope, e1, e2, e3]
  | .proj _ _ s, c, h => by
      simp only [exprLevelsInScope] at h
      have e1 := exprLevelsInScope_inst1 hu s c h
      simp only [RawExpr.inst1] at e1
      simp [RawExpr.inst1, RawExpr.instRev, exprLevelsInScope, e1]

/-! ## 4. Local contexts -/

/-- The local declaration an entry of a scoped context records, if any. -/
def localEntry? : String × TTerm → Option (TTerm × TTerm)
  | (_, .app "local-decl" [x, dcl]) => some (x, dcl)
  | _ => none

/-- The local declarations of a scoped context, innermost first. -/
def ctxLocals (Γ : TCtx) : List (TTerm × TTerm) := Γ.filterMap localEntry?

theorem ctxLocals_cons_local (f : String) (x dcl : TTerm) (Γ : TCtx) :
    ctxLocals ((f, .app "local-decl" [x, dcl]) :: Γ) = (x, dcl) :: ctxLocals Γ := by
  simp [ctxLocals, localEntry?]

theorem mem_ctxLocals {Γ : TCtx} {f : String} {x dcl : TTerm}
    (h : (f, .app "local-decl" [x, dcl]) ∈ Γ) : (x, dcl) ∈ ctxLocals Γ :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- The local declarations `ls` bind the distinct eigenvariables `ns` and read as the de Bruijn
context `Δ`, every type and value scoped by the universe parameters `kps`. A `let` binding
needs the extended judgment. -/
inductive LocalsTr (ext : Bool) (kps : List KName) :
    List (TTerm × TTerm) → List Nat → List RawLocalDecl → Prop where
  | nil : LocalsTr ext kps [] [] []
  | cdecl {ls : List (TTerm × TTerm)} {ns : List Nat} {Δ : List RawLocalDecl} {k : Nat}
      {A : TTerm} {R : RawExpr} :
      LocalsTr ext kps ls ns Δ → k ∉ ns → trTm ns 0 A = some R →
      exprLevelsInScope kps R = true →
      LocalsTr ext kps ((freshAtom k, .app "cdecl" [A]) :: ls) (k :: ns) (.cdecl R :: Δ)
  | ldecl {ls : List (TTerm × TTerm)} {ns : List Nat} {Δ : List RawLocalDecl} {k : Nat}
      {A v : TTerm} {R V : RawExpr} :
      ext = true → LocalsTr ext kps ls ns Δ → k ∉ ns → trTm ns 0 A = some R →
      trTm ns 0 v = some V → exprLevelsInScope kps R = true → exprLevelsInScope kps V = true →
      LocalsTr ext kps ((freshAtom k, .app "ldecl" [A, v]) :: ls) (k :: ns) (.ldecl R V :: Δ)

theorem trTm_cons_weaken {ns : List Nat} {k : Nat} (hk : k ∉ ns) {t : TTerm} {R : RawExpr}
    (h : trTm ns 0 t = some R) : trTm (k :: ns) 0 t = some (R.lift 1 0) := by
  have := trTm_weaken (pre := [k]) (ns := ns)
    (fun m hm hmk => hk (by simp only [List.mem_singleton] at hmk; exact hmk ▸ hm)) 0 0 t R h
  simpa using this

theorem idxOf?_cons_of_ne {ns : List Nat} {k m : Nat} (h : m ≠ k) :
    (k :: ns).idxOf? m = (ns.idxOf? m).map (· + 1) := by
  have hkm : (k == m) = false := by
    cases hb : (k == m)
    · rfl
    · exact absurd (beq_iff_eq.mp hb).symm h
  simp [List.idxOf?_cons, hkm]

/-- **Variable lookup.** A declared variable's type reads, in the context's own translation,
as the type `LocalTyLookup` finds at the variable's index. -/
theorem LocalsTr.lookup_ty {ext : Bool} {kps : List KName} :
    ∀ {ls : List (TTerm × TTerm)} {ns : List Nat} {Δ : List RawLocalDecl},
      LocalsTr ext kps ls ns Δ → ∀ {x A : TTerm},
      ((x, .app "cdecl" [A]) ∈ ls ∨ ∃ v, (x, .app "ldecl" [A, v]) ∈ ls) →
      ∃ k i R, x = freshAtom k ∧ ns.idxOf? k = some i ∧ trTm ns 0 A = some R ∧
        LocalTyLookup Δ i R ∧ exprLevelsInScope kps R = true
  | _, _, _, .nil, _, _, hm => by
      rcases hm with h | ⟨_, h⟩ <;> exact (List.not_mem_nil h).elim
  | _, _, _, @LocalsTr.cdecl _ _ ls ns Δ k A₀ R₀ hls hk hA hsc, x, A, hm => by
      have hhead : (x = freshAtom k ∧ A = A₀) ∨
          ((x, .app "cdecl" [A]) ∈ ls ∨ ∃ v, (x, .app "ldecl" [A, v]) ∈ ls) := by
        rcases hm with h | ⟨v, h⟩
        · rcases List.mem_cons.mp h with heq | htl
          · simp only [Prod.mk.injEq, Term.app.injEq, List.cons.injEq, and_true, true_and] at heq
            exact .inl heq
          · exact .inr (.inl htl)
        · rcases List.mem_cons.mp h with heq | htl
          · simp at heq
          · exact .inr (.inr ⟨v, htl⟩)
      rcases hhead with ⟨rfl, rfl⟩ | hrest
      · refine ⟨k, 0, R₀.lift 1 0, rfl, by simp [List.idxOf?_cons], trTm_cons_weaken hk hA,
          .zeroC, ?_⟩
        rw [exprLevelsInScope_lift]; exact hsc
      · obtain ⟨k', i, R, rfl, hi, hAt, hlk, hRs⟩ := LocalsTr.lookup_ty hls hrest
        have hk' : k' ≠ k := fun h => hk (h ▸ mem_of_idxOf?_eq_some hi)
        refine ⟨k', i + 1, R.lift 1 0, rfl, by simp [idxOf?_cons_of_ne hk', hi],
          trTm_cons_weaken hk hAt, .succ hlk, ?_⟩
        rw [exprLevelsInScope_lift]; exact hRs
  | _, _, _, @LocalsTr.ldecl _ _ ls ns Δ k A₀ v₀ R₀ V₀ _ hls hk hA hv hsc _, x, A, hm => by
      have hhead : (x = freshAtom k ∧ A = A₀) ∨
          ((x, .app "cdecl" [A]) ∈ ls ∨ ∃ v, (x, .app "ldecl" [A, v]) ∈ ls) := by
        rcases hm with h | ⟨v, h⟩
        · rcases List.mem_cons.mp h with heq | htl
          · simp at heq
          · exact .inr (.inl htl)
        · rcases List.mem_cons.mp h with heq | htl
          · simp only [Prod.mk.injEq, Term.app.injEq, List.cons.injEq, and_true, true_and] at heq
            exact .inl ⟨heq.1, heq.2.1⟩
          · exact .inr (.inr ⟨v, htl⟩)
      rcases hhead with ⟨rfl, rfl⟩ | hrest
      · refine ⟨k, 0, R₀.lift 1 0, rfl, by simp [List.idxOf?_cons], trTm_cons_weaken hk hA,
          .zeroL, ?_⟩
        rw [exprLevelsInScope_lift]; exact hsc
      · obtain ⟨k', i, R, rfl, hi, hAt, hlk, hRs⟩ := LocalsTr.lookup_ty hls hrest
        have hk' : k' ≠ k := fun h => hk (h ▸ mem_of_idxOf?_eq_some hi)
        refine ⟨k', i + 1, R.lift 1 0, rfl, by simp [idxOf?_cons_of_ne hk', hi],
          trTm_cons_weaken hk hAt, .succ hlk, ?_⟩
        rw [exprLevelsInScope_lift]; exact hRs

/-- **Let-variable lookup.** A `let`-bound variable's value and type read as `LocalValLookup`
finds them. -/
theorem LocalsTr.lookup_val {ext : Bool} {kps : List KName} :
    ∀ {ls : List (TTerm × TTerm)} {ns : List Nat} {Δ : List RawLocalDecl},
      LocalsTr ext kps ls ns Δ → ∀ {x A v : TTerm}, (x, .app "ldecl" [A, v]) ∈ ls →
      ∃ k i R V, x = freshAtom k ∧ ns.idxOf? k = some i ∧ trTm ns 0 A = some R ∧
        trTm ns 0 v = some V ∧ LocalValLookup Δ i V R ∧ exprLevelsInScope kps R = true ∧
        exprLevelsInScope kps V = true ∧ ext = true
  | _, _, _, .nil, _, _, _, hm => (List.not_mem_nil hm).elim
  | _, _, _, @LocalsTr.cdecl _ _ ls ns Δ k A₀ R₀ hls hk _ _, x, A, v, hm => by
      rcases List.mem_cons.mp hm with heq | htl
      · simp at heq
      · obtain ⟨k', i, R, V, rfl, hi, hAt, hvt, hlk, hRs, hVs, hext⟩ := LocalsTr.lookup_val hls htl
        have hk' : k' ≠ k := fun h => hk (h ▸ mem_of_idxOf?_eq_some hi)
        refine ⟨k', i + 1, R.lift 1 0, V.lift 1 0, rfl, by simp [idxOf?_cons_of_ne hk', hi],
          trTm_cons_weaken hk hAt, trTm_cons_weaken hk hvt, .succ hlk, ?_, ?_, hext⟩
        · rw [exprLevelsInScope_lift]; exact hRs
        · rw [exprLevelsInScope_lift]; exact hVs
  | _, _, _, @LocalsTr.ldecl _ _ ls ns Δ k A₀ v₀ R₀ V₀ hext hls hk hA hv hsc hvsc, x, A, v, hm => by
      rcases List.mem_cons.mp hm with heq | htl
      · simp only [Prod.mk.injEq, Term.app.injEq, List.cons.injEq, and_true, true_and] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        refine ⟨k, 0, R₀.lift 1 0, V₀.lift 1 0, rfl, by simp [List.idxOf?_cons],
          trTm_cons_weaken hk hA, trTm_cons_weaken hk hv, .zero, ?_, ?_, hext⟩
        · rw [exprLevelsInScope_lift]; exact hsc
        · rw [exprLevelsInScope_lift]; exact hvsc
      · obtain ⟨k', i, R, V, rfl, hi, hAt, hvt, hlk, hRs, hVs, hext'⟩ := LocalsTr.lookup_val hls htl
        have hk' : k' ≠ k := fun h => hk (h ▸ mem_of_idxOf?_eq_some hi)
        refine ⟨k', i + 1, R.lift 1 0, V.lift 1 0, rfl, by simp [idxOf?_cons_of_ne hk', hi],
          trTm_cons_weaken hk hAt, trTm_cons_weaken hk hvt, .succ hlk, ?_, ?_, hext'⟩
        · rw [exprLevelsInScope_lift]; exact hRs
        · rw [exprLevelsInScope_lift]; exact hVs

theorem LocalsTr.names_of_mem {ext : Bool} {kps : List KName} :
    ∀ {ls : List (TTerm × TTerm)} {ns : List Nat} {Δ : List RawLocalDecl},
      LocalsTr ext kps ls ns Δ → ∀ {x dcl : TTerm}, (x, dcl) ∈ ls → ∃ k, x = freshAtom k ∧ k ∈ ns
  | _, _, _, .nil, _, _, hm => (List.not_mem_nil hm).elim
  | _, _, _, .cdecl hls _ _ _, _, _, hm => by
      rcases List.mem_cons.mp hm with heq | htl
      · cases heq; exact ⟨_, rfl, List.mem_cons_self⟩
      · obtain ⟨k, rfl, hk⟩ := LocalsTr.names_of_mem hls htl
        exact ⟨k, rfl, List.mem_cons_of_mem _ hk⟩
  | _, _, _, .ldecl _ hls _ _ _ _ _, _, _, hm => by
      rcases List.mem_cons.mp hm with heq | htl
      · cases heq; exact ⟨_, rfl, List.mem_cons_self⟩
      · obtain ⟨k, rfl, hk⟩ := LocalsTr.names_of_mem hls htl
        exact ⟨k, rfl, List.mem_cons_of_mem _ hk⟩

/-! ## 5. Universe scope of the level helpers

The meanings proved in `LeanKernelLevels` say what a normalized or substituted level equals
semantically. `TypedDefEq` also needs to know that it names only parameters in scope: the
helpers never introduce a parameter, which the following inductions over their rules show. -/

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

private theorem step3 {maxNat store} (hS : StoreHeadsOnly store)
    {head : String} {args : List TTerm} {ks : List Nat} {inst : ScopedInst String TTerm}
    (hr : LeanTheory maxNat store inst) (hcj : inst.concl = .app head args)
    (hns : head ∉ lpStoreHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart3 ks = true) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart3), InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  cases hr with
  | storeFact hs =>
      dsimp only at hcj; rw [hcj] at hs
      rcases hs with h | h
      · exact (not_store_of_head hS hns h).elim
      · exact (not_natHostRel_of_head hnn h).elim
  | inferRule hmem hi =>
      have hf := inferInst_mem_filter
        (only_in_part3 h2 h4 h5 h6 h7 h8a h8c h9 hmem hi hcj) hi hcj
      exact ⟨_, filter_mem_map_ruleAt ks hks hf, hi⟩

private theorem inv3 {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {head : String} {args : List TTerm} {ks : List Nat}
    (hns : head ∉ lpStoreHeads) (hnf : head ∉ lpFamHeads) (hnn : NatOp.ofName? head = none)
    (h2 : noInferHeadIn [head] lpRulesPart2 = true)
    (h4 : noInferHeadIn [head] lpRulesPart4 = true)
    (h5 : noInferHeadIn [head] lpRulesPart5 = true)
    (h6 : noInferHeadIn [head] lpRulesPart6 = true)
    (h7 : noInferHeadIn [head] lpRulesPart7 = true)
    (h8a : noInferHeadIn [head] lpRulesPart8a = true)
    (h8c : noInferHeadIn [head] lpRulesPart8c = true)
    (h9 : noInferHeadIn [head] lpRulesPart9 = true)
    (hks : checkFilterIdxsGo head 0 lpRulesPart3 ks = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app head args)) :
    ∃ r ∈ ks.map (ruleAt lpRulesPart3), ∃ inst,
      InferInst (withNatHostRels maxNat store) lpFamHead r inst ∧
      inst.concl = .app head args ∧
      ∀ p ∈ inst.prems, SPremDerivable (LeanTheory maxNat store) Γ p := by
  obtain ⟨r, hr, inst, hi, hceq, hp⟩ := invert_infer_in hS hΓ hns hnf hnn
    (fun _ hm _ hi hc => only_in_part3 h2 h4 h5 h6 h7 h8a h8c h9 hm hi hc) hd
  exact ⟨r, filter_mem_map_ruleAt ks hks hr, inst, hi, hceq, hp⟩

/-- The level term decodes, and every parameter it mentions lies in `A`. -/
def LvlOk (A : List KName) (u : TTerm) : Prop :=
  ∃ ku, toKLevel? u = some ku ∧ Level.paramsInScope A ku = true

theorem lvlOk_zero (A : List KName) : LvlOk A (.app "l-zero" []) := ⟨.zero, rfl, rfl⟩

theorem lvlOk_succ_iff {A : List KName} {u : TTerm} :
    LvlOk A (.app "l-succ" [u]) ↔ LvlOk A u := by
  constructor
  · rintro ⟨k, hk, hs⟩
    simp only [toKLevel?, Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact ⟨k', hk', hs⟩
  · rintro ⟨k, hk, hs⟩
    exact ⟨.succ k, by simp [toKLevel?, hk], hs⟩

theorem lvlOk_max_iff {A : List KName} {u v : TTerm} :
    LvlOk A (.app "l-max" [u, v]) ↔ LvlOk A u ∧ LvlOk A v := by
  constructor
  · rintro ⟨k, hk, hs⟩
    simp only [toKLevel?] at hk
    cases hu : toKLevel? u with
    | none => simp [hu] at hk
    | some a =>
        cases hv : toKLevel? v with
        | none => simp [hu, hv] at hk
        | some b =>
            simp only [hu, hv, Option.some.injEq] at hk
            subst hk
            simp only [Level.paramsInScope, Bool.and_eq_true] at hs
            exact ⟨⟨a, hu, hs.1⟩, ⟨b, hv, hs.2⟩⟩
  · rintro ⟨⟨a, ha, hsa⟩, ⟨b, hb, hsb⟩⟩
    exact ⟨.max a b, by simp [toKLevel?, ha, hb], by simp [Level.paramsInScope, hsa, hsb]⟩

theorem lvlOk_imax_iff {A : List KName} {u v : TTerm} :
    LvlOk A (.app "l-imax" [u, v]) ↔ LvlOk A u ∧ LvlOk A v := by
  constructor
  · rintro ⟨k, hk, hs⟩
    simp only [toKLevel?] at hk
    cases hu : toKLevel? u with
    | none => simp [hu] at hk
    | some a =>
        cases hv : toKLevel? v with
        | none => simp [hu, hv] at hk
        | some b =>
            simp only [hu, hv, Option.some.injEq] at hk
            subst hk
            simp only [Level.paramsInScope, Bool.and_eq_true] at hs
            exact ⟨⟨a, hu, hs.1⟩, ⟨b, hv, hs.2⟩⟩
  · rintro ⟨⟨a, ha, hsa⟩, ⟨b, hb, hsb⟩⟩
    exact ⟨.imax a b, by simp [toKLevel?, ha, hb], by simp [Level.paramsInScope, hsa, hsb]⟩

theorem lvlOk_param_iff {A : List KName} {p : TTerm} :
    LvlOk A (.app "l-param" [p]) ↔ ∃ kp, toKName? p = some kp ∧ kp ∈ A := by
  constructor
  · rintro ⟨k, hk, hs⟩
    simp only [toKLevel?, Option.map_eq_some_iff] at hk
    obtain ⟨kp, hkp, rfl⟩ := hk
    simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at hs
    exact ⟨kp, hkp, hs⟩
  · rintro ⟨kp, hkp, hm⟩
    exact ⟨.param kp, by simp [toKLevel?, hkp], by simp [Level.paramsInScope, hm]⟩

/-- `lvl-mk-max` (`lmkm/*`) builds its output from its inputs. -/
theorem lvl_mk_max_scope {maxNat store} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {A : List KName} {u v r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-mk-max" [u, v, r]))
    (hu : LvlOk A u) (hv : LvlOk A v) : LvlOk A r := by
  obtain ⟨rl, hrM, inst, hi, hceq, _⟩ := inv3 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [16, 17, 18, 19]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart3] at hrM
  rcases hrM with rfl | rfl | rfl | rfl <;>
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
    cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    first
      | (rw [hce.2.2, ← hce.1]; exact hu)
      | (rw [hce.2.2, ← hce.2.1]; exact hv)
      | (rw [hce.2.2, ← hce.1, ← hce.2.1]; exact lvlOk_max_iff.mpr ⟨hu, hv⟩)

/-- `lvl-mk-succ` (`lmks/*`) builds its output from its input. -/
theorem lvl_mk_succ_scope {maxNat store} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {A : List KName} {u r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-mk-succ" [u, r])) (hu : LvlOk A u) :
    LvlOk A r := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-mk-succ" [u, r] => LvlOk A u → LvlOk A r
    | _ => True
  have hall : M Γ (.app "lvl-mk-succ" [u, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-mk-succ"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-mk-succ"
          · subst hh
            match args with
            | [u, r] =>
                intro hu
                obtain ⟨rl, hrM, hi⟩ := step3 hS hr hcj (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (ks := [14, 15]) (by decide)
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hrM
                dsimp only [ruleAt, lpRulesPart3] at hrM
                rcases hrM with rfl | rfl
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                  obtain ⟨rfl, rfl⟩ := hce
                  obtain ⟨hu1, hu2⟩ := lvlOk_max_iff.mp hu
                  exact lvl_mk_max_scope hS hΓ' hm (ih1 hΓ' hu1) (ih2 hΓ' hu2)
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  obtain ⟨rfl, rfl⟩ := hce
                  exact lvlOk_succ_iff.mpr hu
            | [] | [_] | _ :: _ :: _ :: _ => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ hu

/-- `lvl-norm-imax` (`lnim/*`) builds its output from its inputs. -/
theorem lvl_norm_imax_scope {maxNat store} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {A : List KName} {a b r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-norm-imax" [a, b, r]))
    (ha : LvlOk A a) (hb : LvlOk A b) : LvlOk A r := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-norm-imax" [a, b, r] => LvlOk A a → LvlOk A b → LvlOk A r
    | _ => True
  have hall : M Γ (.app "lvl-norm-imax" [a, b, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-norm-imax"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-norm-imax"
          · subst hh
            match args with
            | [a, b, r] =>
                intro ha hb
                obtain ⟨rl, hrM, hi⟩ := step3 hS hr hcj (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (ks := [20, 21, 22, 23, 24, 25, 26, 27]) (by decide)
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hrM
                dsimp only [ruleAt, lpRulesPart3] at hrM
                rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  rw [hce.2.2]; exact lvlOk_zero A
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
                  rw [inv_prem_nil hnil] at hps1
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hm
                  obtain ⟨rfl, rfl, rfl⟩ := hce
                  exact lvl_mk_max_scope hS hΓ' hm ha hb
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                  obtain ⟨rfl, rfl, rfl⟩ := hce
                  obtain ⟨hb1, hb2⟩ := lvlOk_max_iff.mp hb
                  exact lvl_mk_max_scope hS hΓ' hm (ih1 hΓ' ha hb1) (ih2 hΓ' ha hb2)
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                  obtain ⟨rfl, rfl, rfl⟩ := hce
                  obtain ⟨hb1, hb2⟩ := lvlOk_imax_iff.mp hb
                  exact lvl_mk_max_scope hS hΓ' hm (ih1 hΓ' ha hb2) (ih2 hΓ' hb1 hb2)
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  rw [hce.2.2, ← hce.2.1]; exact hb
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  rw [hce.2.2, ← hce.2.1]; exact hb
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  rw [hce.2.2, ← hce.2.1]; exact hb
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  obtain ⟨rfl, rfl, rfl⟩ := hce
                  exact lvlOk_imax_iff.mpr ⟨ha, hb⟩
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ ha hb

/-- `lvl-norm` (`lnorm/*`) mentions only the parameters of its input. -/
theorem lvl_norm_scope {maxNat store} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {A : List KName} {u r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-norm" [u, r])) (hu : LvlOk A u) :
    LvlOk A r := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-norm" [u, r] => LvlOk A u → LvlOk A r
    | _ => True
  have hall : M Γ (.app "lvl-norm" [u, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-norm"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-norm"
          · subst hh
            match args with
            | [u, r] =>
                intro hu
                obtain ⟨rl, hrM, hi⟩ := step3 hS hr hcj (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (ks := [28, 29, 30, 31, 32]) (by decide)
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hrM
                dsimp only [ruleAt, lpRulesPart3] at hrM
                rcases hrM with rfl | rfl | rfl | rfl | rfl
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  rw [hce.2]; exact lvlOk_zero A
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  rw [hce.2, ← hce.1]; exact hu
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                  dsimp only [PremHoldsCtx, M] at ih1
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 hm
                  obtain ⟨rfl, rfl⟩ := hce
                  exact lvl_mk_succ_scope hS hΓ' hm (ih1 hΓ' (lvlOk_succ_iff.mp hu))
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                  obtain ⟨rfl, rfl⟩ := hce
                  obtain ⟨hu1, hu2⟩ := lvlOk_max_iff.mp hu
                  exact lvl_mk_max_scope hS hΓ' hm (ih1 hΓ' hu1) (ih2 hΓ' hu2)
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                  obtain ⟨rfl, rfl⟩ := hce
                  obtain ⟨hu1, hu2⟩ := lvlOk_imax_iff.mp hu
                  exact lvl_norm_imax_scope hS hΓ' hm (ih1 hΓ' hu1) (ih2 hΓ' hu2)
            | [] | [_] | _ :: _ :: _ :: _ => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ hu

theorem lookupParam_scope {A : List KName} :
    ∀ {kps : List KName} {kus : List KLevel} {kp : KName},
      kus.length = kps.length → (∀ l ∈ kus, Level.paramsInScope A l = true) → kp ∈ kps ++ A →
      Level.paramsInScope A ((Level.lookupParam kp kps kus).getD (.param kp)) = true
  | [], [], kp, _, _, hm => by
      simp only [List.nil_append] at hm
      simp [Level.lookupParam, Level.paramsInScope, hm]
  | p :: ps, u :: us, kp, hlen, hus, hm => by
      simp only [Level.lookupParam]
      by_cases h : kp = p
      · subst h; simpa using hus u List.mem_cons_self
      · have hne : (kp == p) = false := by simpa using h
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        refine lookupParam_scope (by simpa using hlen)
          (fun l hl => hus l (List.mem_cons_of_mem _ hl)) ?_
        simp only [List.cons_append, List.mem_cons] at hm
        exact hm.resolve_left h
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen

/-- `lvl-subst` (`lsub/*`): substituting levels scoped by `A` for parameters keeps a level whose
other parameters lie in `A` scoped by `A`. -/
theorem lvl_subst_scope {maxNat store} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {A : List KName} {ps us u r : TTerm}
    {kps : List KName} {kus : List KLevel}
    (hps : toKNameList? ps = some kps) (hus : toKLevelList? us = some kus)
    (hlen : kus.length = kps.length) (hsc : ∀ l ∈ kus, Level.paramsInScope A l = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvl-subst" [ps, us, u, r]))
    (hu : LvlOk (kps ++ A) u) : LvlOk A r := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvl-subst" [ps, us, u, r] =>
        ∀ kps kus, toKNameList? ps = some kps → toKLevelList? us = some kus →
          kus.length = kps.length → (∀ l ∈ kus, Level.paramsInScope A l = true) →
          LvlOk (kps ++ A) u → LvlOk A r
    | _ => True
  have hall : M Γ (.app "lvl-subst" [ps, us, u, r]) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvl-subst"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvl-subst"
          · subst hh
            match args with
            | [ps, us, u, r] =>
                intro kps kus hps hus hlen hsc hu
                obtain ⟨rl, hrM, hi⟩ := step3 hS hr hcj (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (ks := [36, 37, 38, 39, 40]) (by decide)
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hrM
                dsimp only [ruleAt, lpRulesPart3] at hrM
                rcases hrM with rfl | rfl | rfl | rfl | rfl
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  rw [hce.2.2.2]; exact lvlOk_zero A
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
                  rw [inv_prem_nil hnil] at hps1
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  obtain ⟨kp, hkp, hmem⟩ := lvlOk_param_iff.mp hu
                  have hl := lvl_lkp_sound hS hΓ' hkp hps hus hm
                  exact ⟨_, hl, lookupParam_scope hlen hsc hmem⟩
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                  dsimp only [PremHoldsCtx, M] at ih1
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  exact lvl_mk_succ_scope hS hΓ' hm
                    (ih1 hΓ' kps kus hps hus hlen hsc (lvlOk_succ_iff.mp hu))
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  obtain ⟨hu1, hu2⟩ := lvlOk_max_iff.mp hu
                  exact lvl_mk_max_scope hS hΓ' hm (ih1 hΓ' kps kus hps hus hlen hsc hu1)
                    (ih2 hΓ' kps kus hps hus hlen hsc hu2)
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
                  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))
                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  obtain ⟨hu1, hu2⟩ := lvlOk_imax_iff.mp hu
                  exact lvl_norm_imax_scope hS hΓ' hm (ih1 hΓ' kps kus hps hus hlen hsc hu1)
                    (ih2 hΓ' kps kus hps hus hlen hsc hu2)
            | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ kps kus hps hus hlen hsc hu

/-- The level list decodes, and every parameter it mentions lies in `A`. -/
def LvlsOk (A : List KName) (ls : TTerm) : Prop :=
  ∃ kls, toKLevelList? ls = some kls ∧ ∀ l ∈ kls, Level.paramsInScope A l = true

theorem lvlsOk_nil (A : List KName) : LvlsOk A (.app "nil" []) :=
  ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩

theorem lvlsOk_cons_iff {A : List KName} {u ls : TTerm} :
    LvlsOk A (.app "cons" [u, ls]) ↔ LvlOk A u ∧ LvlsOk A ls := by
  constructor
  · rintro ⟨kls, hk, hs⟩
    simp only [toKLevelList?] at hk
    cases hu : toKLevel? u with
    | none => simp [hu] at hk
    | some a =>
        cases hls : toKLevelList? ls with
        | none => simp [hu, hls] at hk
        | some as =>
            simp only [hu, hls, Option.some.injEq] at hk
            subst hk
            exact ⟨⟨a, hu, hs a List.mem_cons_self⟩,
              ⟨as, hls, fun l hl => hs l (List.mem_cons_of_mem _ hl)⟩⟩
  · rintro ⟨⟨a, ha, hsa⟩, ⟨as, has, hsas⟩⟩
    refine ⟨a :: as, by simp [toKLevelList?, ha, has], fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | h
    · exact hsa
    · exact hsas l h

/-- `lvls-subst` (`lssub/*`), pointwise `lvl-subst`. -/
theorem lvls_subst_scope {maxNat store} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {A : List KName} {ps us ls ls' : TTerm}
    {kps : List KName} {kus : List KLevel}
    (hps : toKNameList? ps = some kps) (hus : toKLevelList? us = some kus)
    (hlen : kus.length = kps.length) (hsc : ∀ l ∈ kus, Level.paramsInScope A l = true)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "lvls-subst" [ps, us, ls, ls']))
    (hls : LvlsOk (kps ++ A) ls) : LvlsOk A ls' := by
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "lvls-subst" [ps, us, ls, ls'] =>
        toKNameList? ps = some kps → toKLevelList? us = some kus →
          LvlsOk (kps ++ A) ls → LvlsOk A ls'
    | _ => True
  have hall : M Γ (.app "lvls-subst" [ps, us, ls, ls']) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "lvls-subst"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "lvls-subst"
          · subst hh
            match args with
            | [ps, us, ls, ls'] =>
                intro hps hus hls
                obtain ⟨rl, hrM, hi⟩ := step3 hS hr hcj (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (ks := [41, 42]) (by decide)
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hrM
                dsimp only [ruleAt, lpRulesPart3] at hrM
                rcases hrM with rfl | rfl
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  rw [hce.2.2.2]; exact lvlsOk_nil A
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
                  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  dsimp only [PremHoldsCtx, M] at ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih2 hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  obtain ⟨hu, hrest⟩ := lvlsOk_cons_iff.mp hls
                  exact lvlsOk_cons_iff.mpr
                    ⟨lvl_subst_scope hS hΓ' hps hus hlen hsc hm hu, ih2 hΓ' hps hus hrest⟩
            | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => trivial
          · simp [hh]
      | _ => trivial) hd
  exact hall hΓ hps hus hls

/-! ## 6. Universe instantiation as `RawExpr`s -/

theorem paramsInScope_mono {A B : List KName} (hAB : ∀ n ∈ A, n ∈ B) :
    ∀ {l : KLevel}, Level.paramsInScope A l = true → Level.paramsInScope B l = true
  | .zero, _ => rfl
  | .succ l, h => paramsInScope_mono hAB (l := l) h
  | .max a b, h => by
      simp only [Level.paramsInScope, Bool.and_eq_true] at h ⊢
      exact ⟨paramsInScope_mono hAB h.1, paramsInScope_mono hAB h.2⟩
  | .imax a b, h => by
      simp only [Level.paramsInScope, Bool.and_eq_true] at h ⊢
      exact ⟨paramsInScope_mono hAB h.1, paramsInScope_mono hAB h.2⟩
  | .param n, h => by
      simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at h ⊢
      exact hAB n h

theorem exprLevelsInScope_mono {A B : List KName} (hAB : ∀ n ∈ A, n ∈ B) :
    ∀ {e : RawExpr}, exprLevelsInScope A e = true → exprLevelsInScope B e = true
  | .bvar _, h | .fvar _, h | .natLit _, h | .strLit _, h => h
  | .sort l, h => paramsInScope_mono hAB (l := l) h
  | .const _ ls, h => by
      simp only [exprLevelsInScope, List.all_eq_true] at h ⊢
      exact fun l hl => paramsInScope_mono hAB (h l hl)
  | .app f a, h | .lam _ f a _, h | .forallE _ f a _, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h ⊢
      exact ⟨exprLevelsInScope_mono hAB h.1, exprLevelsInScope_mono hAB h.2⟩
  | .letE _ t v b _, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h ⊢
      exact ⟨⟨exprLevelsInScope_mono hAB h.1.1, exprLevelsInScope_mono hAB h.1.2⟩,
        exprLevelsInScope_mono hAB h.2⟩
  | .proj _ _ s, h => exprLevelsInScope_mono hAB (e := s) h

theorem substLevelRaw_nil : ∀ l : KLevel, substLevelRaw [] [] l = l
  | .zero => rfl
  | .succ l => by simp [substLevelRaw, substLevelRaw_nil l]
  | .max a b => by simp [substLevelRaw, substLevelRaw_nil a, substLevelRaw_nil b]
  | .imax a b => by simp [substLevelRaw, substLevelRaw_nil a, substLevelRaw_nil b]
  | .param _ => by simp [substLevelRaw, Level.lookupParam]

theorem substLevelsRaw_nil : ∀ e : RawExpr, substLevelsRaw [] [] e = e
  | .bvar _ | .fvar _ | .natLit _ | .strLit _ => rfl
  | .sort l => by simp [substLevelsRaw, substLevelRaw_nil]
  | .const _ ls => by
      simp only [substLevelsRaw]
      rw [show substLevelRaw [] [] = id from funext substLevelRaw_nil, List.map_id]
  | .app f a => by simp [substLevelsRaw, substLevelsRaw_nil f, substLevelsRaw_nil a]
  | .lam _ t b _ => by simp [substLevelsRaw, substLevelsRaw_nil t, substLevelsRaw_nil b]
  | .forallE _ t b _ => by simp [substLevelsRaw, substLevelsRaw_nil t, substLevelsRaw_nil b]
  | .letE _ t v b _ => by
      simp [substLevelsRaw, substLevelsRaw_nil t, substLevelsRaw_nil v, substLevelsRaw_nil b]
  | .proj _ _ s => by simp [substLevelsRaw, substLevelsRaw_nil s]

theorem eval_substLevelRaw (ps : List KName) (us : List KLevel) (ρ : KName → Nat) :
    ∀ l : KLevel, Level.eval ρ (substLevelRaw ps us l) =
      Level.eval (fun n => Level.eval ρ ((Level.lookupParam n ps us).getD (.param n))) l
  | .zero => rfl
  | .succ l => by simp [substLevelRaw, Level.eval, eval_substLevelRaw ps us ρ l]
  | .max a b => by
      simp [substLevelRaw, Level.eval, eval_substLevelRaw ps us ρ a, eval_substLevelRaw ps us ρ b]
  | .imax a b => by
      simp [substLevelRaw, Level.eval, eval_substLevelRaw ps us ρ a, eval_substLevelRaw ps us ρ b]
  | .param n => by simp [substLevelRaw, Level.eval]

/-- The kernel's normalizing substitution and the plain one agree semantically. -/
theorem semEq_substParams_raw (ps : List KName) (us : List KLevel) (l : KLevel) :
    Level.SemEq (Level.substParams ps us l) (substLevelRaw ps us l) := fun ρ => by
  rw [eval_substParams, eval_substLevelRaw]

theorem levelListSemEq_of_forall2 {ps : List KName} {us : List KLevel} :
    ∀ {kls' kls : List KLevel}, Forall2 Level.SemEq kls' (kls.map (Level.substParams ps us)) →
      LevelListSemEq kls' (kls.map (substLevelRaw ps us))
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs =>
      .cons (fun ρ => (h ρ).trans (semEq_substParams_raw ps us _ ρ))
        (levelListSemEq_of_forall2 hs)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- A term `is-expr-var` accepts translates to an index. -/
theorem trTm_of_exprVar {ns : List Nat} {d : Nat} {x : TTerm} {R : RawExpr}
    (hx : (∀ u, x ≠ .app "Sort" [u]) ∧ (∀ c us, x ≠ .app "Const" [c, us]) ∧
      (∀ f a, x ≠ .app "App" [f, a]) ∧ (∀ d b, x ≠ .app "Lam" [d, b]) ∧
      (∀ d b, x ≠ .app "Pi" [d, b]) ∧ (∀ d v b, x ≠ .app "Let" [d, v, b]) ∧
      (∀ n, x ≠ .app "NatLit" [n]) ∧ (∀ s, x ≠ .app "StrLit" [s]) ∧
      (∀ I i s, x ≠ .app "Proj" [I, i, s]))
    (h : trTm ns d x = some R) : ∃ i, R = .bvar i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  unfold trTm at h
  split at h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  · obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, rfl⟩
  · exact (h1 _ rfl).elim
  · exact (h2 _ _ rfl).elim
  · exact (h3 _ _ rfl).elim
  · exact (h4 _ _ rfl).elim
  · exact (h5 _ _ rfl).elim
  · exact (h6 _ _ _ rfl).elim
  · exact (h7 _ rfl).elim
  · exact (h8 _ rfl).elim
  · exact (h9 _ _ _ rfl).elim
  · cases h

/-- The body a binder template `(x. ($b x))` stands for mentions no fresh name. -/
theorem namesOf_hoSW_eta {n bound i : Nat} {τ : HOSolution} (hwf : solWf n bound τ) (hi : i < n)
    {k : Nat} (hk : bound ≤ k) : k ∉ namesOf (hoSW τ 1 (.app "@apply" [.loc i, .bvar 0])) := by
  obtain ⟨v, hv, hlc, _, hnb, _, _⟩ := hwf i hi
  by_cases hlam : ∃ b, v = .lam b
  · obtain ⟨b, rfl⟩ := hlam
    have := hoSW_eta_lam (τ := τ) (i := i) hv
    simp only [hoSW, Term.lam.injEq] at this
    have h1 : hoSW τ 1 (.app "@apply" [.loc i, .bvar 0]) = b := this
    rw [h1]
    intro hm
    have := hnb k (by simpa [namesOf] using hm)
    omega
  · have hpeel : hoPeel 1 v = none := by
      cases v with
      | lam b => exact (hlam ⟨b, rfl⟩).elim
      | _ => rfl
    have hcl : hoClosedAt 0 v = true := by rwa [locallyClosed_eq_hoClosedAt] at hlc
    simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply, hv, List.length_cons,
      List.length_nil, hpeel, hoLift_closed 1 hcl]
    intro hm
    simp only [namesOf, namesOfList, List.append_nil] at hm
    have := hnb k hm
    omega

/-- **Instantiation.** A derived `inst-lvls ps us e e'` maps a translated term whose
parameters lie in `ps` to a translated term, scoped by `A`, that is level-equivalent to the
plain instantiation of `e`. -/
theorem inst_lvls_tr {maxNat store} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {A : List KName} {kps : List KName} {kus : List KLevel}
    (hlen : kus.length = kps.length) (hsc : ∀ l ∈ kus, Level.paramsInScope A l = true)
    {ps us e e' : TTerm} (hps : toKNameList? ps = some kps) (hus : toKLevelList? us = some kus)
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "inst-lvls" [ps, us, e, e'])) :
    ∀ {ns : List Nat} {R : RawExpr}, trTm ns 0 e = some R → exprLevelsInScope kps R = true →
      ∃ R', trTm ns 0 e' = some R' ∧ RawAlphaEq R' (substLevelsRaw kps kus R) ∧
        exprLevelsInScope A R' = true := by
  let P : TTerm → TTerm → TTerm → TTerm → Prop := fun ps us e e' =>
    toKNameList? ps = some kps → toKLevelList? us = some kus →
      ∀ {ns : List Nat} {R : RawExpr}, trTm ns 0 e = some R → exprLevelsInScope kps R = true →
        ∃ R', trTm ns 0 e' = some R' ∧ RawAlphaEq R' (substLevelsRaw kps kus R) ∧
          exprLevelsInScope A R' = true
  let M : TCtx → TTerm → Prop := fun Γ j =>
    CtxOnlyFamHeads Γ →
    match j with
    | .app "inst-lvls" [ps, us, e, e'] => P ps us e e'
    | _ => True
  have hall : M Γ (.app "inst-lvls" [ps, us, e, e']) := sderivable_ind_ctx (M := M)
    (fun Γ' f j hm hΓ' => by
      cases j with
      | app h args =>
          by_cases hh : h = "inst-lvls"
          · subst hh; exact (not_mem_ctx_of_head hΓ' (by decide) hm).elim
          · simp [hh]
      | _ => trivial)
    (fun Γ' inst hr hp hhold hΓ' => by
      cases hcj : inst.concl with
      | app h args =>
          by_cases hh : h = "inst-lvls"
          · subst hh
            match args with
            | [ps, us, e, e'] =>
                intro hps hus ns R hR hRs
                obtain ⟨rl, hrM, hi⟩ := step_part4 hS hr hcj (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (ks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (by decide)
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hrM
                dsimp only [ruleAt, lpRulesPart4] at hrM
                rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  simp only [toKNameList?, Option.some.injEq] at hps
                  simp only [toKLevelList?, Option.some.injEq] at hus
                  subst hps; subst hus
                  refine ⟨R, hR, by rw [substLevelsRaw_nil]; exact RawAlphaEq.refl R, ?_⟩
                  exact exprLevelsInScope_mono (fun _ h => (List.not_mem_nil h).elim) hRs
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                  rw [inv_prem_nil hnil] at hps1
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  simp only [trTm] at hR
                  obtain ⟨ku, hku, rfl⟩ := Option.map_eq_some_iff.mp hR
                  simp only [exprLevelsInScope] at hRs
                  obtain ⟨kr, hkr, hsem⟩ := lvl_subst_sound hS hΓ' hps hus hku hm
                  obtain ⟨kr', hkr', hkrs⟩ := lvl_subst_scope hS hΓ' hps hus hlen hsc hm
                    ⟨ku, hku, paramsInScope_mono (fun n hn => List.mem_append_left _ hn) hRs⟩
                  rw [hkr] at hkr'; cases hkr'
                  refine ⟨.sort kr, by simp [trTm, hkr], ?_, hkrs⟩
                  simp only [substLevelsRaw]
                  exact .sort _ _ (fun ρ => (hsem ρ).trans (semEq_substParams_raw kps kus ku ρ))
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                  rw [inv_prem_nil hnil] at hps1
                  have hm := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  simp only [trTm] at hR
                  cases hc : toKName? (hoSWKey τ 0 (.vLocal 4)) with
                  | none => simp [hc] at hR
                  | some kc =>
                      cases hls : toKLevelList? (hoSWKey τ 0 (.vLocal 2)) with
                      | none => simp [hc, hls] at hR
                      | some kls =>
                          simp only [hc, hls, bind, Option.bind, pure, Option.some.injEq] at hR
                          subst hR
                          simp only [exprLevelsInScope, List.all_eq_true] at hRs
                          obtain ⟨kls', hkls', hsem⟩ := lvls_subst_sound hS hΓ' hps hus hls hm
                          obtain ⟨kls'', hkls'', hscs⟩ := lvls_subst_scope hS hΓ' hps hus hlen hsc hm
                            ⟨kls, hls, fun l hl =>
                              paramsInScope_mono (fun n hn => List.mem_append_left _ hn) (hRs l hl)⟩
                          rw [hkls'] at hkls''; cases hkls''
                          refine ⟨.const kc kls', by simp [trTm, hc, hkls'], ?_, ?_⟩
                          · simp only [substLevelsRaw]
                            exact .const kc _ _ (levelListSemEq_of_forall2 hsem)
                          · simp only [exprLevelsInScope, List.all_eq_true]; exact hscs
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  simp only [trTm] at hR
                  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hR
                  exact ⟨.natLit m, by simp [trTm, hm], by simp only [substLevelsRaw]; exact .natLit m,
                    rfl⟩
                · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  simp only [trTm] at hR
                  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hR
                  exact ⟨.strLit (String.ofList m), by simp [trTm, hm],
                    by simp only [substLevelsRaw]; exact .strLit _, rfl⟩
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                  rw [inv_prem_nil hnil] at hps1
                  have hv := sprem_req (hp _ (hps1 ▸ List.mem_cons_self))
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hv
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  obtain ⟨i, rfl⟩ := trTm_of_exprVar (is_expr_var_sound hS hΓ' hv) hR
                  exact ⟨.bvar i, hR, by simp only [substLevelsRaw]; exact .bvar i, rfl⟩
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                  obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp2
                  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  dsimp only [PremHoldsCtx, M] at ih1 ih2
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  simp only [trTm] at hR
                  cases hf : trTm ns 0 (hoSWKey τ 0 (.vLocal 2)) with
                  | none => simp [hf] at hR
                  | some F =>
                      cases ha : trTm ns 0 (hoSWKey τ 0 (.vLocal 4)) with
                      | none => simp [hf, ha] at hR
                      | some Aa =>
                          simp only [hf, ha, bind, Option.bind, pure, Option.some.injEq] at hR
                          subst hR
                          simp only [exprLevelsInScope, Bool.and_eq_true] at hRs
                          obtain ⟨F', hf', hF', hsF⟩ := ih1 hΓ' hps hus hf hRs.1
                          obtain ⟨A', ha', hA', hsA⟩ := ih2 hΓ' hps hus ha hRs.2
                          refine ⟨.app F' A', by simp [trTm, hf', ha'], ?_, ?_⟩
                          · simp only [substLevelsRaw]; exact .app hF' hA'
                          · simp [exprLevelsInScope, hsF, hsA]
                · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                  obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                  have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                  dsimp only [PremHoldsCtx, M] at ihd
                  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp2
                    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                  have hc : ps = hoSW τ 0 (.loc 0) ∧ us = hoSW τ 0 (.loc 1) ∧
                      e = .app "Lam" [hoSW τ 0 (.loc 2),
                        .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))] ∧
                      e' = .app "Lam" [hoSW τ 0 (.loc 3),
                        .lam (hoSW τ 1 (.app "@apply" [.loc 6, .bvar 0]))] := by
                    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                    exact hce
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
                  simp only [List.map_cons, List.map_nil] at ihd
                  simp only [trTm] at hR
                  cases hd0 : trTm ns 0 (hoSW τ 0 (.loc 2)) with
                  | none => simp [hd0] at hR
                  | some Rd =>
                      cases hb0 : trTm ns (0 + 1) (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0])) with
                      | none => simp [hd0, hb0] at hR
                      | some Rb =>
                          simp only [hd0, hb0, bind, Option.bind, pure, Option.some.injEq] at hR
                          subst hR
                          simp only [exprLevelsInScope, Bool.and_eq_true] at hRs
                          obtain ⟨Rd', hd', hRd', hsd'⟩ := ihd hΓ' hps hus hd0 hRs.1
                          obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
                          have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
                          have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
                          have hb := hL k hbk hkL'
                          dsimp only [M] at hb
                          simp only [List.map_cons, List.map_nil] at hb
                          rw [hoSW_updLoc_ne (by decide : 0 ≠ 4), hoSW_updLoc_ne (by decide : 1 ≠ 4),
                            ← openLam_hoSW_eta_updLoc τ (by decide : 5 ≠ 4),
                            ← openLam_hoSW_eta_updLoc τ (by decide : 6 ≠ 4)] at hb
                          have hkb := namesOf_hoSW_eta hwf (by decide) hbk (i := 5)
                          have hkb' := namesOf_hoSW_eta hwf (by decide) hbk (i := 6)
                          obtain ⟨Rb', hb', hRb', hsb'⟩ := hb hΓ' hps hus
                            ((trTm_open_iff hkb hkns).mpr hb0) hRs.2
                          have hb'' := (trTm_open_iff hkb' hkns).mp hb'
                          refine ⟨.lam an Rd' Rb' biD, ?_, ?_, ?_⟩
                          · simp only [trTm, hd', hb'', bind, Option.bind, pure]
                          · simp only [substLevelsRaw]; exact .lam _ _ _ _ hRd' hRb'
                          · simp [exprLevelsInScope, hsd', hsb']
                · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                  obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                  have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                  dsimp only [PremHoldsCtx, M] at ihd
                  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp2
                    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
                  have hc : ps = hoSW τ 0 (.loc 0) ∧ us = hoSW τ 0 (.loc 1) ∧
                      e = .app "Pi" [hoSW τ 0 (.loc 2),
                        .lam (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0]))] ∧
                      e' = .app "Pi" [hoSW τ 0 (.loc 3),
                        .lam (hoSW τ 1 (.app "@apply" [.loc 6, .bvar 0]))] := by
                    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                    exact hce
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
                  simp only [List.map_cons, List.map_nil] at ihd
                  simp only [trTm] at hR
                  cases hd0 : trTm ns 0 (hoSW τ 0 (.loc 2)) with
                  | none => simp [hd0] at hR
                  | some Rd =>
                      cases hb0 : trTm ns (0 + 1) (hoSW τ 1 (.app "@apply" [.loc 5, .bvar 0])) with
                      | none => simp [hd0, hb0] at hR
                      | some Rb =>
                          simp only [hd0, hb0, bind, Option.bind, pure, Option.some.injEq] at hR
                          subst hR
                          simp only [exprLevelsInScope, Bool.and_eq_true] at hRs
                          obtain ⟨Rd', hd', hRd', hsd'⟩ := ihd hΓ' hps hus hd0 hRs.1
                          obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
                          have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
                          have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
                          have hb := hL k hbk hkL'
                          dsimp only [M] at hb
                          simp only [List.map_cons, List.map_nil] at hb
                          rw [hoSW_updLoc_ne (by decide : 0 ≠ 4), hoSW_updLoc_ne (by decide : 1 ≠ 4),
                            ← openLam_hoSW_eta_updLoc τ (by decide : 5 ≠ 4),
                            ← openLam_hoSW_eta_updLoc τ (by decide : 6 ≠ 4)] at hb
                          have hkb := namesOf_hoSW_eta hwf (by decide) hbk (i := 5)
                          have hkb' := namesOf_hoSW_eta hwf (by decide) hbk (i := 6)
                          obtain ⟨Rb', hb', hRb', hsb'⟩ := hb hΓ' hps hus
                            ((trTm_open_iff hkb hkns).mpr hb0) hRs.2
                          have hb'' := (trTm_open_iff hkb' hkns).mp hb'
                          refine ⟨.forallE an Rd' Rb' biD, ?_, ?_, ?_⟩
                          · simp only [trTm, hd', hb'', bind, Option.bind, pure]
                          · simp only [substLevelsRaw]; exact .forallE _ _ _ _ hRd' hRb'
                          · simp [exprLevelsInScope, hsd', hsb']
                · obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                  obtain ⟨ps1, hps1, hp2⟩ := inv_prem_atom hp1
                  obtain ⟨ps2, hps2, hp3⟩ := inv_prem_atom hp2
                  have ihd := hhold _ (hps1 ▸ List.mem_cons_self)
                  have ihv := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_self))
                  dsimp only [PremHoldsCtx, M] at ihd ihv
                  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hp3
                    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _
                      (hps2 ▸ List.mem_cons_of_mem _ hq)))
                  have hc : ps = hoSW τ 0 (.loc 0) ∧ us = hoSW τ 0 (.loc 1) ∧
                      e = .app "Let" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 4),
                        .lam (hoSW τ 1 (.app "@apply" [.loc 7, .bvar 0]))] ∧
                      e' = .app "Let" [hoSW τ 0 (.loc 3), hoSW τ 0 (.loc 5),
                        .lam (hoSW τ 1 (.app "@apply" [.loc 8, .bvar 0]))] := by
                    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
                    exact hce
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
                  simp only [List.map_cons, List.map_nil] at ihd ihv
                  simp only [trTm] at hR
                  cases hd0 : trTm ns 0 (hoSW τ 0 (.loc 2)) with
                  | none => simp [hd0] at hR
                  | some Rd =>
                      cases hv0 : trTm ns 0 (hoSW τ 0 (.loc 4)) with
                      | none => simp [hd0, hv0] at hR
                      | some Rv =>
                          cases hb0 : trTm ns (0 + 1) (hoSW τ 1 (.app "@apply" [.loc 7, .bvar 0])) with
                          | none => simp [hd0, hv0, hb0] at hR
                          | some Rb =>
                              simp only [hd0, hv0, hb0, bind, Option.bind, pure,
                                Option.some.injEq] at hR
                              subst hR
                              simp only [exprLevelsInScope, Bool.and_eq_true] at hRs
                              obtain ⟨Rd', hd', hRd', hsd'⟩ := ihd hΓ' hps hus hd0 hRs.1.1
                              obtain ⟨Rv', hv', hRv', hsv'⟩ := ihv hΓ' hps hus hv0 hRs.1.2
                              obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
                              have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
                              have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
                              have hb := hL k hbk hkL'
                              dsimp only [M] at hb
                              simp only [List.map_cons, List.map_nil] at hb
                              rw [hoSW_updLoc_ne (by decide : 0 ≠ 6),
                                hoSW_updLoc_ne (by decide : 1 ≠ 6),
                                ← openLam_hoSW_eta_updLoc τ (by decide : 7 ≠ 6),
                                ← openLam_hoSW_eta_updLoc τ (by decide : 8 ≠ 6)] at hb
                              have hkb := namesOf_hoSW_eta hwf (by decide) hbk (i := 7)
                              have hkb' := namesOf_hoSW_eta hwf (by decide) hbk (i := 8)
                              obtain ⟨Rb', hb', hRb', hsb'⟩ := hb hΓ' hps hus
                                ((trTm_open_iff hkb hkns).mpr hb0) hRs.2
                              have hb'' := (trTm_open_iff hkb' hkns).mp hb'
                              refine ⟨.letE an Rd' Rv' Rb' false, ?_, ?_, ?_⟩
                              · simp only [trTm, hd', hv', hb'', bind, Option.bind, pure]
                              · simp only [substLevelsRaw]; exact .letE _ _ _ _ hRd' hRv' hRb'
                              · simp [exprLevelsInScope, hsd', hsv', hsb']
                · obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
                  cases hcs; rw [hcj] at hce
                  obtain ⟨_, hp1⟩ := inv_prem_neq hpi
                  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hp1
                  rw [inv_prem_nil hnil] at hps1
                  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
                  dsimp only [PremHoldsCtx, M] at ih1
                  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
                    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hce
                  simp only [trTm] at hR
                  cases hI : toKName? (hoSWKey τ 0 (.vLocal 4)) with
                  | none => simp [hI] at hR
                  | some kI =>
                      cases hix : toNat? (hoSWKey τ 0 (.vLocal 5)) with
                      | none => simp [hI, hix] at hR
                      | some ki =>
                          cases hs0 : trTm ns 0 (hoSWKey τ 0 (.vLocal 2)) with
                          | none => simp [hI, hix, hs0] at hR
                          | some Rs =>
                              simp only [hI, hix, hs0, bind, Option.bind, pure,
                                Option.some.injEq] at hR
                              subst hR
                              simp only [exprLevelsInScope] at hRs
                              obtain ⟨Rs', hs', hRs', hss'⟩ := ih1 hΓ' hps hus hs0 hRs
                              refine ⟨.proj kI ki Rs', by simp [trTm, hI, hix, hs'], ?_, ?_⟩
                              · simp only [substLevelsRaw]; exact .proj _ _ hRs'
                              · simpa [exprLevelsInScope] using hss'
            | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => trivial
          · simp [hh]
      | _ => trivial) hd
  intro ns R hR hRs
  exact hall hΓ hps hus hR hRs

/-- With no universe parameters, `inst-lvls` is the identity (`ilvl/nil` is its only rule). -/
theorem inst_lvls_nil {maxNat store} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {us e e' : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ
      (.app "inst-lvls" [.app "nil" [], us, e, e'])) : e' = e := by
  obtain ⟨rl, hrM, inst, hi, hceq, _⟩ := inv_part4 hS hΓ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (by decide) hd
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hrM
  dsimp only [ruleAt, lpRulesPart4] at hrM
  rcases hrM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, τ, bound, _, hcs, _, _, hce⟩ := hi
    cases hcs; rw [hceq] at hce
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact hce.2.2.trans hce.2.1.symm
  all_goals
    obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
    cases hcs; rw [hceq] at hce
    obtain ⟨hne, _⟩ := inv_prem_neq hpi
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
    exact absurd hce.1.symm (hoDiffers_neq_loc_const hwf (by decide) (by decide) hne)

theorem toKNameList?_eq_nil {t : TTerm} (h : toKNameList? t = some []) : t = .app "nil" [] := by
  unfold toKNameList? at h
  split at h
  · rfl
  · split at h <;> simp at h
  · cases h

theorem length_of_toKLevelList? {t : TTerm} {ls : List KLevel} {xs : List TTerm}
    (h : toKLevelList? t = some ls) (hx : toTList? t = some xs) : xs.length = ls.length := by
  induction t using toKLevelList?.induct generalizing ls xs with
  | case1 =>
      simp only [toKLevelList?, Option.some.injEq] at h
      simp only [toTList?, Option.some.injEq] at hx
      subst h; subst hx; rfl
  | case2 x xs' l ls' hxs hx' ih =>
      simp only [toKLevelList?, hx', hxs, Option.some.injEq] at h
      subst h
      simp only [toTList?, Option.map_eq_some_iff] at hx
      obtain ⟨ys, hys, rfl⟩ := hx
      simp [ih hxs hys]
  | case3 x xs' hno _ =>
      exfalso; revert h
      simp only [toKLevelList?]
      intro h; cases h
  | case4 t h1 h2 =>
      exfalso; revert h
      unfold toKLevelList?
      split <;> simp_all

theorem length_of_toKNameList? {t : TTerm} {ns : List KName} {xs : List TTerm}
    (h : toKNameList? t = some ns) (hx : toTList? t = some xs) : xs.length = ns.length := by
  induction t using toKNameList?.induct generalizing ns xs with
  | case1 =>
      simp only [toKNameList?, Option.some.injEq] at h
      simp only [toTList?, Option.some.injEq] at hx
      subst h; subst hx; rfl
  | case2 x xs' n ns' hxs hx' ih =>
      simp only [toKNameList?, hx', hxs, Option.some.injEq] at h
      subst h
      simp only [toTList?, Option.map_eq_some_iff] at hx
      obtain ⟨ys, hys, rfl⟩ := hx
      simp [ih hxs hys]
  | case3 x xs' hno _ =>
      exfalso; revert h
      simp only [toKNameList?]
      intro h; cases h
  | case4 t h1 h2 =>
      exfalso; revert h
      unfold toKNameList?
      split <;> simp_all

/-- A closed term reads the same over any eigenvariables. -/
theorem trTm_nil_any {ns : List Nat} :
    ∀ (e : Nat) (t : TTerm) (R : RawExpr), trTm [] e t = some R → trTm ns e t = some R := by
  intro e t
  induction e, t using trTm.induct with
  | case1 e i hi => intro R h; simpa [trTm, hi] using h
  | case2 e i hi => intro R h; simp [trTm, hi] at h
  | case3 e k => intro R h; simp [trTm] at h
  | case4 e u => intro R h; simpa [trTm] using h
  | case5 e c us => intro R h; simpa [trTm] using h
  | case6 e f a ihf iha =>
      intro R h
      simp only [trTm] at h ⊢
      cases hf : trTm [] e f with
      | none => simp [hf] at h
      | some F =>
          cases ha : trTm [] e a with
          | none => simp [hf, ha] at h
          | some Aa => simp only [hf, ha, ihf F hf, iha Aa ha] at h ⊢; exact h
  | case7 e A b ihA ihb =>
      intro R h
      simp only [trTm] at h ⊢
      cases hA : trTm [] e A with
      | none => simp [hA] at h
      | some RA =>
          cases hb : trTm [] (e + 1) b with
          | none => simp [hA, hb] at h
          | some Rb => simp only [hA, hb, ihA RA hA, ihb Rb hb] at h ⊢; exact h
  | case8 e A b ihA ihb =>
      intro R h
      simp only [trTm] at h ⊢
      cases hA : trTm [] e A with
      | none => simp [hA] at h
      | some RA =>
          cases hb : trTm [] (e + 1) b with
          | none => simp [hA, hb] at h
          | some Rb => simp only [hA, hb, ihA RA hA, ihb Rb hb] at h ⊢; exact h
  | case9 e A v b ihA ihv ihb =>
      intro R h
      simp only [trTm] at h ⊢
      cases hA : trTm [] e A with
      | none => simp [hA] at h
      | some RA =>
          cases hv : trTm [] e v with
          | none => simp [hA, hv] at h
          | some RV =>
              cases hb : trTm [] (e + 1) b with
              | none => simp [hA, hv, hb] at h
              | some Rb =>
                  simp only [hA, hv, hb, ihA RA hA, ihv RV hv, ihb Rb hb] at h ⊢; exact h
  | case10 e n => intro R h; simpa [trTm] using h
  | case11 e cs => intro R h; simpa [trTm] using h
  | case12 e I i s ihs =>
      intro R h
      simp only [trTm] at h ⊢
      cases hs : trTm [] e s with
      | none => simp [hs] at h
      | some RS => simp only [hs, ihs RS hs] at h ⊢; exact h
  | case13 t e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      intro R h
      rw [trTm_none_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11] at h
      cases h

/-! ## 7. The environment, the scope, and what a derived conversion means -/

/-- The signature `s` that a store fact or a scoped context entry gives the constant `c` is the
environment's entry for it: the same universe parameters, the translated type, scoped by those
parameters, and a recorded safety at least as strict as the entry's. -/
def SigSim (E : RawEnv) (c s : TTerm) : Prop :=
  ∃ kc ci ps T csaf, toKName? c = some kc ∧ E.lookup kc = some ci ∧
    s = .app "sig" [ps, T, csaf] ∧ toKNameList? ps = some ci.levelParams ∧
    trTm [] 0 T = some ci.type ∧ exprLevelsInScope ci.levelParams ci.type = true ∧
    (ci.isUnsafe = true → csaf = .app "s-unsafe" []) ∧
    (ci.isPartial = true → csaf = .app "s-partial" [])

/-- The definition `info` that a store fact gives `c` is the environment entry's unfolding. -/
def DefSim (E : RawEnv) (c info : TTerm) : Prop :=
  ∃ kc ci ps val h V, toKName? c = some kc ∧ E.lookup kc = some ci ∧
    info = .app "def-info" [ps, val, h] ∧ ci.deltaValue? = some V ∧ trTm [] 0 val = some V ∧
    exprLevelsInScope ci.levelParams V = true

/-- The kernel store's signatures and definitions are those of the environment `E`. -/
structure StoreSim (store : TTerm → Prop) (E : RawEnv) : Prop where
  sig : ∀ {c s : TTerm}, store (.app "env-sig" [c, s]) → SigSim E c s
  defn : ∀ {c info : TTerm}, store (.app "env-def" [c, info]) → DefSim E c info

/-- The scoped context of a conversion: only family assumptions, universe parameters among
`kps`, the checking safety `safety`, and inductive signatures in scope that are those of `E`. -/
structure ConvCtx (E : RawEnv) (kps : List KName) (safety : Safety) (Γ : TCtx) : Prop where
  fam : CtxOnlyFamHeads Γ
  lparams : CtxLParamsIn kps Γ
  safety : ∀ {f : String} {s : TTerm},
    (f, .app "cur-safety" [.app "unit" [], s]) ∈ Γ → toSafety? s = some safety
  tmpSig : ∀ {f : String} {c s : TTerm}, (f, .app "tmp-sig" [c, s]) ∈ Γ → SigSim E c s

theorem lpFamHead_local : lpFamHead "Local" = "local-decl" := rfl

theorem ConvCtx.push_local {E : RawEnv} {kps : List KName} {safety : Safety} {Γ : TCtx}
    (h : ConvCtx E kps safety Γ) (x dcl : TTerm) :
    ConvCtx E kps safety (("Local", .app "local-decl" [x, dcl]) :: Γ) where
  fam := ctxOnlyFamHeads_cons (fam := "Local") h.fam (by decide)
  lparams := ctxLParamsIn_cons_other (by decide) h.lparams
  safety := by
    intro f s hm
    rcases List.mem_cons.mp hm with heq | htl
    · simp at heq
    · exact h.safety htl
  tmpSig := by
    intro f c s hm
    rcases List.mem_cons.mp hm with heq | htl
    · simp at heq
    · exact h.tmpSig htl

theorem toSafety?_inj_safe {s : TTerm} (h : toSafety? s = some .safe) : s = .app "s-safe" [] := by
  unfold toSafety? at h
  split at h <;> first | rfl | cases h

theorem constAllowed_of {ci : RawConstInfo} {csaf saf : TTerm} {safety : Safety}
    (hu : ci.isUnsafe = true → csaf = .app "s-unsafe" [])
    (hp : ci.isPartial = true → csaf = .app "s-partial" [])
    (hok : csaf = .app "s-safe" [] ∨
      (csaf = .app "s-partial" [] ∧ saf ≠ .app "s-safe" []) ∨
      (csaf = .app "s-unsafe" [] ∧ saf = .app "s-unsafe" []))
    (hsaf : toSafety? saf = some safety) : constAllowed safety ci := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := hu h
    rcases hok with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hc] at h1; simp at h1
    · rw [hc] at h1; simp at h1
    · rw [h2] at hsaf; simp only [toSafety?, Option.some.injEq] at hsaf; exact hsaf.symm
  · have hc := hp h
    rcases hok with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [hc] at h1; simp at h1
    · intro hs; subst hs; exact h2 (toSafety?_inj_safe hsaf)
    · rw [hc] at h1; simp at h1

/-- Level-equivalent instantiations of a universe-polymorphic constant's type and value are
convertible. A well-formed environment has this property by level-equivalence invariance of the
typed judgment; with level-normalizing instantiation (`inst-lvls`) it is exactly what the
conversion rules for constants need. -/
structure PolyInstConv (ext : Bool) (pg : ProjGuardPolicy) (E : RawEnv) (eqs : RawDefEq → Prop)
    (kps : List KName) (safety : Safety) : Prop where
  type : ∀ {Γ : List RawLocalDecl} {c : KName} {ci : RawConstInfo} {ls : List KLevel}
    {T : RawExpr}, E.lookup c = some ci → constAllowed safety ci → ci.levelParams ≠ [] →
    (∀ l ∈ ls, Level.paramsInScope kps l = true) → ls.length = ci.levelParams.length →
    RawAlphaEq T (substLevelsRaw ci.levelParams ls ci.type) → exprLevelsInScope kps T = true →
    ∃ u, TypedDefEq ext pg E eqs kps safety Γ (substLevelsRaw ci.levelParams ls ci.type) T (.sort u)
  value : ∀ {Γ : List RawLocalDecl} {c : KName} {ci : RawConstInfo} {val : RawExpr}
    {ls : List KLevel} {V : RawExpr}, E.lookup c = some ci → constAllowed safety ci →
    ci.levelParams ≠ [] → ci.deltaValue? = some val →
    (∀ l ∈ ls, Level.paramsInScope kps l = true) → ls.length = ci.levelParams.length →
    RawAlphaEq V (substLevelsRaw ci.levelParams ls val) → exprLevelsInScope kps V = true →
    TypedDefEq ext pg E eqs kps safety Γ (substLevelsRaw ci.levelParams ls val) V
      (substLevelsRaw ci.levelParams ls ci.type)

/-- Every universe-monomorphic environment has the property vacuously. -/
theorem PolyInstConv.of_monomorphic {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hmono : ∀ c ci, E.lookup c = some ci → ci.levelParams = []) :
    PolyInstConv ext pg E eqs kps safety where
  type hc _ hne := (hne (hmono _ _ hc)).elim
  value hc _ hne := (hne (hmono _ _ hc)).elim

/-- The laws §4g transcribes, as closure properties of a judgment `J` over `RawExpr` contexts and
terms: the constructors of `TypedDefEq` it uses, and, for universe-polymorphic constants, that a
level-equivalent instantiation converts with the plain one. -/
structure ConvLaws (ext : Bool) (E : RawEnv) (kps : List KName) (safety : Safety)
    (J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop) : Prop where
  bvar : ∀ {Γ i A}, LocalTyLookup Γ i A → J Γ (.bvar i) (.bvar i) A
  symm : ∀ {Γ e₁ e₂ A}, J Γ e₁ e₂ A → J Γ e₂ e₁ A
  trans : ∀ {Γ e₁ e₂ e₃ A}, J Γ e₁ e₂ A → J Γ e₂ e₃ A → J Γ e₁ e₃ A
  sortDF : ∀ {Γ l l'}, Level.paramsInScope kps l = true → Level.paramsInScope kps l' = true →
    Level.SemEq l l' → J Γ (.sort l) (.sort l') (.sort (.succ l))
  constDF : ∀ {Γ c ci ls ls'}, E.lookup c = some ci → constAllowed safety ci →
    exprLevelsInScope ci.levelParams ci.type = true →
    (∀ l ∈ ls, Level.paramsInScope kps l = true) → (∀ l ∈ ls', Level.paramsInScope kps l = true) →
    ls.length = ci.levelParams.length → LevelListSemEq ls ls' →
    J Γ (.const c ls) (.const c ls') (substLevelsRaw ci.levelParams ls ci.type)
  appDF : ∀ {Γ n bi f f' a a' A B}, J Γ f f' (.forallE n A B bi) → J Γ a a' A →
    J Γ (.app f a) (.app f' a') (B.inst1 a 0)
  lamDF : ∀ {Γ n₁ n₂ bi₁ bi₂ A A' u body body' B}, J Γ A A' (.sort u) →
    J (.cdecl A :: Γ) body body' B →
    J Γ (.lam n₁ A body bi₁) (.lam n₂ A' body' bi₂) (.forallE n₁ A B bi₁)
  forallEDF : ∀ {Γ n₁ n₂ bi₁ bi₂ A A' u body body' v}, J Γ A A' (.sort u) →
    J (.cdecl A :: Γ) body body' (.sort v) →
    J Γ (.forallE n₁ A body bi₁) (.forallE n₂ A' body' bi₂) (.sort (.imax u v))
  defeqDF : ∀ {Γ A B u e₁ e₂}, J Γ A B (.sort u) → J Γ e₁ e₂ A → J Γ e₁ e₂ B
  beta : ∀ {Γ n bi A e e' B}, J (.cdecl A :: Γ) e e B → J Γ e' e' A →
    J Γ (.app (.lam n A e bi) e') (e.inst1 e' 0) (B.inst1 e' 0)
  eta : ∀ {Γ n bi A B e}, J Γ e e (.forallE n A B bi) →
    J Γ (.lam n A (.app (e.lift 1 0) (.bvar 0)) bi) e (.forallE n A B bi)
  proofIrrel : ∀ {Γ p h h'}, J Γ p p (.sort .zero) → J Γ h h p → J Γ h' h' p → J Γ h h' p
  delta : ∀ {Γ c ci val ls}, E.lookup c = some ci → constAllowed safety ci →
    ci.deltaValue? = some val → exprLevelsInScope ci.levelParams ci.type = true →
    exprLevelsInScope ci.levelParams val = true → (∀ l ∈ ls, Level.paramsInScope kps l = true) →
    ls.length = ci.levelParams.length →
    J Γ (.const c ls) (substLevelsRaw ci.levelParams ls val) (substLevelsRaw ci.levelParams ls ci.type)
  bvarZeta : ∀ {Γ i val ty}, ext = true → LocalValLookup Γ i val ty → J Γ (.bvar i) val ty
  zeta : ∀ {Γ n nd A v b B}, ext = true → J Γ v v A → J (.ldecl A v :: Γ) b b B →
    J Γ (.letE n A v b nd) (b.inst1 v 0) (B.inst1 v 0)
  instType : ∀ {Γ : List RawLocalDecl} {c : KName} {ci : RawConstInfo} {ls : List KLevel}
    {T e₁ e₂ : RawExpr}, E.lookup c = some ci → constAllowed safety ci → ci.levelParams ≠ [] →
    exprLevelsInScope ci.levelParams ci.type = true →
    (∀ l ∈ ls, Level.paramsInScope kps l = true) → ls.length = ci.levelParams.length →
    RawAlphaEq T (substLevelsRaw ci.levelParams ls ci.type) → exprLevelsInScope kps T = true →
    J Γ e₁ e₂ (substLevelsRaw ci.levelParams ls ci.type) → J Γ e₁ e₂ T
  instValue : ∀ {Γ : List RawLocalDecl} {c : KName} {ci : RawConstInfo} {val : RawExpr}
    {ls : List KLevel} {V e : RawExpr}, E.lookup c = some ci → constAllowed safety ci →
    ci.levelParams ≠ [] → ci.deltaValue? = some val →
    exprLevelsInScope ci.levelParams val = true →
    (∀ l ∈ ls, Level.paramsInScope kps l = true) → ls.length = ci.levelParams.length →
    RawAlphaEq V (substLevelsRaw ci.levelParams ls val) → exprLevelsInScope kps V = true →
    J Γ e (substLevelsRaw ci.levelParams ls val) (substLevelsRaw ci.levelParams ls ci.type) →
    J Γ e V (substLevelsRaw ci.levelParams ls ci.type)

/-- `TypedDefEq` has the laws, given level-equivalence of polymorphic instantiations. -/
theorem ConvLaws.ofTypedDefEq {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv}
    {eqs : RawDefEq → Prop} {kps : List KName} {safety : Safety}
    (hpoly : PolyInstConv ext pg E eqs kps safety) :
    ConvLaws ext E kps safety (TypedDefEq ext pg E eqs kps safety) where
  bvar := .bvar
  symm := .symm
  trans := .trans
  sortDF := .sortDF
  constDF := .constDF
  appDF := .appDF
  lamDF := .lamDF
  forallEDF := .forallEDF
  defeqDF := .defeqDF
  beta := .beta
  eta := .eta
  proofIrrel := .proofIrrel
  delta := .delta
  bvarZeta := .bvarZeta
  zeta := .zeta
  instType hc ha hne _ hls hlen hal hs hJ :=
    let ⟨_, hu⟩ := hpoly.type hc ha hne hls hlen hal hs
    .defeqDF hu hJ
  instValue hc ha hne hdv _ hls hlen hal hs hJ := .trans hJ (hpoly.value hc ha hne hdv hls hlen hal hs)

/-- What a derived conversion `(conv t s A)` in the scoped context `Γ` means for a judgment `J`:
the three terms translate over the context's eigenvariables, are scoped by `kps`, and are related
by `J` in the context's translation. -/
def ConvMeaning (ext : Bool) (kps : List KName)
    (J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop) (Γ : TCtx) (t s A : TTerm) :
    Prop :=
  ∀ (ns : List Nat) (Δ : List RawLocalDecl), LocalsTr ext kps (ctxLocals Γ) ns Δ →
    ∃ t' s' A', trTm ns 0 t = some t' ∧ trTm ns 0 s = some s' ∧ trTm ns 0 A = some A' ∧
      exprLevelsInScope kps t' = true ∧ exprLevelsInScope kps s' = true ∧
      exprLevelsInScope kps A' = true ∧ J Δ t' s' A'

/-- The induction motive over derivations: conversions in a conversion context mean
`ConvMeaning`. -/
def ConvMotive (ext : Bool) (E : RawEnv) (kps : List KName) (safety : Safety)
    (J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop) (Γ : TCtx) (j : TTerm) : Prop :=
  ConvCtx E kps safety Γ →
  match j with
  | .app "conv" [t, s, A] => ConvMeaning ext kps J Γ t s A
  | _ => True

theorem inv_prem_fresh_with {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool}
    {b : Nat} {τ : HOSolution} {x : Nat} {fam : String} {fargs : List TTerm} {p : String}
    {args : List TTerm} {rest : List PaperPrem} {ps : List (ScopedPrem String TTerm)}
    {M : TCtx → TTerm → Prop} {Γ : TCtx}
    (h : PremListInst st fh wild b τ (.fresh x [.withAssump fam fargs [.atom p args]] :: rest) ps)
    (hhold : ∀ q ∈ ps, PremHoldsCtx M Γ q) :
    (∃ L : List Nat, ∀ k, b ≤ k → k ∉ L →
      M ((fam, .app (fh fam) (fargs.map (hoSW (updLoc τ x (freshAtom k)) 0))) :: Γ)
        (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))) ∧
    (∃ ps', PremListInst st fh wild b τ rest ps' ∧ ∀ q ∈ ps', q ∈ ps) := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | @fresh _ _ _ _ count children opened =>
          have hstep : ∀ k, b ≤ k →
              List.ofFn (children k) =
                [.withAssump fam (.app (fh fam) (fargs.map (hoSW (updLoc τ x (freshAtom k)) 0)))
                  (.req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0))))] := by
            intro k hbk
            obtain ⟨ib, ips, h1, hb, hr⟩ := inv_prem_with (opened k hbk)
            obtain ⟨ps0, h2, h3⟩ := inv_prem_atom hb
            rw [inv_prem_nil h3] at h2
            rw [inv_prem_nil hr] at h1
            rw [h1, h2]; rfl
          have hcnt : count = 1 := by
            have := congrArg List.length (hstep b (Nat.le_refl b)); simp at this; exact this
          subst hcnt
          have hall : PremHoldsCtx M Γ (.all fun k => children k ⟨0, by omega⟩) :=
            hhold _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))
          obtain ⟨L, hL⟩ := hall
          refine ⟨⟨L, fun k hbk hkL => ?_⟩, _, hrest, fun q hq => List.mem_append_right _ hq⟩
          have hck : PremHoldsCtx M Γ (children k 0) := hL k hkL
          have heq := hstep k hbk
          simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at heq
          rw [heq] at hck; exact hck

/-! ## 8. Soundness, rule by rule -/

theorem sprem_lean {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule}
    (hrs : ConcludesConv rs) {Γ : TCtx} {head : String} {args : List TTerm} (hne : head ≠ "conv")
    (h : SPremDerivable (ConvTheory maxNat store rs) Γ (.req (.app head args))) :
    SDerivable (LeanTheory maxNat store) Γ (.app head args) :=
  conv_conservative hrs (sprem_req h) (fun _ he => hne (Term.app.inj he).1)

theorem trTm_sort {ns : List Nat} {d : Nat} {u : TTerm} {R : RawExpr}
    (h : trTm ns d (.app "Sort" [u]) = some R) : ∃ ku, toKLevel? u = some ku ∧ R = .sort ku := by
  simp only [trTm] at h
  obtain ⟨ku, hku, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ku, hku, rfl⟩

theorem hoSW_app_of_ne {τ : HOSolution} {d : Nat} {f : String} {args : List TTerm}
    (hne : f ≠ "@apply") : hoSW τ d (.app f args) = .app f (args.map (hoSW τ d)) := by
  obtain ⟨_, h, rfl⟩ := hoSW_app_head (τ := τ) (d := d) (args := args) hne; exact h

theorem hoSW_lam (τ : HOSolution) (d : Nat) (b : TTerm) :
    hoSW τ d (.lam b) = .lam (hoSW τ (d + 1) b) := rfl

theorem hoSW_bvar (τ : HOSolution) (d i : Nat) : hoSW τ d (.bvar i) = .bvar i := rfl

theorem solWf_closed {n bound i : Nat} {τ : HOSolution} (hwf : solWf n bound τ) (hi : i < n) :
    hoClosedAt 0 (hoSW τ 0 (.loc i)) = true := by
  obtain ⟨v, _, heq, hlc, _⟩ := inv_hoSW_loc hwf hi
  rw [heq, ← locallyClosed_eq_hoClosedAt]; exact hlc

theorem hoSW_loc_depth {n bound i : Nat} {τ : HOSolution} (hwf : solWf n bound τ) (hi : i < n)
    (d : Nat) : hoSW τ d (.loc i) = hoSW τ 0 (.loc i) := by
  obtain ⟨v, hv, heq, hlc, _⟩ := inv_hoSW_loc hwf hi
  rw [heq]
  simp only [hoSW, hoSWKey, hv]
  exact hoLift_closed d (by rwa [← locallyClosed_eq_hoClosedAt])

theorem trTm_subst_open {ns : List Nat} {u b : TTerm} {U R : RawExpr}
    (hu : trTm ns 0 u = some U) (hcl : hoClosedAt 0 u = true) (hb : trTm ns 1 b = some R) :
    trTm ns 0 (openLam b u) = some (R.inst1 U 0) :=
  trTm_subst hu hcl 1 b R hb 0 (hoBetaMap 0 [u]) rfl (opensAt_hoBetaMap u)

section RuleCases

variable {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule}
  {ext : Bool} {E : RawEnv} {kps : List KName} {safety : Safety}
  {J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop}

theorem cvSymm_sound (hJ : ConvLaws ext E kps safety J)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvSymm inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
  rw [inv_prem_nil hnil] at hps1; rw [hps1] at hhold
  have ih := hhold _ List.mem_cons_self
  simp only [PremHoldsCtx, ConvMotive] at ih
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨a, b, c', ha, hb, hc', hsa, hsb, hsc, hd⟩ := ih hΓ _ _ hloc
  exact ⟨b, a, c', hb, ha, hc', hsb, hsa, hsc, hJ.symm hd⟩

theorem cvTrans_sound (hJ : ConvLaws ext E kps safety J)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvTrans inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1; rw [hps1] at hhold
  have ih1 := hhold _ List.mem_cons_self
  have ih2 := hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [PremHoldsCtx, ConvMotive] at ih1 ih2
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨a, m, c1, ha, hm, hc1, hsa, _, hsc, hd1⟩ := ih1 hΓ _ _ hloc
  obtain ⟨m', b, c2, hm', hb, hc2, _, hsb, _, hd2⟩ := ih2 hΓ _ _ hloc
  rw [hm] at hm'; cases hm'
  rw [hc1] at hc2; cases hc2
  exact ⟨a, b, c1, ha, hb, hc1, hsa, hsb, hsc, hJ.trans hd1 hd2⟩

theorem cvRetype_sound (hJ : ConvLaws ext E kps safety J)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvRetype inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1; rw [hps1] at hhold
  have ih1 := hhold _ List.mem_cons_self
  have ih2 := hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [PremHoldsCtx, ConvMotive] at ih1 ih2
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨a, b, so, ha, hb, hso, _, hsb, _, hdab⟩ := ih1 hΓ _ _ hloc
  obtain ⟨t', s', a', ht, hs, ha', hst, hss, _, hdts⟩ := ih2 hΓ _ _ hloc
  rw [ha] at ha'; cases ha'
  obtain ⟨ku, _, rfl⟩ := trTm_sort hso
  exact ⟨t', s', b, ht, hs, hb, hst, hss, hsb, hJ.defeqDF hdab hdts⟩

theorem cvIrrel_sound (hJ : ConvLaws ext E kps safety J)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvIrrel inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hhold
  have ih1 := hhold _ List.mem_cons_self
  have ih2 := hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ih3 := hhold _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [PremHoldsCtx, ConvMotive] at ih1 ih2 ih3
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2 ih3
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨P, P', so, hP, hP', hso, hsP, _, _, hdP⟩ := ih1 hΓ _ _ hloc
  obtain ⟨h1, h1', P1, hh1, hh1', hP1, hs1, _, _, hd1⟩ := ih2 hΓ _ _ hloc
  obtain ⟨h2, h2', P2, hh2, hh2', hP2, _, hs2, _, hd2⟩ := ih3 hΓ _ _ hloc
  rw [hP] at hP'; cases hP'
  rw [hP] at hP1; cases hP1
  rw [hP] at hP2; cases hP2
  rw [hh1] at hh1'; cases hh1'
  rw [hh2] at hh2'; cases hh2'
  have hso' : so = .sort .zero := by simpa [trTm, toKLevel?] using hso.symm
  subst hso'
  exact ⟨h1, h2, P, hh1, hh2, hP, hs1, hs2, hsP, hJ.proofIrrel hdP hd1 hd2⟩

theorem cvSort_sound (hJ : ConvLaws ext E kps safety J)
    (hrs : ConcludesConv rs) (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvSort inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (ConvTheory maxNat store rs) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hnil⟩ := inv_prem_atom hp2
  rw [inv_prem_nil hnil] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp
  have h1 := sprem_lean hrs (by decide) (hp _ List.mem_cons_self)
  have h2 := sprem_lean hrs (by decide) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := sprem_lean hrs (by decide)
    (hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2 h3
  obtain ⟨rfl, rfl, rfl⟩ := hce
  obtain ⟨ku, hku, hsu⟩ := lvl_ok_sound hS hΓ.fam hΓ.lparams h1
  obtain ⟨kv, hkv, hsv⟩ := lvl_ok_sound hS hΓ.fam hΓ.lparams h2
  have heq := lvl_eq_sound hS hΓ.fam hku hkv h3
  intro ns Δ _
  refine ⟨.sort ku, .sort kv, .sort (.succ ku), by simp [trTm, hku], by simp [trTm, hkv],
    by simp [trTm, toKLevel?, hku], by simpa [exprLevelsInScope] using hsu,
    by simpa [exprLevelsInScope] using hsv, by simpa [exprLevelsInScope, Level.paramsInScope] using hsu,
    hJ.sortDF hsu hsv heq⟩

theorem cvVar_sound (hJ : ConvLaws ext E kps safety J)
    (hrs : ConcludesConv rs) (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvVar inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (ConvTheory maxNat store rs) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
  rw [inv_prem_nil hnil] at hps1; rw [hps1] at hp
  have h1 := sprem_lean hrs (by decide) (hp _ List.mem_cons_self)
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1
  obtain ⟨rfl, rfl, rfl⟩ := hce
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
  exact ⟨.bvar i, .bvar i, R, ht, ht, hA, rfl, rfl, hsR, hJ.bvar hlk⟩

theorem cvZvar_sound (hJ : ConvLaws ext E kps safety J)
    (hrs : ConcludesConv rs) (hS : StoreHeadsOnly store) {Γ : TCtx}
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvZvar inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (ConvTheory maxNat store rs) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, _, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
  rw [inv_prem_nil hnil] at hps1; rw [hps1] at hp
  have h1 := sprem_lean hrs (by decide) (hp _ List.mem_cons_self)
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1
  obtain ⟨rfl, rfl, rfl⟩ := hce
  obtain ⟨f, hf⟩ := local_decl_sound hS h1
  intro ns Δ hloc
  obtain ⟨k, i, R, V, hx, hix, hA, hv, hlk, hsR, hsV, hext⟩ := hloc.lookup_val (mem_ctxLocals hf)
  have ht : trTm ns 0 (hoSWKey τ 0 (.vLocal 0)) = some (.bvar i) := by
    rw [hx]; simp [trTm_freshAtom, hix]
  exact ⟨.bvar i, V, R, ht, hv, hA, rfl, hsV, hsR, hJ.bvarZeta hext hlk⟩

theorem cvApp_sound (hJ : ConvLaws ext E kps safety J)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvApp inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hp1
  rw [inv_prem_nil hnil] at hps2; rw [hps2] at hps1; rw [hps1] at hhold
  have ih1 := hhold _ List.mem_cons_self
  have ih2 := hhold _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [PremHoldsCtx, ConvMotive, List.map_cons, List.map_nil] at ih1 ih2
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨F, G, P, hF, hG, hP, hsF, hsG, hsP, hd1⟩ := ih1 hΓ _ _ hloc
  obtain ⟨a, b, A', ha, hb, hA', hsa, hsb, _, hd2⟩ := ih2 hΓ _ _ hloc
  simp only [trTm] at hP
  cases hA2 : trTm ns 0 (hoSW τ 0 (.loc 2)) with
  | none => simp [hA2] at hP
  | some RA =>
      cases hB : trTm ns (0 + 1) (hoSW τ 1 (.app "@apply" [.loc 3, .bvar 0])) with
      | none => simp [hA2, hB] at hP
      | some RB =>
          simp only [hA2, hB, bind, Option.bind, pure, Option.some.injEq] at hP
          subst hP
          rw [hA2] at hA'; cases hA'
          simp only [exprLevelsInScope, Bool.and_eq_true] at hsP
          have hsub := trTm_subst_open ha (solWf_closed hwf (by decide)) hB
          rw [openLam_hoSW_eta_arg] at hsub
          refine ⟨.app F a, .app G b, RB.inst1 a 0, by simp [trTm, hF, ha], by simp [trTm, hG, hb],
            hsub, by simp [exprLevelsInScope, hsF, hsa], by simp [exprLevelsInScope, hsG, hsb],
            exprLevelsInScope_inst1 hsa RB 0 hsP.2, hJ.appDF hd1 hd2⟩

theorem cvEta_sound (hJ : ConvLaws ext E kps safety J)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvEta inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hnil⟩ := inv_prem_atom hpi
  rw [inv_prem_nil hnil] at hps1; rw [hps1] at hhold
  have ih1 := hhold _ List.mem_cons_self
  simp only [PremHoldsCtx, ConvMotive, List.map_cons, List.map_nil] at ih1
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, hoSW_bvar, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1
  obtain ⟨rfl, rfl, rfl⟩ := hce
  rw [hoSW_loc_depth hwf (by decide) 1]
  intro ns Δ hloc
  obtain ⟨F, F', P, hF, hF', hP, hsF, _, hsP, hd⟩ := ih1 hΓ _ _ hloc
  rw [hF] at hF'; cases hF'
  simp only [trTm] at hP
  cases hA1 : trTm ns 0 (hoSW τ 0 (.loc 1)) with
  | none => simp [hA1] at hP
  | some RA =>
      cases hB : trTm ns (0 + 1) (hoSW τ 1 (.app "@apply" [.loc 2, .bvar 0])) with
      | none => simp [hA1, hB] at hP
      | some RB =>
          simp only [hA1, hB, bind, Option.bind, pure, Option.some.injEq] at hP
          subst hP
          simp only [exprLevelsInScope, Bool.and_eq_true] at hsP
          have hF1 := trTm_weaken (pre := []) (ns := ns) (fun _ _ h => (List.not_mem_nil h).elim)
            1 0 _ F hF
          simp only [List.nil_append, Nat.add_zero, List.length_nil] at hF1
          refine ⟨.lam an RA (.app (F.lift 1 0) (.bvar 0)) biD, F, .forallE an RA RB biD, ?_, hF,
            ?_, ?_, hsF, ?_, hJ.eta hd⟩
          · simp [trTm, hA1, hF1]
          · simp [trTm, hA1, hB]
          · simp [exprLevelsInScope, hsP.1, exprLevelsInScope_lift, hsF]
          · simp [exprLevelsInScope, hsP.1, hsP.2]

theorem cvLam_sound (hJ : ConvLaws ext E kps safety J)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvLam inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with hp1
    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ hq))
  simp only [PremHoldsCtx, ConvMotive, List.map_cons, List.map_nil] at ih1
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨RA, RA', S, hA, hA', hS', hsA, hsA', _, hdA⟩ := ih1 hΓ _ _ hloc
  obtain ⟨ku, _, rfl⟩ := trTm_sort hS'
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
  have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
  have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
  have hb := hL k hbk hkL'
  simp only [ConvMotive, List.map_cons, List.map_nil, lpFamHead_local] at hb
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
  rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (4 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (5 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (6 : Nat) ≠ 3)] at hb
  have hΓ' := hΓ.push_local (freshAtom k) (.app "cdecl" [hoSW τ 0 (.loc 0)])
  have hloc' : LocalsTr ext kps (ctxLocals (("Local", .app "local-decl"
      [freshAtom k, .app "cdecl" [hoSW τ 0 (.loc 0)]]) :: Γ)) (k :: ns) (.cdecl RA :: Δ) := by
    rw [ctxLocals_cons_local]; exact .cdecl hloc hkns hA hsA
  obtain ⟨Rb, Rb', RB, hb1, hb2, hB, hsb, hsb', hsB, hdb⟩ := hb hΓ' _ _ hloc'
  have e1 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 4) (by decide) hbk) hkns).mp hb1
  have e2 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 5) (by decide) hbk) hkns).mp hb2
  have e3 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 6) (by decide) hbk) hkns).mp hB
  refine ⟨.lam an RA Rb biD, .lam an RA' Rb' biD, .forallE an RA RB biD, ?_, ?_, ?_, ?_, ?_, ?_,
    hJ.lamDF hdA hdb⟩
  · simp [trTm, hA, e1]
  · simp [trTm, hA', e2]
  · simp [trTm, hA, e3]
  · simp [exprLevelsInScope, hsA, hsb]
  · simp [exprLevelsInScope, hsA', hsb']
  · simp [exprLevelsInScope, hsA, hsB]

theorem cvPi_sound (hJ : ConvLaws ext E kps safety J)
    (hrs : ConcludesConv rs) (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvPi inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (ConvTheory maxNat store rs) Γ p)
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
  have hlvl := sprem_lean hrs (by decide)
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

theorem cvBeta_sound (hJ : ConvLaws ext E kps safety J)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvBeta inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨⟨L, hL⟩, ps', hrest, hmem⟩ := inv_prem_fresh_with hpi hhold
  obtain ⟨ps2, hps2, hnil⟩ := inv_prem_atom hrest
  rw [inv_prem_nil hnil] at hps2
  have ih2 := hhold _ (hmem _ (hps2 ▸ List.mem_cons_self))
  simp only [PremHoldsCtx, ConvMotive, List.map_cons, List.map_nil] at ih2
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih2
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨a, a', RA, ha, ha', hA, hsa, _, hsA, hda⟩ := ih2 hΓ _ _ hloc
  rw [ha] at ha'; cases ha'
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
  have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
  have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
  have hb := hL k hbk hkL'
  simp only [ConvMotive, List.map_cons, List.map_nil, lpFamHead_local] at hb
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
  rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (1 : Nat) ≠ 0),
    ← openLam_hoSW_eta_updLoc τ (by decide : (2 : Nat) ≠ 0),
    ← openLam_hoSW_eta_updLoc τ (by decide : (3 : Nat) ≠ 0)] at hb
  have hΓ' := hΓ.push_local (freshAtom k) (.app "cdecl" [hoSW τ 0 (.loc 1)])
  have hloc' : LocalsTr ext kps (ctxLocals (("Local", .app "local-decl"
      [freshAtom k, .app "cdecl" [hoSW τ 0 (.loc 1)]]) :: Γ)) (k :: ns) (.cdecl RA :: Δ) := by
    rw [ctxLocals_cons_local]; exact .cdecl hloc hkns hA hsA
  obtain ⟨Rb, Rb2, RB, hb1, hb2, hB, hsb, _, hsB, hdb⟩ := hb hΓ' _ _ hloc'
  rw [hb1] at hb2; cases hb2
  have e1 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 2) (by decide) hbk) hkns).mp hb1
  have e3 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 3) (by decide) hbk) hkns).mp hB
  have hcl := solWf_closed hwf (i := 4) (by decide)
  have hs := trTm_subst_open ha hcl e1
  have hT := trTm_subst_open ha hcl e3
  rw [openLam_hoSW_eta_arg] at hs hT
  refine ⟨.app (.lam an RA Rb biD) a, Rb.inst1 a 0, RB.inst1 a 0, ?_, hs, hT, ?_,
    exprLevelsInScope_inst1 hsa Rb 0 hsb, exprLevelsInScope_inst1 hsa RB 0 hsB, hJ.beta hdb hda⟩
  · simp [trTm, hA, e1, ha]
  · simp [exprLevelsInScope, hsA, hsb, hsa]

theorem cvZeta_sound (hJ : ConvLaws ext E kps safety J)
    (hext : ext = true) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvZeta inst)
    (hhold : ∀ p ∈ inst.prems, PremHoldsCtx (ConvMotive ext E kps safety J) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  have ih1 := hhold _ (hps1 ▸ List.mem_cons_self)
  have ih2 := hhold _ (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_self))
  obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_with hp2
    (fun q hq => hhold q (hps1 ▸ List.mem_cons_of_mem _ (hps2 ▸ List.mem_cons_of_mem _ hq)))
  simp only [PremHoldsCtx, ConvMotive, List.map_cons, List.map_nil] at ih1 ih2
  simp (disch := decide) only [hoSW_app_of_ne, hoSW_lam, List.map_cons, List.map_nil,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce ih1 ih2
  obtain ⟨rfl, rfl, rfl⟩ := hce
  intro ns Δ hloc
  obtain ⟨RA, RA2, S, hA, hA2, _, hsA, _, _, _⟩ := ih1 hΓ _ _ hloc
  rw [hA] at hA2; cases hA2
  obtain ⟨V, V2, RA3, hv, hv2, hA3, hsv, _, _, hdv⟩ := ih2 hΓ _ _ hloc
  rw [hv] at hv2; cases hv2
  rw [hA] at hA3; cases hA3
  obtain ⟨k, hbk, hkL⟩ := exists_fresh_above bound (L ++ ns)
  have hkL' : k ∉ L := fun h => hkL (List.mem_append_left _ h)
  have hkns : k ∉ ns := fun h => hkL (List.mem_append_right _ h)
  have hb := hL k hbk hkL'
  simp only [ConvMotive, List.map_cons, List.map_nil, lpFamHead_local] at hb
  simp (disch := decide) only [hoSW_app_of_ne, List.map_cons, List.map_nil] at hb
  rw [hoSW_updLoc_eq, hoSW_updLoc_ne (by decide : (0 : Nat) ≠ 3),
    hoSW_updLoc_ne (by decide : (2 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (4 : Nat) ≠ 3),
    ← openLam_hoSW_eta_updLoc τ (by decide : (5 : Nat) ≠ 3)] at hb
  have hΓ' := hΓ.push_local (freshAtom k) (.app "ldecl" [hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 2)])
  have hloc' : LocalsTr ext kps (ctxLocals (("Local", .app "local-decl"
      [freshAtom k, .app "ldecl" [hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 2)]]) :: Γ)) (k :: ns)
      (.ldecl RA V :: Δ) := by
    rw [ctxLocals_cons_local]; exact .ldecl hext hloc hkns hA hv hsA hsv
  obtain ⟨Rb, Rb2, RB, hb1, hb2, hB, hsb, _, hsB, hdb⟩ := hb hΓ' _ _ hloc'
  rw [hb1] at hb2; cases hb2
  have e1 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 4) (by decide) hbk) hkns).mp hb1
  have e3 := (trTm_open_iff (namesOf_hoSW_eta hwf (i := 5) (by decide) hbk) hkns).mp hB
  have hcl := solWf_closed hwf (i := 2) (by decide)
  have hs := trTm_subst_open hv hcl e1
  have hT := trTm_subst_open hv hcl e3
  rw [openLam_hoSW_eta_arg] at hs hT
  refine ⟨.letE an RA V Rb false, Rb.inst1 V 0, RB.inst1 V 0, ?_, hs, hT, ?_,
    exprLevelsInScope_inst1 hsv Rb 0 hsb, exprLevelsInScope_inst1 hsv RB 0 hsB,
    hJ.zeta hext hdv hdb⟩
  · simp [trTm, hA, hv, e1]
  · simp [exprLevelsInScope, hsA, hsv, hsb]

end RuleCases

theorem levelListSemEq_of_forall2' : ∀ {us vs : List KLevel},
    Forall2 Level.SemEq us vs → LevelListSemEq us vs
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (levelListSemEq_of_forall2' hs)

/-- The signature a derived `const-sig` gives is the environment's. -/
theorem sigSim_of_const_sig {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {E : RawEnv} {kps : List KName} {safety : Safety} (hst : StoreSim store E) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {c sg : TTerm}
    (h : SDerivable (LeanTheory maxNat store) Γ (.app "const-sig" [c, sg])) : SigSim E c sg := by
  rcases const_sig_sound hS hΓ.fam h with hs | ⟨f, hf⟩
  · exact hst.sig hs
  · exact hΓ.tmpSig hf

theorem len_of_same_len {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {us ps : TTerm} {kus : List KLevel} {kps : List KName}
    (hus : toKLevelList? us = some kus) (hps : toKNameList? ps = some kps)
    (h : SDerivable (LeanTheory maxNat store) Γ (.app "same-len" [us, ps, .app "tt" []])) :
    kus.length = kps.length := by
  obtain ⟨xs, ys, hxs, hys, hl⟩ := same_len_sound hS hΓ h
  rcases hl with ⟨_, hl⟩ | ⟨hff, _⟩
  · rw [← length_of_toKLevelList? hus hxs, ← length_of_toKNameList? hps hys]; exact hl
  · simp at hff

section RuleCases2

variable {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule}
  {ext : Bool} {E : RawEnv} {kps : List KName} {safety : Safety}
  {J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop}

theorem cvConst_sound (hJ : ConvLaws ext E kps safety J)
    (hrs : ConcludesConv rs) (hS : StoreHeadsOnly store)
    (hst : StoreSim store E) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvConst inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (ConvTheory maxNat store rs) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hp5⟩ := inv_prem_atom hp4
  obtain ⟨ps6, hps6, hp6⟩ := inv_prem_atom hp5
  obtain ⟨ps7, hps7, hp7⟩ := inv_prem_atom hp6
  obtain ⟨ps8, hps8, hnil⟩ := inv_prem_atom hp7
  rw [inv_prem_nil hnil] at hps8; rw [hps8] at hps7; rw [hps7] at hps6; rw [hps6] at hps5
  rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp
  have h1 := sprem_lean hrs (by decide) (hp _ List.mem_cons_self)
  have h2 := sprem_lean hrs (by decide) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h4 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_self))
  have h5 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h6 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h7 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_self))
  have h8 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨rfl, rfl, rfl⟩ := hce
  obtain ⟨kc, ci, ps, T, csaf, hkc, hci, hsg, hps, hT, hTs, hu, hpar⟩ :=
    sigSim_of_const_sig hS hst hΓ h1
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hsg
  obtain ⟨rfl, rfl, rfl⟩ := hsg
  obtain ⟨f, hf⟩ := cur_safety_sound hS h2
  have hall := constAllowed_of hu hpar (safety_ok_sound hS hΓ.fam h3) (hΓ.safety hf)
  obtain ⟨kus, hkus, hsus⟩ := lvls_ok_sound hS hΓ.fam hΓ.lparams h5
  obtain ⟨kvs, hkvs, hsvs⟩ := lvls_ok_sound hS hΓ.fam hΓ.lparams h6
  have hsem := levelListSemEq_of_forall2' (lvls_eq_sound hS hΓ.fam hkus hkvs h7)
  have hlen := len_of_same_len hS hΓ.fam hkus hps h4
  intro ns Δ hloc
  have hcd : J Δ (.const kc kus) (.const kc kvs)
      (substLevelsRaw ci.levelParams kus ci.type) := hJ.constDF hci hall hTs hsus hsvs hlen hsem
  have htc : trTm ns 0 (.app "Const" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 5)]) =
      some (.const kc kus) := by simp [trTm, hkc, hkus]
  have htc' : trTm ns 0 (.app "Const" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 6)]) =
      some (.const kc kvs) := by simp [trTm, hkc, hkvs]
  have hsc : exprLevelsInScope kps (.const kc kus) = true := by
    simp only [exprLevelsInScope, List.all_eq_true]; exact hsus
  have hsc' : exprLevelsInScope kps (.const kc kvs) = true := by
    simp only [exprLevelsInScope, List.all_eq_true]; exact hsvs
  have hTns := trTm_nil_any (ns := ns) 0 _ _ hT
  by_cases hmono : ci.levelParams = []
  · rw [hmono] at hps hlen hcd
    have hnil := toKNameList?_eq_nil hps
    rw [hnil] at h8
    have he := inst_lvls_nil hS hΓ.fam h8
    have hk0 : kus = [] := List.eq_nil_of_length_eq_zero hlen
    subst hk0
    rw [substLevelsRaw_nil] at hcd
    rw [he]
    refine ⟨_, _, ci.type, htc, htc', hTns, hsc, hsc', ?_, hcd⟩
    rw [hmono] at hTs
    exact exprLevelsInScope_mono (fun _ h => (List.not_mem_nil h).elim) hTs
  · obtain ⟨T', hT', hal, hsT'⟩ := inst_lvls_tr hS hΓ.fam hlen hsus hps hkus h8 hTns hTs
    exact ⟨_, _, T', htc, htc', hT', hsc, hsc', hsT',
      hJ.instType hci hall hmono hTs hsus hlen hal hsT' hcd⟩

theorem cvDelta_sound (hJ : ConvLaws ext E kps safety J)
    (hrs : ConcludesConv rs) (hS : StoreHeadsOnly store)
    (hst : StoreSim store E) {Γ : TCtx}
    (hΓ : ConvCtx E kps safety Γ) {inst : ScopedInst String TTerm}
    (hi : InferInst (withNatHostRels maxNat store) lpFamHead cvDelta inst)
    (hp : ∀ p ∈ inst.prems, SPremDerivable (ConvTheory maxNat store rs) Γ p)
    {t s A : TTerm} (hc : inst.concl = .app "conv" [t, s, A]) :
    ConvMeaning ext kps J Γ t s A := by
  obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
  cases hcs; rw [hc] at hce
  obtain ⟨ps1, hps1, hp1⟩ := inv_prem_atom hpi
  obtain ⟨ps2, hps2, hp2⟩ := inv_prem_atom hp1
  obtain ⟨ps3, hps3, hp3⟩ := inv_prem_atom hp2
  obtain ⟨ps4, hps4, hp4⟩ := inv_prem_atom hp3
  obtain ⟨ps5, hps5, hp5⟩ := inv_prem_atom hp4
  obtain ⟨ps6, hps6, hp6⟩ := inv_prem_atom hp5
  obtain ⟨ps7, hps7, hp7⟩ := inv_prem_atom hp6
  obtain ⟨ps8, hps8, hnil⟩ := inv_prem_atom hp7
  rw [inv_prem_nil hnil] at hps8; rw [hps8] at hps7; rw [hps7] at hps6; rw [hps6] at hps5
  rw [hps5] at hps4; rw [hps4] at hps3; rw [hps3] at hps2; rw [hps2] at hps1; rw [hps1] at hp
  have h1 := sprem_lean hrs (by decide) (hp _ List.mem_cons_self)
  have h2 := sprem_lean hrs (by decide) (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h4 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_self))
  have h5 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h6 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_self))
  have h7 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_self))
  have h8 := sprem_lean hrs (by decide) (hp _
    (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
      List.mem_cons_of_mem _ <| List.mem_cons_self))
  simp only [hoSW, hoSWAppFrom, hoSWList, List.map, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨rfl, rfl, rfl⟩ := hce
  obtain ⟨kc', ci', ps', val, hh, V, hkc', hci', hinfo, hdv, hval, hVs⟩ :=
    hst.defn (env_def_sound hΓ.fam h1)
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hinfo
  obtain ⟨rfl, rfl, rfl⟩ := hinfo
  obtain ⟨kc, ci, ps, T, csaf, hkc, hci, hsg, hps, hT, hTs, hu, hpar⟩ :=
    sigSim_of_const_sig hS hst hΓ h2
  simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at hsg
  obtain ⟨rfl, rfl, rfl⟩ := hsg
  have e1 : kc' = kc := Option.some.inj (hkc'.symm.trans hkc)
  subst kc'
  have e2 : ci' = ci := Option.some.inj (hci'.symm.trans hci)
  subst ci'
  obtain ⟨f, hf⟩ := cur_safety_sound hS h3
  have hall := constAllowed_of hu hpar (safety_ok_sound hS hΓ.fam h4) (hΓ.safety hf)
  obtain ⟨kus, hkus, hsus⟩ := lvls_ok_sound hS hΓ.fam hΓ.lparams h6
  have hlen := len_of_same_len hS hΓ.fam hkus hps h5
  intro ns Δ hloc
  have hdl : J Δ (.const kc kus)
      (substLevelsRaw ci.levelParams kus V) (substLevelsRaw ci.levelParams kus ci.type) :=
    hJ.delta hci hall hdv hTs hVs hsus hlen
  have htc : trTm ns 0 (.app "Const" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 7)]) =
      some (.const kc kus) := by simp [trTm, hkc, hkus]
  have hsc : exprLevelsInScope kps (.const kc kus) = true := by
    simp only [exprLevelsInScope, List.all_eq_true]; exact hsus
  have hTns := trTm_nil_any (ns := ns) 0 _ _ hT
  have hVns := trTm_nil_any (ns := ns) 0 _ _ hval
  by_cases hmono : ci.levelParams = []
  · rw [hmono] at hps hlen hdl
    have hnil := toKNameList?_eq_nil hps
    rw [hnil] at h7 h8
    have hev := inst_lvls_nil hS hΓ.fam h7
    have heT := inst_lvls_nil hS hΓ.fam h8
    have hk0 : kus = [] := List.eq_nil_of_length_eq_zero hlen
    subst hk0
    rw [substLevelsRaw_nil, substLevelsRaw_nil] at hdl
    rw [hev, heT]
    rw [hmono] at hTs hVs
    exact ⟨_, V, ci.type, htc, hVns, hTns, hsc,
      exprLevelsInScope_mono (fun _ h => (List.not_mem_nil h).elim) hVs,
      exprLevelsInScope_mono (fun _ h => (List.not_mem_nil h).elim) hTs, hdl⟩
  · obtain ⟨V', hV', halV, hsV'⟩ := inst_lvls_tr hS hΓ.fam hlen hsus hps hkus h7 hVns hVs
    obtain ⟨T', hT', halT, hsT'⟩ := inst_lvls_tr hS hΓ.fam hlen hsus hps hkus h8 hTns hTs
    exact ⟨_, V', T', htc, hV', hT', hsc, hsV', hsT', hJ.instType hci hall hmono hTs hsus hlen halT
      hsT' (hJ.instValue hci hall hmono hdv hVs hsus hlen halV hsV' hdl)⟩

end RuleCases2


/-! ## 9. Soundness of the conversion rules -/

/-- **Soundness of §4g for any judgment with the transcribed laws.** In the kernel's theory
extended by conversion rules `rs` drawn from §4g, every derived conversion `(conv t s A)` in a
conversion context means `J`: over any translation of the context's local declarations, `t`, `s`
and `A` translate, are scoped by the universe parameters, and `J Δ t' s' A'` holds. The store's
signatures and definitions are those of `E` (`StoreSim`), and `let` reduction is used only when
`J` has it (`hzeta`). -/
theorem conv_sound_laws {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule}
    (hrs : ∀ r ∈ rs, r ∈ convRules) (hS : StoreHeadsOnly store)
    {ext : Bool} {E : RawEnv} {kps : List KName} {safety : Safety}
    {J : List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop}
    (hJ : ConvLaws ext E kps safety J) (hzeta : cvZeta ∈ rs → ext = true)
    (hst : StoreSim store E) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store rs) Γ (.app "conv" [t, s, A])) :
    ConvMeaning ext kps J Γ t s A := by
  have hcc : ConcludesConv rs := convRules_concludeConv.sublist hrs
  have hall : ConvMotive ext E kps safety J Γ (.app "conv" [t, s, A]) :=
    sderivable_ind_ctx (M := ConvMotive ext E kps safety J)
      (fun Γ' f j hm hΓ' => by
        cases j with
        | app h args =>
            by_cases hh : h = "conv"
            · subst hh; exact (not_mem_ctx_of_head hΓ'.fam (by decide) hm).elim
            · simp [hh]
        | _ => trivial)
      (fun Γ' inst hr hp hhold hΓ' => by
        cases hcj : inst.concl with
        | app h args =>
            by_cases hh : h = "conv"
            · subst hh
              match args with
              | [t, s, A] =>
                  show ConvMeaning ext kps J Γ' t s A
                  obtain ⟨r, hrmem, hi⟩ := conv_rule_of_concl hS hr hcj
                  have hr15 := hrs r hrmem
                  simp only [convRules, List.mem_cons, List.not_mem_nil, or_false] at hr15
                  rcases hr15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl
                  · exact cvVar_sound hJ hcc hS hΓ' hi hp hcj
                  · exact cvSymm_sound hJ hΓ' hi hhold hcj
                  · exact cvTrans_sound hJ hΓ' hi hhold hcj
                  · exact cvSort_sound hJ hcc hS hΓ' hi hp hcj
                  · exact cvConst_sound hJ hcc hS hst hΓ' hi hp hcj
                  · exact cvApp_sound hJ hΓ' hi hhold hcj
                  · exact cvLam_sound hJ hΓ' hi hhold hcj
                  · exact cvPi_sound hJ hcc hS hΓ' hi hp hhold hcj
                  · exact cvRetype_sound hJ hΓ' hi hhold hcj
                  · exact cvBeta_sound hJ hΓ' hi hhold hcj
                  · exact cvEta_sound hJ hΓ' hi hhold hcj
                  · exact cvIrrel_sound hJ hΓ' hi hhold hcj
                  · exact cvDelta_sound hJ hcc hS hst hΓ' hi hp hcj
                  · exact cvZeta_sound hJ (hzeta hrmem) hΓ' hi hhold hcj
                  · exact cvZvar_sound hJ hcc hS hi hp hcj
              | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => trivial
            · simp [hh]
        | _ => trivial)
      hd
  exact hall hΓ

theorem convCoreRules_sub : ∀ r ∈ convCoreRules, r ∈ convRules := by
  intro r h
  simp only [convCoreRules, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [convRules, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem cvZeta_not_mem_core : cvZeta ∉ convCoreRules := by
  simp [convCoreRules, cvZeta, cvZvar, cvDelta, cvIrrel, cvEta, cvBeta, cvRetype, cvPi, cvLam,
    cvApp, cvConst, cvSort, cvTrans, cvSymm, cvVar]

/-- **Soundness of §4g into `TypedDefEq`.** Every derived conversion means `TypedDefEq`, given that
level-equivalent instantiations of universe-polymorphic constants convert (`PolyInstConv`):
`inst-lvls` instantiates with normalized levels where `TypedDefEq` instantiates plainly. -/
theorem conv_sound {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule}
    (hrs : ∀ r ∈ rs, r ∈ convRules) (hS : StoreHeadsOnly store)
    {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety}
    (hzeta : cvZeta ∈ rs → ext = true)
    (hst : StoreSim store E) (hpoly : PolyInstConv ext pg E eqs kps safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store rs) Γ (.app "conv" [t, s, A])) :
    ConvMeaning ext kps (TypedDefEq ext pg E eqs kps safety) Γ t s A :=
  conv_sound_laws hrs hS (ConvLaws.ofTypedDefEq hpoly) hzeta hst hΓ hd

/-- **Soundness of the fifteen rules** into the extended judgment (`ext = true`). -/
theorem convRules_sound {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} (hst : StoreSim store E) (hpoly : PolyInstConv true pg E eqs kps safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store convRules) Γ (.app "conv" [t, s, A])) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A :=
  conv_sound (fun _ h => h) hS (fun _ => rfl) hst hpoly hΓ hd

/-- **Soundness without `let` reduction** into the core judgment, for any `ext`. -/
theorem convCoreRules_sound {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {ext : Bool} {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} (hst : StoreSim store E) (hpoly : PolyInstConv ext pg E eqs kps safety)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store convCoreRules) Γ (.app "conv" [t, s, A])) :
    ConvMeaning ext kps (TypedDefEq ext pg E eqs kps safety) Γ t s A :=
  conv_sound convCoreRules_sub hS (fun h => (cvZeta_not_mem_core h).elim) hst hpoly hΓ hd

/-- **Composition with `TypedDefEq.toLean4Lean`.** Without `let` reduction and over a local
context of hypotheses, a derived conversion is lean4lean's `VEnv.IsDefEq` of the erased terms in
every environment that simulates `E`. -/
theorem convCoreRules_toLean4Lean {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} {venv : Lean4Lean.VEnv}
    (hst : StoreSim store E) (hpoly : PolyInstConv false pg E eqs kps safety)
    (hsim : EnvSim E eqs safety venv)
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {ns : List Nat} {Δ : List RawLocalDecl}
    (hloc : LocalsTr false kps (ctxLocals Γ) ns Δ) {vΓ : List Lean4Lean.VExpr}
    (hctx : ctxToVEnv kps Δ = some vΓ) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store convCoreRules) Γ (.app "conv" [t, s, A])) :
    ∃ t' s' A' : RawExpr, ∃ vt vs vA : Lean4Lean.VExpr,
      trTm ns 0 t = some t' ∧ trTm ns 0 s = some s' ∧ trTm ns 0 A = some A' ∧
      rawToVExpr kps t' = some vt ∧ rawToVExpr kps s' = some vs ∧ rawToVExpr kps A' = some vA ∧
      venv.IsDefEq kps.length vΓ vt vs vA := by
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hdf⟩ :=
    convCoreRules_sound hS hst hpoly hΓ hd _ _ hloc
  obtain ⟨vt, vs, vA, hvt, hvs, hvA, hiso⟩ := TypedDefEq.toLean4Lean hsim hdf hctx
  exact ⟨t', s', A', vt, vs, vA, ht, hs, hA, hvt, hvs, hvA, hiso⟩

/-- In a universe-monomorphic environment the fifteen rules are sound with no assumption on
instantiation. -/
theorem convRules_sound_monomorphic {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {pg : ProjGuardPolicy} {E : RawEnv} {eqs : RawDefEq → Prop}
    {kps : List KName} {safety : Safety} (hst : StoreSim store E)
    (hmono : ∀ c ci, E.lookup c = some ci → ci.levelParams = [])
    {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store convRules) Γ (.app "conv" [t, s, A])) :
    ConvMeaning true kps (TypedDefEq true pg E eqs kps safety) Γ t s A :=
  convRules_sound hS hst (PolyInstConv.of_monomorphic hmono) hΓ hd

/-! ## 10. lean4lean's typed judgment has the laws

In a well-formed lean4lean environment (`VEnv.Ordered`) level-equivalent instantiations convert
(`VEnv.IsDefEq.eqUpToLevels`), so lean4lean needs no assumption on instantiation. -/

theorem substLevelRaw_scope {ps A : List KName} {ls : List KLevel} (hlen : ls.length = ps.length)
    (hls : ∀ l ∈ ls, Level.paramsInScope A l = true) :
    ∀ {l : KLevel}, Level.paramsInScope ps l = true →
      Level.paramsInScope A (substLevelRaw ps ls l) = true
  | .zero, _ => rfl
  | .succ l, h => substLevelRaw_scope hlen hls (l := l) h
  | .max a b, h => by
      simp only [Level.paramsInScope, Bool.and_eq_true] at h
      simp only [substLevelRaw, Level.paramsInScope, Bool.and_eq_true]
      exact ⟨substLevelRaw_scope hlen hls h.1, substLevelRaw_scope hlen hls h.2⟩
  | .imax a b, h => by
      simp only [Level.paramsInScope, Bool.and_eq_true] at h
      simp only [substLevelRaw, Level.paramsInScope, Bool.and_eq_true]
      exact ⟨substLevelRaw_scope hlen hls h.1, substLevelRaw_scope hlen hls h.2⟩
  | .param n, h => by
      simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at h
      simp only [substLevelRaw]
      exact lookupParam_scope hlen hls (List.mem_append_left _ h)

theorem substLevelsRaw_scope {ps A : List KName} {ls : List KLevel} (hlen : ls.length = ps.length)
    (hls : ∀ l ∈ ls, Level.paramsInScope A l = true) :
    ∀ {e : RawExpr}, exprLevelsInScope ps e = true →
      exprLevelsInScope A (substLevelsRaw ps ls e) = true
  | .bvar _, _ | .fvar _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .sort l, h => substLevelRaw_scope hlen hls (l := l) h
  | .const _ us, h => by
      simp only [exprLevelsInScope, List.all_eq_true] at h
      simp only [substLevelsRaw, exprLevelsInScope, List.all_eq_true, List.mem_map]
      rintro _ ⟨l, hl, rfl⟩
      exact substLevelRaw_scope hlen hls (h l hl)
  | .app f a, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h
      simp only [substLevelsRaw, exprLevelsInScope, Bool.and_eq_true]
      exact ⟨substLevelsRaw_scope hlen hls h.1, substLevelsRaw_scope hlen hls h.2⟩
  | .lam _ t b _, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h
      simp only [substLevelsRaw, exprLevelsInScope, Bool.and_eq_true]
      exact ⟨substLevelsRaw_scope hlen hls h.1, substLevelsRaw_scope hlen hls h.2⟩
  | .forallE _ t b _, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h
      simp only [substLevelsRaw, exprLevelsInScope, Bool.and_eq_true]
      exact ⟨substLevelsRaw_scope hlen hls h.1, substLevelsRaw_scope hlen hls h.2⟩
  | .letE _ t v b _, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h
      simp only [substLevelsRaw, exprLevelsInScope, Bool.and_eq_true]
      exact ⟨⟨substLevelsRaw_scope hlen hls h.1.1, substLevelsRaw_scope hlen hls h.1.2⟩,
        substLevelsRaw_scope hlen hls h.2⟩
  | .proj _ _ s, h => substLevelsRaw_scope hlen hls (e := s) h

/-- Level-equivalent scoped terms erase to terms lean4lean regards as equal up to levels. -/
theorem eqUpToLevels_of_rawAlphaEq {kps : List KName} :
    ∀ {R₁ R₂ : RawExpr}, RawAlphaEq R₁ R₂ → exprLevelsInScope kps R₁ = true →
      exprLevelsInScope kps R₂ = true → ∀ {v₁ : Lean4Lean.VExpr}, rawToVExpr kps R₁ = some v₁ →
      ∃ v₂, rawToVExpr kps R₂ = some v₂ ∧ Lean4Lean.VEnv.EqUpToLevels kps.length v₁ v₂
  | _, _, .bvar i, _, _, _, h => by
      simp only [rawToVExpr, Option.some.injEq] at h; subst h
      exact ⟨_, rfl, .bvar⟩
  | _, _, .fvar _, _, _, _, h => by simp [rawToVExpr] at h
  | _, _, .sort u v huv, h₁, h₂, _, h => by
      simp only [rawToVExpr, Option.some.injEq] at h; subst h
      exact ⟨_, rfl, .sort (kLevelToVLevel_wf h₁) (kLevelToVLevel_wf h₂) (kLevelToVLevel_semEq huv)⟩
  | _, _, .const nm us vs huv, h₁, h₂, _, h => by
      simp only [rawToVExpr, Option.some.injEq] at h; subst h
      simp only [exprLevelsInScope, List.all_eq_true] at h₁ h₂
      refine ⟨_, rfl, .const ?_ ?_ (kLevelToVLevel_list_semEq huv)⟩
      · intro l hl; obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl; exact kLevelToVLevel_wf (h₁ kl hkl)
      · intro l hl; obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl; exact kLevelToVLevel_wf (h₂ kl hkl)
  | _, _, @RawAlphaEq.app f₁ f₂ a₁ a₂ hf ha, h₁, h₂, _, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h₁ h₂
      simp only [rawToVExpr, bind, Option.bind, pure] at h
      cases hvx : rawToVExpr kps f₁ with
      | none => simp [hvx] at h
      | some vx =>
          cases hvy : rawToVExpr kps a₁ with
          | none => simp [hvx, hvy] at h
          | some vy =>
              simp only [hvx, hvy, Option.some.injEq] at h
              subst h
              obtain ⟨vx', hvx', ex⟩ := eqUpToLevels_of_rawAlphaEq hf h₁.1 h₂.1 hvx
              obtain ⟨vy', hvy', ey⟩ := eqUpToLevels_of_rawAlphaEq ha h₁.2 h₂.2 hvy
              exact ⟨.app vx' vy', by simp [rawToVExpr, hvx', hvy'], .app ex ey⟩
  | _, _, @RawAlphaEq.lam n₁ n₂ bi₁ bi₂ t₁ t₂ b₁ b₂ ht hb, h₁, h₂, _, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h₁ h₂
      simp only [rawToVExpr, bind, Option.bind, pure] at h
      cases hvx : rawToVExpr kps t₁ with
      | none => simp [hvx] at h
      | some vx =>
          cases hvy : rawToVExpr kps b₁ with
          | none => simp [hvx, hvy] at h
          | some vy =>
              simp only [hvx, hvy, Option.some.injEq] at h
              subst h
              obtain ⟨vx', hvx', ex⟩ := eqUpToLevels_of_rawAlphaEq ht h₁.1 h₂.1 hvx
              obtain ⟨vy', hvy', ey⟩ := eqUpToLevels_of_rawAlphaEq hb h₁.2 h₂.2 hvy
              exact ⟨.lam vx' vy', by simp [rawToVExpr, hvx', hvy'], .lam ex ey⟩
  | _, _, @RawAlphaEq.forallE n₁ n₂ bi₁ bi₂ t₁ t₂ b₁ b₂ ht hb, h₁, h₂, _, h => by
      simp only [exprLevelsInScope, Bool.and_eq_true] at h₁ h₂
      simp only [rawToVExpr, bind, Option.bind, pure] at h
      cases hvx : rawToVExpr kps t₁ with
      | none => simp [hvx] at h
      | some vx =>
          cases hvy : rawToVExpr kps b₁ with
          | none => simp [hvx, hvy] at h
          | some vy =>
              simp only [hvx, hvy, Option.some.injEq] at h
              subst h
              obtain ⟨vx', hvx', ex⟩ := eqUpToLevels_of_rawAlphaEq ht h₁.1 h₂.1 hvx
              obtain ⟨vy', hvy', ey⟩ := eqUpToLevels_of_rawAlphaEq hb h₁.2 h₂.2 hvy
              exact ⟨.forallE vx' vy', by simp [rawToVExpr, hvx', hvy'], .forallE ex ey⟩
  | _, _, .letE .., _, _, _, h => by simp [rawToVExpr] at h
  | _, _, .natLit _, _, _, _, h => by simp [rawToVExpr] at h
  | _, _, .strLit _, _, _, _, h => by simp [rawToVExpr] at h
  | _, _, .proj .., _, _, _, h => by simp [rawToVExpr] at h

/-- A `RawExpr` judgment read in lean4lean: over the erasure of the context, when that context is
well formed, the three terms erase and are `VEnv.IsDefEq`. -/
def L4LDefEq (venv : Lean4Lean.VEnv) (kps : List KName) (Γ : List RawLocalDecl)
    (e₁ e₂ A : RawExpr) : Prop :=
  ∀ vΓ, ctxToVEnv kps Γ = some vΓ → Lean4Lean.OnCtx vΓ (venv.IsType kps.length) →
    ∃ v₁ v₂ vA, rawToVExpr kps e₁ = some v₁ ∧ rawToVExpr kps e₂ = some v₂ ∧
      rawToVExpr kps A = some vA ∧ venv.IsDefEq kps.length vΓ v₁ v₂ vA

open Lean4Lean in
/-- **lean4lean has the laws** in every well-formed environment that simulates `E`. -/
theorem ConvLaws.ofLean4Lean {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} {venv : VEnv} (henv : venv.Ordered) (hsim : EnvSim E eqs safety venv) :
    ConvLaws false E kps safety (L4LDefEq venv kps) where
  bvar hl vΓ hctx _ := by
    obtain ⟨vty, hvty, hlk⟩ := hl.toLean4Lean hctx
    exact ⟨_, _, vty, rfl, rfl, hvty, .bvar hlk⟩
  symm h vΓ hctx hwf := by
    obtain ⟨v1, v2, vA, h1, h2, hA, hd⟩ := h vΓ hctx hwf
    exact ⟨v2, v1, vA, h2, h1, hA, hd.symm⟩
  trans h₁ h₂ vΓ hctx hwf := by
    obtain ⟨v1, v2, vA, h1, h2, hA, hd1⟩ := h₁ vΓ hctx hwf
    obtain ⟨v2', v3, vA', h2', h3, hA', hd2⟩ := h₂ vΓ hctx hwf
    rw [h2] at h2'; cases h2'
    rw [hA] at hA'; cases hA'
    exact ⟨v1, v3, vA, h1, h3, hA, hd1.trans hd2⟩
  sortDF hl hl' heq vΓ _ _ :=
    ⟨_, _, _, rfl, rfl, rfl,
      .sortDF (kLevelToVLevel_wf hl) (kLevelToVLevel_wf hl') (kLevelToVLevel_semEq heq)⟩
  constDF := @fun _ _ ci ls ls' hc hall hscope hls hls' hlen hfa vΓ _ _ => by
    obtain ⟨vty, hvty, hvc⟩ := hsim.const_sim hc hall
    have hsub := rawToVExpr_substLevelsRaw (qps := kps) hlen hscope hvty
    refine ⟨_, _, _, rfl, rfl, hsub,
      .constDF hvc ?_ ?_ (by simp [hlen]) (kLevelToVLevel_list_semEq hfa)⟩
    · intro l hl
      obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl
      exact kLevelToVLevel_wf (hls kl hkl)
    · intro l hl
      obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl
      exact kLevelToVLevel_wf (hls' kl hkl)
  appDF := @fun _ _ _ _ _ a _ A B hf ha vΓ hctx hwf => by
    obtain ⟨vf, vf', vpi, hf1, hf2, hpi, hdf⟩ := hf vΓ hctx hwf
    obtain ⟨va, va', vA, ha1, ha2, hA, hda⟩ := ha vΓ hctx hwf
    simp only [rawToVExpr, bind, Option.bind, pure] at hpi
    cases hAt : rawToVExpr kps A with
    | none => simp [hAt] at hpi
    | some vA' =>
        cases hBt : rawToVExpr kps B with
        | none => simp [hAt, hBt] at hpi
        | some vB =>
            simp only [hAt, hBt, Option.some.injEq] at hpi; subst hpi
            rw [hA] at hAt; cases hAt
            exact ⟨.app vf va, .app vf' va', vB.inst va,
              by simp [rawToVExpr, hf1, ha1], by simp [rawToVExpr, hf2, ha2],
              rawToVExpr_inst1 kps a va ha1 B 0 vB hBt, .appDF hdf hda⟩
  lamDF := @fun Γ _ _ _ _ A _ _ _ _ _ hA hb vΓ hctx hwf => by
    obtain ⟨vA, vA', vs, h1, h1', hs, hdA⟩ := hA vΓ hctx hwf
    simp only [rawToVExpr, Option.some.injEq] at hs; subst hs
    have hctx' : ctxToVEnv kps (.cdecl A :: Γ) = some (vA :: vΓ) := by
      simp [ctxToVEnv, h1, hctx]
    obtain ⟨vb, vb', vB, hb1, hb2, hB, hdb⟩ := hb (vA :: vΓ) hctx' ⟨hwf, _, hdA.hasType.1⟩
    exact ⟨.lam vA vb, .lam vA' vb', .forallE vA vB, by simp [rawToVExpr, h1, hb1],
      by simp [rawToVExpr, h1', hb2], by simp [rawToVExpr, h1, hB], .lamDF hdA hdb⟩
  forallEDF := @fun Γ _ _ _ _ A _ _ _ _ _ hA hB vΓ hctx hwf => by
    obtain ⟨vA, vA', vsu, h1, h1', hsu, hdA⟩ := hA vΓ hctx hwf
    simp only [rawToVExpr, Option.some.injEq] at hsu; subst hsu
    have hctx' : ctxToVEnv kps (.cdecl A :: Γ) = some (vA :: vΓ) := by
      simp [ctxToVEnv, h1, hctx]
    obtain ⟨vB, vB', vsv, hB1, hB2, hsv, hdB⟩ := hB (vA :: vΓ) hctx' ⟨hwf, _, hdA.hasType.1⟩
    simp only [rawToVExpr, Option.some.injEq] at hsv; subst hsv
    exact ⟨.forallE vA vB, .forallE vA' vB', .sort (.imax _ _),
      by simp [rawToVExpr, h1, hB1], by simp [rawToVExpr, h1', hB2], rfl, .forallEDF hdA hdB⟩
  defeqDF hAB he vΓ hctx hwf := by
    obtain ⟨vA, vB, vs, hA, hB, hs, hdAB⟩ := hAB vΓ hctx hwf
    simp only [rawToVExpr, Option.some.injEq] at hs; subst hs
    obtain ⟨v1, v2, vA', h1, h2, hA', hde⟩ := he vΓ hctx hwf
    rw [hA] at hA'; cases hA'
    exact ⟨v1, v2, vB, h1, h2, hB, .defeqDF hdAB hde⟩
  beta := @fun Γ _ _ A e e' B he he' vΓ hctx hwf => by
    obtain ⟨va, va', vA, ha, ha', hA, hda⟩ := he' vΓ hctx hwf
    rw [ha] at ha'; cases ha'
    have hctx' : ctxToVEnv kps (.cdecl A :: Γ) = some (vA :: vΓ) := by
      simp [ctxToVEnv, hA, hctx]
    obtain ⟨ve, ve', vB, hve, hve', hB, hde⟩ :=
      he (vA :: vΓ) hctx' ⟨hwf, VEnv.IsDefEq.isType henv hwf hda⟩
    rw [hve] at hve'; cases hve'
    exact ⟨.app (.lam vA ve) va, ve.inst va, vB.inst va, by simp [rawToVExpr, hA, hve, ha],
      rawToVExpr_inst1 kps e' va ha e 0 ve hve, rawToVExpr_inst1 kps e' va ha B 0 vB hB,
      .beta hde hda⟩
  eta := @fun _ _ _ A B e he vΓ hctx hwf => by
    obtain ⟨ve, ve', vpi, h1, h1', hpi, hde⟩ := he vΓ hctx hwf
    rw [h1] at h1'; cases h1'
    simp only [rawToVExpr, bind, Option.bind, pure] at hpi
    cases hAt : rawToVExpr kps A with
    | none => simp [hAt] at hpi
    | some vA =>
        cases hBt : rawToVExpr kps B with
        | none => simp [hAt, hBt] at hpi
        | some vB =>
            simp only [hAt, hBt, Option.some.injEq] at hpi; subst hpi
            exact ⟨.lam vA (.app ve.lift (.bvar 0)), ve, .forallE vA vB,
              by simp [rawToVExpr, hAt, rawToVExpr_lift kps 1 e 0 ve h1], h1,
              by simp [rawToVExpr, hAt, hBt], .eta hde⟩
  proofIrrel hp h1 h2 vΓ hctx hwf := by
    obtain ⟨vp, vp', vs, hp1, hp2, hs, hdp⟩ := hp vΓ hctx hwf
    rw [hp1] at hp2; cases hp2
    simp only [rawToVExpr, kLevelToVLevel, Option.some.injEq] at hs; subst hs
    obtain ⟨v1, v1', vp1, hv1, hv1', hpp1, hd1⟩ := h1 vΓ hctx hwf
    rw [hv1] at hv1'; cases hv1'
    obtain ⟨v2, v2', vp2, hv2, hv2', hpp2, hd2⟩ := h2 vΓ hctx hwf
    rw [hv2] at hv2'; cases hv2'
    rw [hp1] at hpp1 hpp2; cases hpp1; cases hpp2
    exact ⟨v1, v2, vp, hv1, hv2, hp1, .proofIrrel hdp hd1 hd2⟩
  delta := @fun _ c ci _ ls hc hall hdv hst hsv hls hlen vΓ _ _ => by
    obtain ⟨vty, vval, hvty, hvval, hvdf⟩ := hsim.delta_sim hc hall hdv
    have hsubT := rawToVExpr_substLevelsRaw (qps := kps) hlen hst hvty
    have hsubV := rawToVExpr_substLevelsRaw (qps := kps) hlen hsv hvval
    have hlwf : ∀ l ∈ ls.map (kLevelToVLevel kps), l.WF kps.length := fun l hl => by
      obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl
      exact kLevelToVLevel_wf (hls kl hkl)
    have hex := VEnv.IsDefEq.extra (Γ := vΓ) hvdf hlwf (by simp [hlen])
    have hlhs : (VExpr.const (kNameToName c) (VLevel.params ci.levelParams.length)).instL
        (ls.map (kLevelToVLevel kps)) = .const (kNameToName c) (ls.map (kLevelToVLevel kps)) := by
      simp only [VExpr.instL]
      rw [VLevel.inst_map_id (by simp [hlen])]
    rw [hlhs] at hex
    exact ⟨_, _, _, rfl, hsubV, hsubT, hex⟩
  bvarZeta h := absurd h (by decide)
  zeta h := absurd h (by decide)
  instType := @fun _ _ _ _ _ _ _ _ _ _ hTs hls hlen hal hsT hJ vΓ hctx hwf => by
    obtain ⟨v1, v2, vS, h1, h2, hS, hd⟩ := hJ vΓ hctx hwf
    obtain ⟨vT, hT, hEq⟩ := eqUpToLevels_of_rawAlphaEq (RawAlphaEq.symm hal)
      (substLevelsRaw_scope hlen hls hTs) hsT hS
    obtain ⟨_, hu⟩ := VEnv.IsDefEq.isType henv hwf hd
    exact ⟨v1, v2, vT, h1, h2, hT, .defeqDF (VEnv.IsDefEq.eqUpToLevels henv hwf hu hEq) hd⟩
  instValue := @fun _ _ _ _ _ _ _ _ _ _ _ hVs hls hlen hal hsV hJ vΓ hctx hwf => by
    obtain ⟨ve, vV0, vS, h1, h2, hS, hd⟩ := hJ vΓ hctx hwf
    obtain ⟨vV, hV, hEq⟩ := eqUpToLevels_of_rawAlphaEq (RawAlphaEq.symm hal)
      (substLevelsRaw_scope hlen hls hVs) hsV h2
    exact ⟨ve, vV, vS, h1, hV, hS, VEnv.IsDefEq.eqUpToLevels henv hwf hd hEq⟩

/-- **§4g is sound for lean4lean.** Without `let` reduction, every conversion the kernel's rules
derive over a context of hypotheses is lean4lean's `VEnv.IsDefEq` of the erased terms, in every
well-formed (`Ordered`) environment that simulates `E` and every well-formed erased context. -/
theorem convCoreRules_sound_lean4lean {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {E : RawEnv} {eqs : RawDefEq → Prop} {kps : List KName}
    {safety : Safety} {venv : Lean4Lean.VEnv} (hst : StoreSim store E) (henv : venv.Ordered)
    (hsim : EnvSim E eqs safety venv) {Γ : TCtx} (hΓ : ConvCtx E kps safety Γ)
    {ns : List Nat} {Δ : List RawLocalDecl} (hloc : LocalsTr false kps (ctxLocals Γ) ns Δ)
    {vΓ : List Lean4Lean.VExpr} (hctx : ctxToVEnv kps Δ = some vΓ)
    (hwf : Lean4Lean.OnCtx vΓ (venv.IsType kps.length)) {t s A : TTerm}
    (hd : SDerivable (ConvTheory maxNat store convCoreRules) Γ (.app "conv" [t, s, A])) :
    ∃ t' s' A' : RawExpr, ∃ vt vs vA : Lean4Lean.VExpr,
      trTm ns 0 t = some t' ∧ trTm ns 0 s = some s' ∧ trTm ns 0 A = some A' ∧
      rawToVExpr kps t' = some vt ∧ rawToVExpr kps s' = some vs ∧ rawToVExpr kps A' = some vA ∧
      venv.IsDefEq kps.length vΓ vt vs vA := by
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hJ⟩ :=
    conv_sound_laws convCoreRules_sub hS (ConvLaws.ofLean4Lean henv hsim)
      (fun h => (cvZeta_not_mem_core h).elim) hst hΓ hd ns Δ hloc
  obtain ⟨vt, vs, vA, hvt, hvs, hvA, hiso⟩ := hJ vΓ hctx hwf
  exact ⟨t', s', A', vt, vs, vA, ht, hs, hA, hvt, hvs, hvA, hiso⟩

/-! ## 11. Positive and negative controls -/

section Controls

/-- Positive control: `fun (x : Prop) => x` reads as the de Bruijn `RawExpr`. -/
example : trTm [] 0 (.app "Lam" [.app "Sort" [.app "l-zero" []], .lam (.bvar 0)]) =
    some (.lam an (.sort .zero) (.bvar 0) biD) := by
  simp [trTm, toKLevel?]

/-- Positive control: a declared eigenvariable reads as its position in the context. -/
example : trTm [3, 7] 0 (freshAtom 7) = some (.bvar 1) := by
  simp [trTm_freshAtom, List.idxOf?_cons]

/-- Negative controls: an undeclared eigenvariable, an index pointing outside the term, and an
unresolved metavariable application do not read as kernel terms. -/
example : trTm [3] 0 (freshAtom 7) = none := by simp [trTm_freshAtom, List.idxOf?_cons]
example : trTm [] 0 (.bvar 0) = none := by simp [trTm]
example : trTm [] 0 (.app "@apply" [.loc 0, .bvar 0]) = none := by simp [trTm]

/-- Negative control: the kernel without §4g derives no conversion at all. -/
theorem no_conv_without_4g {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {args : List TTerm} :
    ¬ SDerivable (LeanTheory maxNat store) Γ (.app "conv" args) := by
  intro hd
  generalize hj : Term.app "conv" args = j at hd
  cases hd with
  | assumption hm => subst hj; exact not_mem_ctx_of_head hΓ (by decide) hm
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          subst hj
          rcases hs with h | h
          · exact not_store_of_head hS (by decide) h
          · exact not_natHostRel_of_head (by decide) h
      | inferRule hmem hi =>
          exact inferInst_not_head_of_list lpRules_no_conv_concl hmem hi List.mem_cons_self hj.symm

/-- The level `l-zero` as a kernel term. -/
def tLevelZero : TTerm := .app "l-zero" []

private theorem mem_lpRules_of_part3 {r : PaperRule} (h : r ∈ lpRulesPart3) : r ∈ lpRules := by
  simp only [lpRules, List.mem_append, h, true_or, or_true]

private theorem solWf_zero (n : Nat) (τ : HOSolution)
    (h : ∀ i, i < n → τ (.vLocal i) = some tLevelZero) : solWf n 0 τ := by
  intro i hi
  refine ⟨tLevelZero, h i hi, rfl, rfl, fun k hk => ?_, rfl, rfl⟩
  simp [tLevelZero, namesOf, namesOfList] at hk

private theorem derive_lvl_ok_zero {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule} :
    SDerivable (ConvTheory maxNat store rs) [] (.app "lvl-ok" [tLevelZero]) := by
  have hmem : lpRulesPart3[0] ∈ lpRules ++ rs :=
    List.mem_append_left _ (mem_lpRules_of_part3 (List.getElem_mem (by decide)))
  have hi : InferInst (withNatHostRels maxNat store) lpFamHead lpRulesPart3[0]
      ⟨[], .app "lvl-ok" [tLevelZero]⟩ :=
    ⟨.app "lvl-ok" [tLevelZero], fun _ => none, 0, rfl, rfl,
      solWf_zero _ _ (fun i hi => by
        change i < 0 at hi
        exact absurd hi (Nat.not_lt_zero i)), .nil,
      by simp [tLevelZero, hoSW, hoSWAppFrom, hoSWList]⟩
  exact SDerivable.rule (PaperTheory.inferRule hmem hi) (fun _ hp => by simp at hp)

private theorem derive_lvl_eq_zero {maxNat : Nat} {store : TTerm → Prop} {rs : List PaperRule} :
    SDerivable (ConvTheory maxNat store rs) [] (.app "lvl-eq" [tLevelZero, tLevelZero]) := by
  have hmem : lpRulesPart3[61] ∈ lpRules ++ rs :=
    List.mem_append_left _ (mem_lpRules_of_part3 (List.getElem_mem (by decide)))
  let τ : HOSolution := updLoc (fun _ => none) 0 tLevelZero
  have e0 : hoSWKey τ 0 (.vLocal 0) = tLevelZero := by
    simp [τ, hoSWKey, updLoc_vLocal_eq, hoLift]
  have hi : InferInst (withNatHostRels maxNat store) lpFamHead lpRulesPart3[61]
      ⟨[], .app "lvl-eq" [tLevelZero, tLevelZero]⟩ :=
    ⟨.app "lvl-eq" [.loc 0, .loc 0], τ, 0, rfl, rfl,
      solWf_zero _ _ (fun i hi => by
        change i < 1 at hi
        have : i = 0 := by omega
        subst this; exact updLoc_vLocal_eq), .nil,
      by simp [hoSW, hoSWAppFrom, hoSWList, e0]⟩
  exact SDerivable.rule (PaperTheory.inferRule hmem hi) (fun _ hp => by simp at hp)

/-- A concrete derivation in the conversion theory: `cv/sort` at `Sort 0`, with its helper
premises derived by the kernel's own `lok/zero` and `leq/refl`. -/
theorem derive_conv_prop {maxNat : Nat} {store : TTerm → Prop} :
    SDerivable (ConvTheory maxNat store convRules) []
      (.app "conv" [.app "Sort" [tLevelZero], .app "Sort" [tLevelZero],
        .app "Sort" [.app "l-succ" [tLevelZero]]]) := by
  let τ : HOSolution := updLoc (updLoc (fun _ => none) 0 tLevelZero) 1 tLevelZero
  have e0 : hoSWKey τ 0 (.vLocal 0) = tLevelZero := by
    simp [τ, hoSWKey, updLoc_vLocal_ne (show (0 : Nat) ≠ 1 by decide), updLoc_vLocal_eq, hoLift]
  have e1 : hoSWKey τ 0 (.vLocal 1) = tLevelZero := by
    simp [τ, hoSWKey, updLoc_vLocal_eq, hoLift]
  have hmem : cvSort ∈ lpRules ++ convRules := List.mem_append_right _ (by simp [convRules])
  have hi : InferInst (withNatHostRels maxNat store) lpFamHead cvSort
      ⟨[.req (.app "lvl-ok" ([.loc 0].map (hoSW τ 0)))] ++
        ([.req (.app "lvl-ok" ([.loc 1].map (hoSW τ 0)))] ++
          ([.req (.app "lvl-eq" ([.loc 0, .loc 1].map (hoSW τ 0)))] ++ [])),
       .app "conv" [.app "Sort" [tLevelZero], .app "Sort" [tLevelZero],
        .app "Sort" [.app "l-succ" [tLevelZero]]]⟩ :=
    ⟨_, τ, 0, rfl, rfl,
      solWf_zero _ _ (fun i hi => by
        change i < 2 at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp [τ, updLoc_vLocal_ne (show (0 : Nat) ≠ 1 by decide), updLoc_vLocal_eq]
        · simp [τ, updLoc_vLocal_eq]),
      .cons .atom (.cons .atom (.cons .atom .nil)),
      by simp [hoSW, hoSWAppFrom, hoSWList, e0, e1]⟩
  refine SDerivable.rule (PaperTheory.inferRule hmem hi) (fun p hp => ?_)
  simp only [List.map_cons, List.map_nil, hoSW, e0, e1, List.append_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact .req derive_lvl_ok_zero
  · exact .req derive_lvl_ok_zero
  · exact .req derive_lvl_eq_zero

/-- Positive end-to-end control: soundness carries the derived conversion at `Sort 0` to
`TypedDefEq` in the empty environment. -/
theorem conv_prop_typedDefEq (pg : ProjGuardPolicy) :
    TypedDefEq true pg RawEnv.empty (fun _ => False) [] .safe []
      (.sort .zero) (.sort .zero) (.sort (.succ .zero)) := by
  have hS : StoreHeadsOnly (fun _ : TTerm => False) := fun _ h => h.elim
  have hst : StoreSim (fun _ : TTerm => False) RawEnv.empty := ⟨fun h => h.elim, fun h => h.elim⟩
  have hΓ : ConvCtx RawEnv.empty [] .safe [] :=
    ⟨ctxOnlyFamHeads_nil, ctxLParamsIn_nil [], fun h => (List.not_mem_nil h).elim,
      fun h => (List.not_mem_nil h).elim⟩
  obtain ⟨t', s', A', ht, hs, hA, _, _, _, hd⟩ :=
    convRules_sound_monomorphic (maxNat := 0) (pg := pg) (eqs := fun _ => False) hS hst
      (fun _ _ h => by cases h) hΓ derive_conv_prop [] [] .nil
  have h0 : trTm [] 0 (.app "Sort" [tLevelZero]) = some (.sort .zero) := by
    simp [trTm, tLevelZero, toKLevel?]
  have h1 : trTm [] 0 (.app "Sort" [.app "l-succ" [tLevelZero]]) = some (.sort (.succ .zero)) := by
    simp [trTm, tLevelZero, toKLevel?]
  rw [h0] at ht hs; rw [h1] at hA
  cases ht; cases hs; cases hA
  exact hd

end Controls

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelConv
