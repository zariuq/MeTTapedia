module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTyping
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTyping
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader

/-!
# Typed Projection Typing of `LeanKernel.tcalc` (Part 4f)

Part 4f of `LeanKernel.tcalc` types a structure projection `(Proj I i s)` with algorithmic premises
(`whnf`, `infer-only`, `is-prop`). This module states the typed variant, in which every `whnf`
premise is a premise of the typed conversion `(conv t s A)` of §4g, and the maybe-Prop flag is the
one of Lean's kernel: the structure is restricted exactly when its sort level normalizes to zero
(`lvl-is-zero`), the `semEqZero` policy of `LeanKernelTypedSpec.projDF`.

* **The typed text.** `projKernelText` is `ty/proj` with the typed 4f helpers in the kernel's own
  syntax. The kernel's reader decodes it to `projRules` (build-time `#guard`). It differs from the
  typed 4f of `LeanKernelTyping` (`ptypeTyGo`, the strict `lvl-is-nz` flag, kept as
  `projRulesStrict`) in the maybe-Prop premise only (`projRules_differ`).
* **The soundness statement.** `ty/proj` reads the store's inductive and constructor entries;
  `StoreIndSim` simulates them as `StoreSim` does signatures. `TypedRulesSound ts pg` is the
  statement of `typingLitRules_sound` for the rules `ts`, with `StoreIndSim` added; it holds for
  `typingLitRules` (`typedRulesSound_lit`).
* **It fails with the projection rules**, under either policy, for two independent reasons, each
  with an environment that satisfies every hypothesis (the Prelude included), a kernel derivation,
  and a proof that no `TypedDefEq` derivation types the projection; in each, every other premise of
  `projDF` holds:
  - the projected field's type is not formed (`FieldGap`, `projRules_not_sound_formation`): `projDF`
    asks `fieldTy : Sort l`, the kernel only converts the walked type to a product;
  - the constructor has more universe parameters than its inductive type (`CtorLpsGap`,
    `projRules_not_sound_ctorLps`): `projDF` asks equal counts, as Lean's kernel does, while the
    kernel compares the levels with the inductive type's parameters only.
  The refutations rest on two invariants of `TypedDefEq`: an undeclared constant that occurs only
  as a binder domain is never a type (`zOk_of_typedDefEq`), and without a structure `projDF` can
  project from, no judgment mentions a projection (`noProj_of_typedDefEq`).
* **Safety.** Like Lean's kernel, `projDF` does not re-check the safety of the structure: an unsafe
  structure reached through a safe definition is projected by the kernel and by `projDF` alike
  (`UnsafeViaDef.agreement`). Safety is checked where constants are typed: if no allowed constant
  is `U`, no derivable judgment types `U` or projects out of it (`typePosOnly_of_typedDefEq`), so in
  a safe declaration an unsafe structure is never projected, while in an unsafe one it is
  (`SafetyControl.refused_safe`, `SafetyControl.typed_unsafe`).
* **Controls.** Positive: in a declaration with universe parameter `u`, the faithful rule types
  `b.1 : α` for `b : Box.{u} α` (`BoxControl.derive`), with `fresh` premise instances for
  universe instantiation and products (`premInst_fresh`, `premInst_freshWith`). Negative: a
  maybe-Prop walk reaches its target only by proving the field a proposition (`walk_hit`); the
  strict rule flags `Box`'s sort maybe-Prop and so asks `α : Prop` (`BoxControl.strict_flag`,
  `BoxControl.strict_demands_prop`); the faithful rule asks the same of the first field of a
  structure whose sort is `Prop` (`prop_structure_field_demands_prop`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypingProj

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

/-! ## 1. The typed text and its decoded rules -/

/-- `ty/proj` and Part 4f of `LeanKernel.tcalc`, typed: every `whnf` premise of 4f is a premise of
the typed conversion of §4g, and the maybe-Prop flag is `lvl-is-zero` of the structure's sort (not
yet installed in the kernel file). -/
def projKernelText : String :=
";; 4d (typed). Projection typing.
(infer ty/proj
  (infer $s $st)
  (proj-type-ty $I $i $s $st $T)
  ------------------------------
  (infer (Proj $I $i $s) $T))

;; 4f (typed). Single-constructor structure projection typing. Each whnf of 4f becomes a conv
;;     premise; the structure's sort comes from the conversion of its type, and is-prop becomes
;;     (check-ty T (Sort l-zero)). Maybe-Prop restriction, as Lean's kernel: when the structure's
;;     sort normalizes to zero, the projected field and every earlier dependent field must be a
;;     Prop.
(infer ptype-ty/go
  (conv $st $wt (Sort $su))
  (e-spine $wt nil (Const $I $us) $args)
  (env-ind $I (ind-entry (ihdr $I $ilps $_) (ind-counts $np $ni $_) (imeta $_ (cons $cnm nil) $_)))
  (same-len $us $ilps tt)
  (Nat.add $np $ni $tot) (list-len $args $tot)
  (lvl-is-zero $su $maybeProp)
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

/-- `ptype-ty/go` with the maybe-Prop flag of Lean's kernel: `(lvl-is-zero su maybeProp)`. -/
def ptypeTyGoZ : PaperRule :=
  { kind := .infer, name := "ptype-ty/go",
    localNames := ["$st", "$wt", "$su", "$I", "$us", "$args", "$ilps", "$_", "$np", "$ni", "$_", "$_",
      "$cnm", "$_", "$tot", "$maybeProp", "$params", "$clps", "$cty", "$nf", "$_", "$idx",
      "$idx1", "$cty'", "$fty", "$s", "$out"],
    prems := [.atom "conv" [(.loc 0), (.loc 1), (.app "Sort" [(.loc 2)])],
      .atom "e-spine" [(.loc 1), (.app "nil" []), (.app "Const" [(.loc 3), (.loc 4)]), (.loc 5)],
      .atom "env-ind" [(.loc 3), (.app "ind-entry" [(.app "ihdr" [(.loc 3), (.loc 6), (.loc 7)]),
        (.app "ind-counts" [(.loc 8), (.loc 9), (.loc 10)]),
        (.app "imeta" [(.loc 11), (.app "cons" [(.loc 12), (.app "nil" [])]), (.loc 13)])])],
      .atom "same-len" [(.loc 4), (.loc 6), (.app "tt" [])],
      .atom "Nat.add" [(.loc 8), (.loc 9), (.loc 14)], .atom "list-len" [(.loc 5), (.loc 14)],
      .atom "lvl-is-zero" [(.loc 2), (.loc 15)],
      .atom "list-take" [(.loc 8), (.loc 5), (.app "some" [(.loc 16)])],
      .atom "env-ctor" [(.loc 12), (.app "ctor-entry" [(.app "ihdr" [(.loc 12), (.loc 17), (.loc 18)]),
        (.loc 3), (.app "cinfo" [(.code 0), (.app "pair" [(.loc 8), (.loc 19)]), (.loc 20)])])],
      .atom "Nat.succ" [(.loc 21), (.loc 22)], .atom "Nat.ble" [(.loc 22), (.loc 19), (.app "tt" [])],
      .atom "inst-lvls" [(.loc 17), (.loc 4), (.loc 18), (.loc 23)],
      .atom "inst-pi-params-ty" [(.loc 23), (.loc 16), (.loc 24)],
      .atom "proj-walk-ty" [(.loc 3), (.loc 25), (.loc 15), (.code 0), (.loc 21), (.loc 24), (.loc 26)]],
    concls := [(.app "proj-type-ty" [(.loc 3), (.loc 21), (.loc 25), (.loc 0), (.loc 26)])] }

/-- The nine decoded rules of the typed text: `ty/proj` and the eight rules of typed 4f. -/
def projRules : List PaperRule :=
  [tyProj, ptypeTyGoZ, ipipTyNil, ipipTyCons, pwalkTyHitType, pwalkTyHitProp, pwalkTyStepType,
   pwalkTyStepPropNdep, pwalkTyStepPropDep]

/-- The same rules with the strict flag of `LeanKernelTyping` (`lvl-is-nz`, then `bool-not`), the
policy `strictNeverZero`. -/
def projRulesStrict : List PaperRule :=
  [tyProj, ptypeTyGo, ipipTyNil, ipipTyCons, pwalkTyHitType, pwalkTyHitProp, pwalkTyStepType,
   pwalkTyStepPropNdep, pwalkTyStepPropDep]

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

-- Build-time check (evaluation): the kernel's reader decodes the embedded text to `projRules`.
#guard match readFile projKernelText with
  | .ok es =>
      match decodeRules (.spine "cons" "nil") es with
      | some rs => es.length == 9 && rs.length == 9 && ruleListBeq rs projRules
      | none => false
  | .error _ => false

/-- Where the faithful rule and the strict rule differ: the first six premises are the same, then
the strict rule computes the maybe-Prop flag by `lvl-is-nz` and `bool-not`, the faithful one by
`lvl-is-zero`. (The remaining premises are the same up to the numbering of the locals.) -/
theorem projRules_differ :
    ptypeTyGoZ.prems.take 6 = ptypeTyGo.prems.take 6 ∧
    ptypeTyGoZ.prems[6]? = some (.atom "lvl-is-zero" [.loc 2, .loc 15]) ∧
    ptypeTyGo.prems[6]? = some (.atom "lvl-is-nz" [.loc 2, .loc 15]) ∧
    ptypeTyGo.prems[7]? = some (.atom "bool-not" [.loc 15, .loc 16]) :=
  ⟨rfl, rfl, rfl, rfl⟩


/-! ## 2. The typed theory with projections -/

theorem projRules_concludeTyping : ConcludesTyping projRules := by
  intro r hr
  simp only [projRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, by decide⟩

theorem litProj_concludeTyping : ConcludesTyping (typingLitRules ++ projRules) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact typingRules_concludeTyping r (typingLitRules_sub r h)
  · exact projRules_concludeTyping r h

/-! ## 3. A soundness statement for projections

`ty/proj` reads the store's inductive and constructor entries (`env-ind`, `env-ctor`), which
`StoreSim` does not cover. `StoreIndSim` is the same simulation for them: each entry is the
environment's record, field by field. `TypedRulesSound ts pg` is the statement of
`typingLitRules_sound` for a rule list `ts`, with `StoreIndSim` added; it holds for
`typingLitRules` (`typedRulesSound_lit`). -/

/-- The inductive entry that a store fact gives `I` is the environment's record of `I`: the same
universe parameters, the translated type, scoped by them, the counts, the block, the constructors
and the flags. -/
def IndSim (E : RawEnv) (I entry : TTerm) : Prop :=
  ∃ (kI : KName) (lps ty alls ctors : TTerm) (np ni nn : Nat) (klps : List KName) (kty : RawExpr)
    (kalls kctors : List KName) (isRec isRefl isUnsafe : Bool),
    toKName? I = some kI ∧
    entry = .app "ind-entry" [.app "ihdr" [I, lps, ty],
      .app "ind-counts" [.code (np : Int), .code (ni : Int), .code (nn : Int)],
      .app "imeta" [alls, ctors, .app "ind-flags" [mkBool isRec, mkBool isRefl, mkBool isUnsafe]]] ∧
    toKNameList? lps = some klps ∧ trTm [] 0 ty = some kty ∧ exprLevelsInScope klps kty = true ∧
    toKNameList? alls = some kalls ∧ toKNameList? ctors = some kctors ∧
    E.lookup kI = some (.inductInfo kI klps kty np ni nn kalls kctors isRec isRefl isUnsafe)

/-- The constructor entry that a store fact gives `c` is the environment's record of `c`. -/
def CtorSim (E : RawEnv) (c entry : TTerm) : Prop :=
  ∃ (kc kI : KName) (lps ty I : TTerm) (cidx np nf : Nat) (klps : List KName) (kty : RawExpr)
    (isUnsafe : Bool),
    toKName? c = some kc ∧ toKName? I = some kI ∧
    entry = .app "ctor-entry" [.app "ihdr" [c, lps, ty], I,
      .app "cinfo" [.code (cidx : Int), .app "pair" [.code (np : Int), .code (nf : Int)],
        mkBool isUnsafe]] ∧
    toKNameList? lps = some klps ∧ trTm [] 0 ty = some kty ∧ exprLevelsInScope klps kty = true ∧
    E.lookup kc = some (.ctorInfo kc klps kty kI cidx np nf isUnsafe)

/-- The kernel store's inductive and constructor entries are those of the environment `E`. -/
structure StoreIndSim (store : TTerm → Prop) (E : RawEnv) : Prop where
  ind : ∀ {I entry : TTerm}, store (.app "env-ind" [I, entry]) → IndSim E I entry
  ctor : ∀ {c entry : TTerm}, store (.app "env-ctor" [c, entry]) → CtorSim E c entry

/-- **The soundness statement** of the typed rules `ts` for `TypedHasType` under the policy `pg`:
the hypotheses of `typingLitRules_sound`, with the store's inductive entries simulated as well. -/
def TypedRulesSound (ts : List PaperRule) (pg : ProjGuardPolicy) : Prop :=
  ∀ (maxNat : Nat) (store : TTerm → Prop) (E : RawEnv) (eqs : RawDefEq → Prop) (kps : List KName)
    (safety : Safety) (Γ : TCtx) (e A : TTerm),
    StoreHeadsOnly store → StoreSim store E → StoreIndSim store E →
    PolyInstConv true pg E eqs kps safety → PreludeLiterals E safety → ConvCtx E kps safety Γ →
    SDerivable (TypingTheory maxNat store ts) Γ (.app "infer" [e, A]) → litsOk e = true →
    TypingMeaning pg E eqs kps safety Γ e A

/-- The statement holds for the rules proved sound in `LeanKernelTyping`, under every policy. -/
theorem typedRulesSound_lit (pg : ProjGuardPolicy) : TypedRulesSound typingLitRules pg :=
  fun _ _ _ _ _ _ _ _ _ hS hst _ hpoly hlit hΓ hd hok =>
    typingLitRules_sound hS hst hpoly hlit hΓ hd hok

/-! ## 4. A derivation kit

Rule instances of the typed theory over any store, rule list and context, read from a list of
values (`tauOf`). Kernel rules are named by their position in the kernel's rule list. -/

section Kit

variable {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule} {Γ : TCtx}

/-- A fact of the store. -/
theorem d_store {a : TTerm} (h : store a) : SDerivable (TypingTheory maxNat store ts) Γ a :=
  SDerivable.rule (r := (⟨[], a⟩ : ScopedInst String TTerm)) (PaperTheory.storeFact (Or.inl h))
    prems_nil

/-- A host relation on numerals. -/
theorem d_host {a : TTerm} (h : natHostRel maxNat a) : SDerivable (TypingTheory maxNat store ts) Γ a :=
  SDerivable.rule (r := (⟨[], a⟩ : ScopedInst String TTerm)) (PaperTheory.storeFact (Or.inr h))
    prems_nil

theorem d_varType {x T : TTerm} {b : Nat}
    (hm : ("Local", Term.app "local-decl" [x, .app "cdecl" [T]]) ∈ Γ)
    (hg : [x, T].all (goodVal b) = true) :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "var-type" [x, T]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 vtyCdecl_eq) rfl) (vs := [x, T]) (bound := b)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil)
    (prems_cons (.req (.assumption hm)) prems_nil) rfl

theorem d_inferVar {x T : TTerm} {b : Nat} (hts : tyVar ∈ ts)
    (hm : ("Local", Term.app "local-decl" [x, .app "cdecl" [T]]) ∈ Γ)
    (hg : [x, T].all (goodVal b) = true) :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "infer" [x, T]) :=
  typing_step (mem_typing_ty hts) (r := tyVar) (vs := [x, T]) (bound := b)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil)
    (prems_cons (.req (d_varType hm hg)) prems_nil) rfl

theorem d_constSig {c sg : TTerm} {b : Nat} (hs : store (.app "env-sig" [c, sg]))
    (hg : [c, sg].all (goodVal b) = true) :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "const-sig" [c, sg]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 csigEnv_eq) rfl) (vs := [c, sg])
    (bound := b) rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil)
    (prems_cons (.req (d_store hs)) prems_nil) rfl

theorem d_safetyOk {saf : TTerm} {b : Nat} (hg : [saf].all (goodVal b) = true) :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "safety-ok" [tSafe, saf]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 safSafe_eq) rfl) (vs := [saf]) (bound := b)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) .nil prems_nil rfl

theorem d_instNil {e : TTerm} {b : Nat} (hg : [e].all (goodVal b) = true) :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "inst-lvls" [tNil, tNil, e, e]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 ilvlNil_eq) rfl) (vs := [e]) (bound := b)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) .nil prems_nil rfl

theorem d_lvlsOkNil : SDerivable (TypingTheory maxNat store ts) Γ (.app "lvls-ok" [tNil]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 lsokNil_eq) rfl) (vs := []) (bound := 0)
    rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem d_lvlsEqNil : SDerivable (TypingTheory maxNat store ts) Γ (.app "lvls-eq" [tNil, tNil]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 63) rfl) rfl) (vs := []) (bound := 0)
    rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem d_listLenNil : SDerivable (TypingTheory maxNat store ts) Γ (.app "list-len" [tNil, .code 0]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 llenNil_eq) rfl) (vs := []) (bound := 0)
    rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem d_eqB (n : Int) :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "eq-b" [.code n, .code n, .app "tt" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 eqbT_eq) rfl) (vs := [.code n]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by simp [goodVal, locallyClosed, noMeta, namesOf,
      hoIsNormal, hoHasText])) .nil prems_nil rfl

theorem d_sameLenNil :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "same-len" [tNil, tNil, .app "tt" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 slenGo_eq) rfl)
    (vs := [tNil, .code 0, tNil, .code 0, .app "tt" []]) (bound := 0)
    rfl rfl (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req d_listLenNil) (prems_cons (.req d_listLenNil)
      (prems_cons (.req (d_eqB 0)) prems_nil))) rfl

/-- `(conv (Const c nil) (Const c nil) T)` for a constant without universe parameters. -/
theorem d_convConst {c T saf : TTerm} {b : Nat}
    (hsig : SDerivable (TypingTheory maxNat store ts) Γ (.app "const-sig" [c, .app "sig" [tNil, T, tSafe]]))
    (hcur : SDerivable (TypingTheory maxNat store ts) Γ (.app "cur-safety" [.app "unit" [], saf]))
    (hg : [c, tNil, T, tSafe, saf, tNil, tNil, T].all (goodVal b) = true) :
    SDerivable (TypingTheory maxNat store ts) Γ
      (.app "conv" [.app "Const" [c, tNil], .app "Const" [c, tNil], T]) := by
  have hg' := hg
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg'
  have hok : SDerivable (TypingTheory maxNat store ts) Γ (.app "safety-ok" [tSafe, saf]) :=
    d_safetyOk (b := b) (by simp [hg'.2.2.2.2.1])
  have hiT : SDerivable (TypingTheory maxNat store ts) Γ (.app "inst-lvls" [tNil, tNil, T, T]) :=
    d_instNil (b := b) (by simp [hg'.2.2.1])
  exact typing_step (mem_typing_conv (by simp [convRules])) (r := cvConst)
    (vs := [c, tNil, T, tSafe, saf, tNil, tNil, T]) (bound := b)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg)
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))
    (prems_cons (.req hsig) (prems_cons (.req hcur)
      (prems_cons (.req hok) (prems_cons (.req d_sameLenNil)
      (prems_cons (.req d_lvlsOkNil) (prems_cons (.req d_lvlsOkNil) (prems_cons (.req d_lvlsEqNil)
      (prems_cons (.req hiT) prems_nil)))))))) rfl

/-- `(conv (Const c nil) val T)` by unfolding a definition `c := val : T` without universe
parameters. -/
theorem d_convDelta {c val hint T saf : TTerm} {b : Nat}
    (hdef : store (.app "env-def" [c, .app "def-info" [tNil, val, hint]]))
    (hsig : SDerivable (TypingTheory maxNat store ts) Γ (.app "const-sig" [c, .app "sig" [tNil, T, tSafe]]))
    (hcur : SDerivable (TypingTheory maxNat store ts) Γ (.app "cur-safety" [.app "unit" [], saf]))
    (hg : [c, tNil, val, hint, T, tSafe, saf, tNil, val, T].all (goodVal b) = true) :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "conv" [.app "Const" [c, tNil], val, T]) := by
  have hg' := hg
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg'
  have hok : SDerivable (TypingTheory maxNat store ts) Γ (.app "safety-ok" [tSafe, saf]) :=
    d_safetyOk (b := b) (by simp [hg'.2.2.2.2.2.2.1])
  have hiv : SDerivable (TypingTheory maxNat store ts) Γ (.app "inst-lvls" [tNil, tNil, val, val]) :=
    d_instNil (b := b) (by simp [hg'.2.2.1])
  have hiT : SDerivable (TypingTheory maxNat store ts) Γ (.app "inst-lvls" [tNil, tNil, T, T]) :=
    d_instNil (b := b) (by simp [hg'.2.2.2.2.1])
  exact typing_step (mem_typing_conv (by simp [convRules])) (r := cvDelta)
    (vs := [c, tNil, val, hint, T, tSafe, saf, tNil, val, T]) (bound := b)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg)
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))
    (prems_cons (.req (d_store hdef)) (prems_cons (.req hsig) (prems_cons (.req hcur)
      (prems_cons (.req hok) (prems_cons (.req d_sameLenNil)
      (prems_cons (.req d_lvlsOkNil)
      (prems_cons (.req hiv)
      (prems_cons (.req hiT) prems_nil)))))))) rfl

end Kit


section KitLevels

variable {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule} {Γ : TCtx}

def tOne : TTerm := .app "l-succ" [tZero]
def tSort1 : TTerm := .app "Sort" [tOne]

theorem d_lvlNormZero : SDerivable (TypingTheory maxNat store ts) Γ (.app "lvl-norm" [tZero, tZero]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 28) rfl) rfl) (vs := []) (bound := 0)
    rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem d_lvlMkSuccZero :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "lvl-mk-succ" [tZero, tOne]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 15) rfl) rfl) (vs := [tZero, tNil, tNil])
    (bound := 0) rfl rfl (solWf_tauOf (by decide) (by decide)) (.cons (.neq (by decide)) .nil)
    prems_nil rfl

theorem d_lvlNormOne : SDerivable (TypingTheory maxNat store ts) Γ (.app "lvl-norm" [tOne, tOne]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 30) rfl) rfl) (vs := [tZero, tZero, tOne])
    (bound := 0) rfl rfl (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req d_lvlNormZero) (prems_cons (.req d_lvlMkSuccZero) prems_nil)) rfl

/-- `(lvl-is-zero (l-succ l-zero) ff)`: the sort `Type` is not `Prop`. -/
theorem d_lvlIsZeroOne :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "lvl-is-zero" [tOne, .app "ff" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 13) rfl) rfl) (vs := [tOne, tOne])
    (bound := 0) rfl rfl (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons (.neq (by decide)) .nil))
    (prems_cons (.req d_lvlNormOne) prems_nil) rfl

theorem d_listTakeZero {xs : TTerm} {b : Nat} (hg : [xs].all (goodVal b) = true) :
    SDerivable (TypingTheory maxNat store ts) Γ (.app "list-take" [.code 0, xs, .app "some" [tNil]]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 80) rfl) rfl) (vs := [xs]) (bound := b)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) .nil prems_nil rfl

end KitLevels

/-! ## 5. Moving a derivation to a larger environment -/

/-- `TypedDefEq` is monotone in the environment. -/
theorem typedDefEq_envMono {ext : Bool} {pg : ProjGuardPolicy} {E E' : RawEnv}
    {eqs : RawDefEq → Prop} {ps : List KName} {safety : Safety}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (hq : QuotInstalled E → QuotInstalled E') {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr}
    (H : TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A) :
    TypedDefEq ext pg E' eqs ps safety Γ e₁ e₂ A := by
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF (hlk h1) h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta (hlk h1) h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 => exact .extra h1 h2 h3 h4 h5 h6
  | bvarZeta h1 h2 => exact .bvarZeta h1 h2
  | letDF h _ _ _ ihA ihv ihb => exact .letDF h ihA ihv ihb
  | zeta h _ _ ihv ihb => exact .zeta h ihv ihb
  | natLitDF h hn _ ih => exact .natLitDF h (hlk hn) ih
  | strLitDF h hs _ ih =>
      obtain ⟨ci, h1, h2⟩ := hs
      exact .strLitDF h ⟨ci, hlk h1, h2⟩ ih
  | quotLiftBeta h hq' h1 h2 _ _ ih1 ih2 => exact .quotLiftBeta h (hq hq') h1 h2 ih1 ih2
  | projDF hext hl hlc hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepLvls hstepNms hstepDoms hstepBodies hstepBis hr0 _ hrnext _ _ _ hallowed
      ihsort ihs ihsteps ihdep ihfinal ihfield =>
      exact .projDF hext (hlk hl) (hlk hlc) hi hparams hindices hls1 hls2 hlsScope
        hctorScope ihsort ihs hrTys hstepLvls hstepNms hstepDoms hstepBodies hstepBis hr0 ihsteps
        hrnext ihdep ihfinal ihfield hallowed
  | projBeta hext hl hlc hi hargs hval _ _ ih1 ih2 =>
      exact .projBeta hext (hlk hl) (hlk hlc) hi hargs hval ih1 ih2
  | structEta hext hl hlc hparams _ _ ihe ihs =>
      exact .structEta hext (hlk hl) (hlk hlc) hparams ihe ihs

theorem declaredAs_extend {E E' : RawEnv} {safety : Safety} {c : KName} {lps : List KName}
    {T : RawExpr} (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (h : DeclaredAs E safety c lps T) : DeclaredAs E' safety c lps T :=
  let ⟨ci, h1, h2⟩ := h
  ⟨ci, hlk h1, h2⟩

/-- The Prelude hypothesis holds in every environment that extends one where it holds. -/
theorem preludeLiterals_extend {E E' : RawEnv} {safety : Safety} (h : PreludeLiterals E safety)
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci) : PreludeLiterals E' safety where
  nat := hlk h.nat
  natZero := declaredAs_extend hlk h.natZero
  natSucc := let ⟨n, bi, d⟩ := h.natSucc; ⟨n, bi, declaredAs_extend hlk d⟩
  char := declaredAs_extend hlk h.char
  charOfNat := let ⟨n, bi, d⟩ := h.charOfNat; ⟨n, bi, declaredAs_extend hlk d⟩
  listNil := let ⟨u, n, bi, d⟩ := h.listNil; ⟨u, n, bi, declaredAs_extend hlk d⟩
  listCons := let ⟨u, n₁, n₂, n₃, bi₁, bi₂, bi₃, d⟩ := h.listCons
    ⟨u, n₁, n₂, n₃, bi₁, bi₂, bi₃, declaredAs_extend hlk d⟩
  string := let ⟨ci, h1, h2⟩ := h.string; ⟨ci, hlk h1, h2⟩
  stringOfList := let ⟨n, bi, d⟩ := h.stringOfList; ⟨n, bi, declaredAs_extend hlk d⟩

/-- `PolyInstConv` passes to an environment that extends `litEnv` by universe-monomorphic
constants. -/
theorem polyInstConv_of_litEnv {pg : ProjGuardPolicy} {E : RawEnv}
    (hlk : ∀ {c ci}, litEnv.lookup c = some ci → E.lookup c = some ci)
    (hnew : ∀ {c ci}, E.lookup c = some ci → ci.levelParams ≠ [] → litEnv.lookup c = some ci) :
    PolyInstConv true pg E (fun _ => False) [] .safe where
  type := fun hc hall hne hls hlen hal hs =>
    let ⟨u, h⟩ := (litEnv_polyInstConv pg).type (hnew hc hne) hall hne hls hlen hal hs
    ⟨u, typedDefEq_envMono hlk (fun hq => absurd hq.1 (by simp [litEnv])) h⟩
  value := fun hc hall hne hdv hls hlen hal hs =>
    typedDefEq_envMono hlk (fun hq => absurd hq.1 (by simp [litEnv]))
      ((litEnv_polyInstConv pg).value (hnew hc hne) hall hne hdv hls hlen hal hs)


/-! ## 6. An invariant: a constant that occurs only as the domain of a binder

If the constant `z` is undeclared and occurs in the environment and the context only as the domain
of a binder, no derivable judgment of `TypedDefEq` has `z` anywhere else: no rule takes the domain
of a binder out of it. In particular `z` is never the type of a term. -/

/-- The term is the constant `z`. -/
def isConstAt (z : KName) : RawExpr → Bool
  | .const c _ => c == z
  | _ => false

/-- `z` occurs in the term only as the domain of a binder. -/
def zOk (z : KName) : RawExpr → Bool
  | .const c _ => c != z
  | .app f a => zOk z f && zOk z a
  | .lam _ t b _ | .forallE _ t b _ => (isConstAt z t || zOk z t) && zOk z b
  | .letE _ t v b _ => zOk z t && zOk z v && zOk z b
  | .proj _ _ s => zOk z s
  | _ => true

theorem isConstAt_eq {z : KName} {t : RawExpr} (h : isConstAt z t = true) :
    ∃ ls, t = .const z ls := by
  cases t <;> simp_all [isConstAt]

theorem isConstAt_lift (z : KName) : ∀ (e : RawExpr) (n c : Nat),
    isConstAt z (e.lift n c) = isConstAt z e
  | .bvar i, n, c => by simp only [RawExpr.lift]; split <;> rfl
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app _ _, _, _ | .lam _ _ _ _, _, _ | .forallE _ _ _ _, _, _ | .letE _ _ _ _ _, _, _
  | .proj _ _ _, _, _ => rfl

theorem zOk_lift (z : KName) : ∀ (e : RawExpr) (n c : Nat), zOk z (e.lift n c) = zOk z e
  | .bvar i, n, c => by simp only [RawExpr.lift]; split <;> rfl
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, n, c => by simp [RawExpr.lift, zOk, zOk_lift z f, zOk_lift z a]
  | .lam _ t b _, n, c => by
      simp [RawExpr.lift, zOk, zOk_lift z t, zOk_lift z b, isConstAt_lift]
  | .forallE _ t b _, n, c => by
      simp [RawExpr.lift, zOk, zOk_lift z t, zOk_lift z b, isConstAt_lift]
  | .letE _ t v b _, n, c => by
      simp [RawExpr.lift, zOk, zOk_lift z t, zOk_lift z v, zOk_lift z b]
  | .proj _ _ s, n, c => by simp [RawExpr.lift, zOk, zOk_lift z s]

/-- Instantiating a binder of a term by a term, both with `z` only as a domain. -/
theorem zOk_inst1 {z : KName} {u : RawExpr} (hu : zOk z u = true) :
    ∀ (e : RawExpr) (c : Nat), zOk z e = true → zOk z (e.inst1 u c) = true
  | .bvar i, c, _ => by
      rw [RawExpr.inst1_bvar]
      split
      · rfl
      · split
        · split
          · rw [zOk_lift]; exact hu
          · exact hu
        · rfl
  | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => h
  | .app f a, c, h => by
      simp only [zOk, Bool.and_eq_true] at h
      have e1 := zOk_inst1 hu f c h.1
      have e2 := zOk_inst1 hu a c h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, zOk, e1, e2]
  | .lam _ t b _, c, h => by
      simp only [zOk, Bool.and_eq_true, Bool.or_eq_true] at h
      have e2 := zOk_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e2
      simp only [RawExpr.inst1, RawExpr.instRev, zOk, e2, Bool.and_true, Bool.or_eq_true]
      rcases h.1 with h1 | h1
      · obtain ⟨ls, rfl⟩ := isConstAt_eq h1
        exact .inl (by simp [RawExpr.instRev, isConstAt])
      · have e1 := zOk_inst1 hu t c h1
        simp only [RawExpr.inst1] at e1
        exact .inr e1
  | .forallE _ t b _, c, h => by
      simp only [zOk, Bool.and_eq_true, Bool.or_eq_true] at h
      have e2 := zOk_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e2
      simp only [RawExpr.inst1, RawExpr.instRev, zOk, e2, Bool.and_true, Bool.or_eq_true]
      rcases h.1 with h1 | h1
      · obtain ⟨ls, rfl⟩ := isConstAt_eq h1
        exact .inl (by simp [RawExpr.instRev, isConstAt])
      · have e1 := zOk_inst1 hu t c h1
        simp only [RawExpr.inst1] at e1
        exact .inr e1
  | .letE _ t v b _, c, h => by
      simp only [zOk, Bool.and_eq_true] at h
      have e1 := zOk_inst1 hu t c h.1.1
      have e2 := zOk_inst1 hu v c h.1.2
      have e3 := zOk_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2 e3
      simp [RawExpr.inst1, RawExpr.instRev, zOk, e1, e2, e3]
  | .proj _ _ s, c, h => by
      simp only [zOk] at h
      have e1 := zOk_inst1 hu s c h
      simp only [RawExpr.inst1] at e1
      simp [RawExpr.inst1, RawExpr.instRev, zOk, e1]

theorem isConstAt_substLevelsRaw (z : KName) (ps : List KName) (ls : List KLevel) :
    ∀ e : RawExpr, isConstAt z (substLevelsRaw ps ls e) = isConstAt z e
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ | .app _ _ | .lam _ _ _ _
  | .forallE _ _ _ _ | .letE _ _ _ _ _ | .proj _ _ _ => rfl

theorem zOk_substLevelsRaw (z : KName) (ps : List KName) (ls : List KLevel) :
    ∀ e : RawExpr, zOk z (substLevelsRaw ps ls e) = zOk z e
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => by
      simp [substLevelsRaw, zOk, zOk_substLevelsRaw z ps ls f, zOk_substLevelsRaw z ps ls a]
  | .lam _ t b _ => by
      simp [substLevelsRaw, zOk, zOk_substLevelsRaw z ps ls t, zOk_substLevelsRaw z ps ls b,
        isConstAt_substLevelsRaw]
  | .forallE _ t b _ => by
      simp [substLevelsRaw, zOk, zOk_substLevelsRaw z ps ls t, zOk_substLevelsRaw z ps ls b,
        isConstAt_substLevelsRaw]
  | .letE _ t v b _ => by
      simp [substLevelsRaw, zOk, zOk_substLevelsRaw z ps ls t, zOk_substLevelsRaw z ps ls v,
        zOk_substLevelsRaw z ps ls b]
  | .proj _ _ s => by simp [substLevelsRaw, zOk, zOk_substLevelsRaw z ps ls s]

/-- `z` occurs in the local declaration only as the domain of a binder. -/
def declZOk (z : KName) : RawLocalDecl → Bool
  | .cdecl t => zOk z t
  | .ldecl t v => zOk z t && zOk z v

theorem lookupTy_zOk {z : KName} {Γ : List RawLocalDecl} {i : Nat} {A : RawExpr}
    (h : LocalTyLookup Γ i A) : Γ.all (declZOk z) = true → zOk z A = true := by
  induction h with
  | zeroC =>
      intro hΓ; simp only [List.all_cons, declZOk, Bool.and_eq_true] at hΓ
      rw [zOk_lift]; exact hΓ.1
  | zeroL =>
      intro hΓ; simp only [List.all_cons, declZOk, Bool.and_eq_true] at hΓ
      rw [zOk_lift]; exact hΓ.1.1
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [zOk_lift]; exact ih hΓ.2

theorem lookupVal_zOk {z : KName} {Γ : List RawLocalDecl} {i : Nat} {v A : RawExpr}
    (h : LocalValLookup Γ i v A) : Γ.all (declZOk z) = true → zOk z v = true ∧ zOk z A = true := by
  induction h with
  | zero =>
      intro hΓ; simp only [List.all_cons, declZOk, Bool.and_eq_true] at hΓ
      rw [zOk_lift, zOk_lift]; exact ⟨hΓ.1.2, hΓ.1.1⟩
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [zOk_lift, zOk_lift]; exact ih hΓ.2

/-- The environment declares neither `z` nor anything that mentions `z` other than as a binder
domain, and the literal expansions do not mention `z`. -/
structure ZOkEnv (z : KName) (E : RawEnv) : Prop where
  decl : ∀ {c ci}, E.lookup c = some ci → c ≠ z
  type : ∀ {c ci}, E.lookup c = some ci → zOk z ci.type = true
  value : ∀ {c ci v}, E.lookup c = some ci → ci.deltaValue? = some v → zOk z v = true
  natLit : ∀ n, zOk z (natLitToRaw n) = true ∧ zOk z (.const KName.natName []) = true
  strLit : ∀ s, zOk z (strLitToRaw s) = true ∧ zOk z (.const KName.stringName []) = true

/-- **The invariant.** Without equations, in a context where `z` occurs only as a binder domain,
every derivable judgment of `TypedDefEq` has `z` only as a binder domain. -/
theorem zOk_of_typedDefEq {z : KName} {E : RawEnv} (hE : ZOkEnv z E) {ext : Bool}
    {pg : ProjGuardPolicy} {ps : List KName} {safety : Safety} {Γ : List RawLocalDecl}
    {e₁ e₂ A : RawExpr} (H : TypedDefEq ext pg E (fun _ => False) ps safety Γ e₁ e₂ A) :
    Γ.all (declZOk z) = true → zOk z e₁ = true ∧ zOk z e₂ = true ∧ zOk z A = true := by
  induction H with
  | bvar hl => intro hΓ; exact ⟨rfl, rfl, lookupTy_zOk hl hΓ⟩
  | symm _ ih => intro hΓ; obtain ⟨a, b, c⟩ := ih hΓ; exact ⟨b, a, c⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | constDF hc =>
      intro _
      have hne := hE.decl hc
      refine ⟨by simp [zOk, hne], by simp [zOk, hne], ?_⟩
      rw [zOk_substLevelsRaw]; exact hE.type hc
  | appDF _ _ ihf iha =>
      intro hΓ
      obtain ⟨hf, hf', hfa⟩ := ihf hΓ
      obtain ⟨ha, ha', _⟩ := iha hΓ
      simp only [zOk, Bool.and_eq_true] at hfa
      exact ⟨by simp [zOk, hf, ha], by simp [zOk, hf', ha'], zOk_inst1 ha _ 0 hfa.2⟩
  | lamDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, declZOk, hA, hΓ])
      exact ⟨by simp [zOk, hA, hb], by simp [zOk, hA', hb'], by simp [zOk, hA, hB]⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', _⟩ := ihb (by simp [List.all_cons, declZOk, hA, hΓ])
      exact ⟨by simp [zOk, hA, hb], by simp [zOk, hA', hb'], rfl⟩
  | defeqDF _ _ ihAB ihe => intro hΓ; exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe iha =>
      intro hΓ
      obtain ⟨ha, _, hA⟩ := iha hΓ
      obtain ⟨he, _, hB⟩ := ihe (by simp [List.all_cons, declZOk, hA, hΓ])
      exact ⟨by simp [zOk, hA, he, ha], zOk_inst1 ha _ 0 he, zOk_inst1 ha _ 0 hB⟩
  | eta _ ih =>
      intro hΓ
      obtain ⟨he, _, hP⟩ := ih hΓ
      simp only [zOk, Bool.and_eq_true] at hP
      exact ⟨by simp [zOk, zOk_lift, hP.1, he], he, by simp [zOk, hP.1, hP.2]⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | delta hc _ hdv =>
      intro _
      have hne := hE.decl hc
      refine ⟨by simp [zOk, hne], ?_, ?_⟩
      · rw [zOk_substLevelsRaw]; exact hE.value hc hdv
      · rw [zOk_substLevelsRaw]; exact hE.type hc
  | extra hdf => exact hdf.elim
  | bvarZeta _ hl => intro hΓ; exact ⟨rfl, (lookupVal_zOk hl hΓ).1, (lookupVal_zOk hl hΓ).2⟩
  | letDF _ _ _ _ ihA ihv ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hv, hv', _⟩ := ihv hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, declZOk, hA, hv, hΓ])
      exact ⟨by simp [zOk, hA, hv, hb], by simp [zOk, hA', hv', hb'], zOk_inst1 hv _ 0 hB⟩
  | zeta _ _ _ ihv ihb =>
      intro hΓ
      obtain ⟨hv, _, hA⟩ := ihv hΓ
      obtain ⟨hb, _, hB⟩ := ihb (by simp [List.all_cons, declZOk, hA, hv, hΓ])
      exact ⟨by simp [zOk, hA, hv, hb], zOk_inst1 hv _ 0 hb, zOk_inst1 hv _ 0 hB⟩
  | @natLitDF _ n _ _ _ _ => intro _; exact ⟨rfl, (hE.natLit n).1, (hE.natLit n).2⟩
  | @strLitDF _ s _ _ _ _ => intro _; exact ⟨rfl, (hE.strLit s).1, (hE.strLit s).2⟩
  | quotLiftBeta _ _ _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihs _ _ _ ihfield =>
      intro hΓ
      exact ⟨by simpa [zOk] using (ihs hΓ).1, by simpa [zOk] using (ihs hΓ).2.1, (ihfield hΓ).1⟩
  | projBeta _ _ _ _ _ _ _ _ ih1 ih2 =>
      intro hΓ
      exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih2 hΓ).2.2⟩
  | structEta _ _ _ _ _ _ ihe ihs =>
      intro hΓ
      exact ⟨(ihe hΓ).1, (ihs hΓ).1, (ihe hΓ).2.2⟩


/-- The names `litEnv` declares. -/
theorem litEnv_lookup_name {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) :
    c = KName.natName ∨ c = KName.natZeroName ∨ c = KName.natSuccName ∨ c = KName.charName ∨
      c = KName.charOfNat ∨ c = KName.listName ∨ c = KName.listNilName ∨ c = KName.listConsName ∨
      c = KName.stringName ∨ c = KName.stringOfList := by
  simp only [litEnv] at h
  split at h
  · next hc => exact .inl hc
  split at h
  · next hc => exact .inr (.inl hc)
  split at h
  · next hc => exact .inr (.inr (.inl hc))
  split at h
  · next hc => exact .inr (.inr (.inr (.inl hc)))
  split at h
  · next hc => exact .inr (.inr (.inr (.inr (.inl hc))))
  split at h
  · next hc => exact .inr (.inr (.inr (.inr (.inr (.inl hc)))))
  split at h
  · next hc => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hc))))))
  split at h
  · next hc => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc)))))))
  split at h
  · next hc => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hc))))))))
  split at h
  · next hc => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hc))))))))
  cases h

/-! ## 7. Candidate gap: the projected field's type is not formed

`projDF` asks the projected field's type to be formed (`fieldTy : Sort fieldLvl`), also when the
structure is not a proposition. The kernel's projection typing, like Lean's (`infer_proj` returns
the domain of the walked telescope), does not form it: `pwalk-ty/hit-type` only converts the walked
type to a product. In an environment whose unfolding is not checked (`delta` does not ask the
unfolded value to be formed), the walked domain need not be a type at all.

The witness: a structure `S : Type` whose constructor's type is a definition `D := Z → S`, with `Z`
undeclared. The kernel types `s.1 : Z` for `s : S`; `Z` is not formed, and no derivation of
`TypedDefEq` types `s.1` at `Z` (`zOk_of_typedDefEq`). Every other premise of `projDF` holds
(`FieldGap.other_premises`). -/

namespace FieldGap

def kS : KName := kN "S"
def kSmk : KName := kN "S.mk"
def kD : KName := kN "D"
def kZ : KName := kN "Z"

def sInfo : RawConstInfo :=
  .inductInfo kS [] (.sort (.succ .zero)) 0 0 0 [kS] [kSmk] false false false
def smkInfo : RawConstInfo := .ctorInfo kSmk [] (.const kD []) kS 0 0 1 false
def dVal : RawExpr := .forallE an (.const kZ []) (.const kS []) biD
def dInfo : RawConstInfo := .defnInfo kD [] (.sort (.succ .zero)) dVal .safe

/-- `litEnv` with the structure `S`, its constructor and the definition `D`. -/
def env : RawEnv where
  lookup n :=
    if n = kS then some sInfo else if n = kSmk then some smkInfo
    else if n = kD then some dInfo else litEnv.lookup n
  quotInit := false

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    (c = kS ∧ ci = sInfo) ∨ (c = kSmk ∧ ci = smkInfo) ∨ (c = kD ∧ ci = dInfo) ∨
      litEnv.lookup c = some ci := by
  simp only [env] at h
  split at h
  · next hc => cases h; exact .inl ⟨hc, rfl⟩
  split at h
  · next hc => cases h; exact .inr (.inl ⟨hc, rfl⟩)
  split at h
  · next hc => cases h; exact .inr (.inr (.inl ⟨hc, rfl⟩))
  exact .inr (.inr (.inr h))

theorem litEnv_not_new {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) :
    c ≠ kS ∧ c ≠ kSmk ∧ c ≠ kD ∧ c ≠ kZ := by
  rcases litEnv_lookup_name h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kS, kSmk, kD, kZ, kN, KName.natName, KName.natZeroName, KName.natSuccName,
      KName.charName, KName.charOfNat, KName.listName, KName.listNilName, KName.listConsName,
      KName.stringName, KName.stringOfList, KName.mkSimple, KName.mkStr2]

theorem env_extends {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) :
    env.lookup c = some ci := by
  obtain ⟨h1, h2, h3, -⟩ := litEnv_not_new h
  simp [env, h1, h2, h3, h]

theorem env_new_mono {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci)
    (hne : ci.levelParams ≠ []) : litEnv.lookup c = some ci := by
  rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h' <;> first | exact absurd rfl hne | exact h'

/-! The store: signatures, the inductive and constructor entries, the definition `D`. -/

def nS : TTerm := nmT "S"
def nSmk : TTerm := nmT "S.mk"
def nD : TTerm := nmT "D"
def tFFF : TTerm := .app "ind-flags" [.app "ff" [], .app "ff" [], .app "ff" []]
def sigS : TTerm := .app "env-sig" [nS, .app "sig" [tNil, tSort1, tSafe]]
def indS : TTerm := .app "env-ind" [nS, .app "ind-entry" [.app "ihdr" [nS, tNil, tSort1],
  .app "ind-counts" [.code 0, .code 0, .code 0],
  .app "imeta" [.app "cons" [nS, tNil], .app "cons" [nSmk, tNil], tFFF]]]
def sigSmk : TTerm := .app "env-sig" [nSmk, .app "sig" [tNil, cT "D", tSafe]]
def ctorSmk : TTerm := .app "env-ctor" [nSmk, .app "ctor-entry" [.app "ihdr" [nSmk, tNil, cT "D"],
  nS, .app "cinfo" [.code 0, .app "pair" [.code 0, .code 1], .app "ff" []]]]
def sigD : TTerm := .app "env-sig" [nD, .app "sig" [tNil, tSort1, tSafe]]
def tDVal : TTerm := .app "Pi" [cT "Z", .lam (cT "S")]
def defD : TTerm := .app "env-def" [nD, .app "def-info" [tNil, tDVal, tHint]]

def store (a : TTerm) : Prop :=
  a = sigS ∨ a = indS ∨ a = sigSmk ∨ a = ctorSmk ∨ a = sigD ∨ a = defD

/-- `s : S`, checked under safe safety. -/
def fvS : TTerm := freshAtom 0
def ctx : TCtx :=
  [("Local", .app "local-decl" [fvS, .app "cdecl" [cT "S"]]),
   ("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

abbrev Th := TypingTheory 8 store (typingLitRules ++ projRules)

theorem store_heads : StoreHeadsOnly store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem env_S : env.lookup kS = some sInfo := by simp [env]
theorem env_Smk : env.lookup kSmk = some smkInfo := by simp [env, kS, kSmk, kN]
theorem env_D : env.lookup kD = some dInfo := by simp [env, kS, kSmk, kD, kN]

theorem storeSim : StoreSim store env where
  sig := by
    intro c sg h
    simp only [store, sigS, indS, sigSmk, ctorSmk, sigD, defD, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · exact ⟨kS, _, tNil, tSort1, tSafe, rfl, env_S, rfl, rfl, rfl, rfl,
        by simp [sInfo, RawConstInfo.isUnsafe], by simp [sInfo, RawConstInfo.isPartial]⟩
    · exact absurd h (by decide)
    · exact ⟨kSmk, _, tNil, cT "D", tSafe, rfl, env_Smk, rfl, rfl, rfl, rfl,
        by simp [smkInfo, RawConstInfo.isUnsafe], by simp [smkInfo, RawConstInfo.isPartial]⟩
    · exact absurd h (by decide)
    · exact ⟨kD, _, tNil, tSort1, tSafe, rfl, env_D, rfl, rfl, rfl, rfl,
        by simp [dInfo, RawConstInfo.isUnsafe], by simp [dInfo, RawConstInfo.isPartial]⟩
    · exact absurd h (by decide)
  defn := by
    intro c info h
    simp only [store, sigS, indS, sigSmk, ctorSmk, sigD, defD, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kD, _, tNil, tDVal, tHint, dVal, rfl, env_D, rfl, rfl, rfl, rfl⟩

theorem storeIndSim : StoreIndSim store env where
  ind := by
    intro I e h
    simp only [store, sigS, indS, sigSmk, ctorSmk, sigD, defD, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kS, tNil, tSort1, .app "cons" [nS, tNil], .app "cons" [nSmk, tNil], 0, 0, 0, [],
      .sort (.succ .zero), [kS], [kSmk], false, false, false, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      env_S⟩
  ctor := by
    intro c e h
    simp only [store, sigS, indS, sigSmk, ctorSmk, sigD, defD, Term.app.injEq, List.cons.injEq,
      and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kSmk, kS, tNil, cT "D", nS, 0, 0, 1, [], .const kD [], false, rfl, rfl, rfl, rfl, rfl,
      rfl, env_Smk⟩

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

theorem prelude : PreludeLiterals env .safe := preludeLiterals_extend litEnv_prelude env_extends

theorem polyInstConv (pg : ProjGuardPolicy) : PolyInstConv true pg env (fun _ => False) [] .safe :=
  polyInstConv_of_litEnv env_extends env_new_mono


/-! The kernel's derivation of `s.1 : Z`. -/

theorem host_add : natHostRel 8 (.app "Nat.add" [.code 0, .code 0, .code 0]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩
theorem host_succ : natHostRel 8 (.app "Nat.succ" [.code 0, .code 1]) := by
  simp [natHostRel, compute]; decide
theorem host_ble : natHostRel 8 (.app "Nat.ble" [.code 1, .code 1, .app "tt" []]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩

theorem mem_ctx_safety : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ ctx := by
  simp [ctx]

theorem derive_convS : SDerivable Th ctx (.app "conv" [cT "S", cT "S", tSort1]) :=
  d_convConst (c := nS) (b := 1) (d_constSig (b := 1) (Or.inl rfl) (by decide))
    (.assumption mem_ctx_safety) (by decide)

theorem derive_spine : SDerivable Th ctx (.app "e-spine" [cT "S", tNil, cT "S", tNil]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 56) rfl) rfl)
    (vs := [cT "S", tNil, tNil, tNil]) (bound := 1) rfl rfl (solWf_tauOf (by decide) (by decide))
    (.cons (.neq (by decide)) .nil) prems_nil rfl

theorem derive_convD : SDerivable Th ctx (.app "conv" [cT "D", tDVal, tSort1]) :=
  d_convDelta (c := nD) (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    (d_constSig (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide))
    (.assumption mem_ctx_safety) (by decide)

theorem derive_ipip : SDerivable Th ctx (.app "inst-pi-params-ty" [cT "D", tNil, cT "D"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ipipTyNil)
    (vs := [cT "D"]) (bound := 1) rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

/-- `pwalk-ty/hit-type`: the walked type `D` converts to `Z → S`; the field's type is `Z`. -/
theorem derive_walk : SDerivable Th ctx
    (.app "proj-walk-ty" [nS, fvS, .app "ff" [], .code 0, .code 0, cT "D", cT "Z"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := pwalkTyHitType)
    (vs := [cT "D", cT "Z", .lam (cT "S"), tOne, nS, fvS, .code 0]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom .nil)
    (prems_cons (.req derive_convD) prems_nil) rfl

theorem derive_ptype : SDerivable Th ctx
    (.app "proj-type-ty" [nS, .code 0, fvS, cT "S", cT "Z"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ptypeTyGoZ)
    (vs := [cT "S", cT "S", tOne, nS, tNil, tNil, tNil, tSort1, .code 0, .code 0, .code 0,
      .app "cons" [nS, tNil], nSmk, tFFF, .code 0, .app "ff" [], tNil, tNil, cT "D", .code 1,
      .app "ff" [], .code 0, .code 1, cT "D", cT "D", fvS, cT "Z"]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))))))))
    (prems_cons (.req derive_convS) (prems_cons (.req derive_spine)
      (prems_cons (.req (d_store (Or.inr (Or.inl rfl)))) (prems_cons (.req d_sameLenNil)
      (prems_cons (.req (d_host host_add)) (prems_cons (.req d_listLenNil)
      (prems_cons (.req d_lvlIsZeroOne) (prems_cons (.req (d_listTakeZero (b := 1) (by decide)))
      (prems_cons (.req (d_store (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (prems_cons (.req (d_host host_succ)) (prems_cons (.req (d_host host_ble))
      (prems_cons (.req (d_instNil (b := 1) (by decide))) (prems_cons (.req derive_ipip)
      (prems_cons (.req derive_walk) prems_nil)))))))))))))) rfl

theorem derive_inferS : SDerivable Th ctx (.app "infer" [fvS, cT "S"]) :=
  d_inferVar (x := fvS) (T := cT "S") (b := 1) (by simp [typingLitRules, typingCoreRules])
    (by simp [ctx]) (by decide)

/-- **The kernel types `s.1 : Z`** with the typed projection rules. -/
theorem derive : SDerivable Th ctx (.app "infer" [.app "Proj" [nS, .code 0, fvS], cT "Z"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := tyProj)
    (vs := [fvS, cT "S", nS, .code 0, cT "Z"]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req derive_inferS) (prems_cons (.req derive_ptype) prems_nil)) rfl

/-! `Z` occurs in `env` only as a binder domain. -/

theorem zOk_charList (cs : List Char) :
    zOk kZ (cs.foldr (fun c acc =>
      .app (.app (.app (.const KName.listConsName [.zero]) (.const KName.charName []))
        (.app (.const KName.charOfNat []) (.natLit c.toNat))) acc)
      (.app (.const KName.listNilName [.zero]) (.const KName.charName []))) = true := by
  induction cs with
  | nil => decide
  | cons c cs ih => simp only [List.foldr_cons, zOk, ih]; decide

theorem zOkEnv : ZOkEnv kZ env where
  decl := by
    intro c ci h
    rcases env_lookup h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h'
    · decide
    · decide
    · decide
    · exact (litEnv_not_new h').2.2.2
  type := by
    intro c ci h
    rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h'
    · decide
    · decide
    · decide
    · rcases litEnv_lookup h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  value := by
    intro c ci v h hv
    rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h'
    · cases hv
    · cases hv
    · cases hv; decide
    · rcases litEnv_lookup h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hv
  natLit := fun n => ⟨by
      cases n with
      | zero => decide
      | succ k => simp only [natLitToRaw, zOk, Bool.and_true]; decide, by decide⟩
  strLit := fun s => ⟨by simp only [strLitToRaw, zOk, zOk_charList]; decide, by decide⟩

theorem locals : LocalsTr true [] (ctxLocals ctx) [0] [.cdecl (.const kS [])] := by
  have h0 : LocalsTr true [] [(fvS, .app "cdecl" [cT "S"])] [0] [.cdecl (.const kS [])] :=
    .cdecl .nil (by simp) (by simp [cT, nmT, trTm, toKName?, toKLevelList?, kS, kN]) rfl
  simpa [ctx, ctxLocals, localEntry?, fvS] using h0

/-- `Z` is not a type in `env`: no sort types it. -/
theorem z_not_formed (pg : ProjGuardPolicy) (v : KLevel) :
    ¬ TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kS [])] (.const kZ [])
      (.sort v) := by
  intro h
  have := (zOk_of_typedDefEq zOkEnv h (by decide)).1
  simp [zOk] at this

/-- Every premise of `projDF` for `s.1` other than the field's formation holds: `S : Type`,
`s : S`, and the constructor's type `D` unfolds to `Z → S`. -/
theorem other_premises (pg : ProjGuardPolicy) :
    TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kS [])] (.const kS [])
      (.sort (.succ .zero)) ∧
    TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kS [])] (.bvar 0)
      (.const kS []) ∧
    TypedDefEq true pg env (fun _ => False) [] .safe [.cdecl (.const kS [])] (.const kD []) dVal
      (.sort (.succ .zero)) := by
  have hS : TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kS [])] (.const kS [])
      (.sort (.succ .zero)) := by
    have h := TypedDefEq.constDF (ext := true) (pg := pg) (eqs := fun _ => False) (ps := [])
      (safety := .safe) (Γ := [.cdecl (.const kS [])]) (ls := []) (ls' := []) env_S
      ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl (by simp) (by simp) rfl .nil
    simpa [sInfo, RawConstInfo.levelParams, RawConstInfo.type, substLevelsRaw, substLevelRaw]
      using h
  refine ⟨hS, ?_, ?_⟩
  · have h := TypedDefEq.bvar (ext := true) (pg := pg) (E := env) (eqs := fun _ => False) (ps := [])
      (safety := .safe) (Γ := [.cdecl (.const kS [])]) (i := 0) .zeroC
    simpa [RawExpr.lift] using h
  · have h := TypedDefEq.delta (ext := true) (pg := pg) (eqs := fun _ => False) (ps := [])
      (safety := .safe) (Γ := [.cdecl (.const kS [])]) (ls := []) env_D
      ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl rfl rfl (by simp) rfl
    simpa [dInfo, RawConstInfo.levelParams, RawConstInfo.type, substLevelsRaw, substLevelRaw, dVal]
      using h

/-- **Witness: the field-formation gap.** `env` satisfies every hypothesis of the soundness
statement (the Prelude included), the kernel derives `(infer (Proj S 0 s) Z)`, and the judgment
does not mean `TypedHasType`: `Z` is no type. -/
theorem fieldFormation_gap_witness (pg : ProjGuardPolicy) :
    StoreHeadsOnly store ∧ StoreSim store env ∧ StoreIndSim store env ∧
    PolyInstConv true pg env (fun _ => False) [] .safe ∧ PreludeLiterals env .safe ∧
    ConvCtx env [] .safe ctx ∧
    SDerivable Th ctx (.app "infer" [.app "Proj" [nS, .code 0, fvS], cT "Z"]) ∧
    litsOk (.app "Proj" [nS, .code 0, fvS]) = true ∧
    ¬ TypingMeaning pg env (fun _ => False) [] .safe ctx (.app "Proj" [nS, .code 0, fvS]) (cT "Z") := by
  refine ⟨store_heads, storeSim, storeIndSim, polyInstConv pg, prelude, convCtx, derive, by decide,
    fun h => ?_⟩
  obtain ⟨e', A', he, hA, _, _, hd⟩ := h [0] [.cdecl (.const kS [])] locals
  have h1 : trTm [0] 0 (.app "Proj" [nS, .code 0, fvS]) = some (.proj kS 0 (.bvar 0)) := by
    simp [trTm, nS, nmT, fvS, freshAtom, toKName?, toNat?, kS, kN]
  have h2 : trTm [0] 0 (cT "Z") = some (.const kZ []) := by
    simp [cT, nmT, trTm, toKName?, toKLevelList?, kZ, kN]
  rw [h1] at he; rw [h2] at hA
  cases he; cases hA
  have := (zOk_of_typedDefEq zOkEnv hd (by decide)).2.2
  simp [zOk] at this

end FieldGap

/-- **The typed projection rules are not sound under the hypotheses of the soundness statement**,
under either policy: the field-formation witness (`FieldGap.fieldFormation_gap_witness`). -/
theorem projRules_not_sound_formation (pg : ProjGuardPolicy) :
    ¬ TypedRulesSound (typingLitRules ++ projRules) pg := by
  intro h
  obtain ⟨hS, hst, hind, hpoly, hlit, hΓ, hd, hok, hno⟩ := FieldGap.fieldFormation_gap_witness pg
  exact hno (h 8 FieldGap.store FieldGap.env (fun _ => False) [] .safe FieldGap.ctx _ _ hS hst hind
    hpoly hlit hΓ hd hok)


/-! ## 8. Two invariants about projections

Without a single-constructor inductive type whose constructor has as many universe parameters as
the type itself, no rule of `TypedDefEq` builds a projection (`noProj_of_typedDefEq`). Safety is
checked where constants are typed: if no constant allowed under the checking safety is `U`, no
derivable judgment types `U` or projects out of it (`typePosOnly_of_typedDefEq`). -/

/-- No projection occurs in the term. -/
def noProj : RawExpr → Bool
  | .proj _ _ _ => false
  | .app f a => noProj f && noProj a
  | .lam _ t b _ | .forallE _ t b _ => noProj t && noProj b
  | .letE _ t v b _ => noProj t && noProj v && noProj b
  | _ => true

theorem noProj_lift : ∀ (e : RawExpr) (n c : Nat), noProj (e.lift n c) = noProj e
  | .bvar i, n, c => by simp only [RawExpr.lift]; split <;> rfl
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, n, c => by simp [RawExpr.lift, noProj, noProj_lift f, noProj_lift a]
  | .lam _ t b _, n, c => by simp [RawExpr.lift, noProj, noProj_lift t, noProj_lift b]
  | .forallE _ t b _, n, c => by simp [RawExpr.lift, noProj, noProj_lift t, noProj_lift b]
  | .letE _ t v b _, n, c => by
      simp [RawExpr.lift, noProj, noProj_lift t, noProj_lift v, noProj_lift b]
  | .proj _ _ _, _, _ => rfl

theorem noProj_inst1 {u : RawExpr} (hu : noProj u = true) :
    ∀ (e : RawExpr) (c : Nat), noProj e = true → noProj (e.inst1 u c) = true
  | .bvar i, c, _ => by
      rw [RawExpr.inst1_bvar]
      split
      · rfl
      · split
        · split
          · rw [noProj_lift]; exact hu
          · exact hu
        · rfl
  | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => h
  | .app f a, c, h => by
      simp only [noProj, Bool.and_eq_true] at h
      have e1 := noProj_inst1 hu f c h.1
      have e2 := noProj_inst1 hu a c h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, noProj, e1, e2]
  | .lam _ t b _, c, h => by
      simp only [noProj, Bool.and_eq_true] at h
      have e1 := noProj_inst1 hu t c h.1
      have e2 := noProj_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, noProj, e1, e2]
  | .forallE _ t b _, c, h => by
      simp only [noProj, Bool.and_eq_true] at h
      have e1 := noProj_inst1 hu t c h.1
      have e2 := noProj_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, noProj, e1, e2]
  | .letE _ t v b _, c, h => by
      simp only [noProj, Bool.and_eq_true] at h
      have e1 := noProj_inst1 hu t c h.1.1
      have e2 := noProj_inst1 hu v c h.1.2
      have e3 := noProj_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2 e3
      simp [RawExpr.inst1, RawExpr.instRev, noProj, e1, e2, e3]
  | .proj _ _ _, _, h => by simp [noProj] at h

theorem noProj_substLevelsRaw (ps : List KName) (ls : List KLevel) :
    ∀ e : RawExpr, noProj (substLevelsRaw ps ls e) = noProj e
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ | .proj _ _ _ => rfl
  | .app f a => by
      simp [substLevelsRaw, noProj, noProj_substLevelsRaw ps ls f, noProj_substLevelsRaw ps ls a]
  | .lam _ t b _ => by
      simp [substLevelsRaw, noProj, noProj_substLevelsRaw ps ls t, noProj_substLevelsRaw ps ls b]
  | .forallE _ t b _ => by
      simp [substLevelsRaw, noProj, noProj_substLevelsRaw ps ls t, noProj_substLevelsRaw ps ls b]
  | .letE _ t v b _ => by
      simp [substLevelsRaw, noProj, noProj_substLevelsRaw ps ls t, noProj_substLevelsRaw ps ls v,
        noProj_substLevelsRaw ps ls b]

theorem noProj_natLitToRaw (n : Nat) : noProj (natLitToRaw n) = true := by
  cases n <;> rfl

theorem noProj_strLitToRaw (s : String) : noProj (strLitToRaw s) = true := by
  have h : ∀ cs : List Char, noProj (cs.foldr (fun c acc =>
      .app (.app (.app (.const KName.listConsName [.zero]) (.const KName.charName []))
        (.app (.const KName.charOfNat []) (.natLit c.toNat))) acc)
      (.app (.const KName.listNilName [.zero]) (.const KName.charName []))) = true := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.foldr_cons, noProj, ih]; rfl
  simp only [strLitToRaw, noProj, h]; rfl

def declNoProj : RawLocalDecl → Bool
  | .cdecl t => noProj t
  | .ldecl t v => noProj t && noProj v

theorem lookupTy_noProj {Γ : List RawLocalDecl} {i : Nat} {A : RawExpr} (h : LocalTyLookup Γ i A) :
    Γ.all declNoProj = true → noProj A = true := by
  induction h with
  | zeroC =>
      intro hΓ; simp only [List.all_cons, declNoProj, Bool.and_eq_true] at hΓ
      rw [noProj_lift]; exact hΓ.1
  | zeroL =>
      intro hΓ; simp only [List.all_cons, declNoProj, Bool.and_eq_true] at hΓ
      rw [noProj_lift]; exact hΓ.1.1
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [noProj_lift]; exact ih hΓ.2

theorem lookupVal_noProj {Γ : List RawLocalDecl} {i : Nat} {v A : RawExpr}
    (h : LocalValLookup Γ i v A) : Γ.all declNoProj = true → noProj v = true ∧ noProj A = true := by
  induction h with
  | zero =>
      intro hΓ; simp only [List.all_cons, declNoProj, Bool.and_eq_true] at hΓ
      rw [noProj_lift, noProj_lift]; exact ⟨hΓ.1.2, hΓ.1.1⟩
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [noProj_lift, noProj_lift]; exact ih hΓ.2

/-- No signature or unfolding of the environment mentions a projection, and no single-constructor
inductive type of it is a structure `projDF` can project from: its constructor has a different
number of universe parameters. -/
structure NoProjEnv (E : RawEnv) : Prop where
  type : ∀ {c ci}, E.lookup c = some ci → noProj ci.type = true
  value : ∀ {c ci v}, E.lookup c = some ci → ci.deltaValue? = some v → noProj v = true
  noStruct : ∀ {tn indLps indTy nP nI nN allNms ctorNm isRec isRefl uInd ctorLps ctorTy nF uCtor},
    E.lookup tn = some (.inductInfo tn indLps indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
    E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy tn 0 nP nF uCtor) →
    indLps.length ≠ ctorLps.length

/-- **The invariant.** Without equations, if no single-constructor inductive type can be projected
from, no derivable judgment of `TypedDefEq` in a context without projections mentions a
projection. -/
theorem noProj_of_typedDefEq {E : RawEnv} {safety : Safety} (hE : NoProjEnv E)
    {ext : Bool} {pg : ProjGuardPolicy} {ps : List KName} {Γ : List RawLocalDecl}
    {e₁ e₂ A : RawExpr} (H : TypedDefEq ext pg E (fun _ => False) ps safety Γ e₁ e₂ A) :
    Γ.all declNoProj = true → noProj e₁ = true ∧ noProj e₂ = true ∧ noProj A = true := by
  induction H with
  | bvar hl => intro hΓ; exact ⟨rfl, rfl, lookupTy_noProj hl hΓ⟩
  | symm _ ih => intro hΓ; obtain ⟨a, b, c⟩ := ih hΓ; exact ⟨b, a, c⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | constDF hc =>
      intro _
      exact ⟨rfl, rfl, by rw [noProj_substLevelsRaw]; exact hE.type hc⟩
  | appDF _ _ ihf iha =>
      intro hΓ
      obtain ⟨hf, hf', hfa⟩ := ihf hΓ
      obtain ⟨ha, ha', _⟩ := iha hΓ
      simp only [noProj, Bool.and_eq_true] at hfa
      exact ⟨by simp [noProj, hf, ha], by simp [noProj, hf', ha'], noProj_inst1 ha _ 0 hfa.2⟩
  | lamDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, declNoProj, hA, hΓ])
      exact ⟨by simp [noProj, hA, hb], by simp [noProj, hA', hb'], by simp [noProj, hA, hB]⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', _⟩ := ihb (by simp [List.all_cons, declNoProj, hA, hΓ])
      exact ⟨by simp [noProj, hA, hb], by simp [noProj, hA', hb'], rfl⟩
  | defeqDF _ _ ihAB ihe => intro hΓ; exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe iha =>
      intro hΓ
      obtain ⟨ha, _, hA⟩ := iha hΓ
      obtain ⟨he, _, hB⟩ := ihe (by simp [List.all_cons, declNoProj, hA, hΓ])
      exact ⟨by simp [noProj, hA, he, ha], noProj_inst1 ha _ 0 he, noProj_inst1 ha _ 0 hB⟩
  | eta _ ih =>
      intro hΓ
      obtain ⟨he, _, hP⟩ := ih hΓ
      simp only [noProj, Bool.and_eq_true] at hP
      exact ⟨by simp [noProj, noProj_lift, hP.1, he], he, by simp [noProj, hP.1, hP.2]⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | delta hc _ hdv =>
      intro _
      exact ⟨rfl, by rw [noProj_substLevelsRaw]; exact hE.value hc hdv,
        by rw [noProj_substLevelsRaw]; exact hE.type hc⟩
  | extra hdf => exact hdf.elim
  | bvarZeta _ hl => intro hΓ; exact ⟨rfl, (lookupVal_noProj hl hΓ).1, (lookupVal_noProj hl hΓ).2⟩
  | letDF _ _ _ _ ihA ihv ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hv, hv', _⟩ := ihv hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, declNoProj, hA, hv, hΓ])
      exact ⟨by simp [noProj, hA, hv, hb], by simp [noProj, hA', hv', hb'], noProj_inst1 hv _ 0 hB⟩
  | zeta _ _ _ ihv ihb =>
      intro hΓ
      obtain ⟨hv, _, hA⟩ := ihv hΓ
      obtain ⟨hb, _, hB⟩ := ihb (by simp [List.all_cons, declNoProj, hA, hv, hΓ])
      exact ⟨by simp [noProj, hA, hv, hb], noProj_inst1 hv _ 0 hb, noProj_inst1 hv _ 0 hB⟩
  | @natLitDF _ n _ _ _ _ => intro _; exact ⟨rfl, noProj_natLitToRaw n, rfl⟩
  | @strLitDF _ s _ _ _ _ => intro _; exact ⟨rfl, noProj_strLitToRaw s, rfl⟩
  | quotLiftBeta _ _ _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | projDF _ hl hlc _ _ _ hls1 hls2 =>
      exact (hE.noStruct hl hlc (hls1.symm.trans hls2)).elim
  | projBeta _ _ _ _ _ _ _ _ ih1 _ =>
      intro hΓ
      have := (ih1 hΓ).1
      simp [noProj] at this
  | structEta _ _ _ _ _ _ ihe ihs =>
      intro hΓ
      exact ⟨(ihe hΓ).1, (ihs hΓ).1, (ihe hΓ).2.2⟩


/-- `U` occurs in the term only inside the domain of a `λ` or the type of a `let`, the positions
into which the rules move a type (`beta`, `eta`, `zeta`), and nothing is projected out of `U`. -/
def typePosOnly (U : KName) : RawExpr → Bool
  | .const c _ => c != U
  | .app f a => typePosOnly U f && typePosOnly U a
  | .lam _ _ b _ => typePosOnly U b
  | .forallE _ t b _ => typePosOnly U t && typePosOnly U b
  | .letE _ _ v b _ => typePosOnly U v && typePosOnly U b
  | .proj tn _ s => tn != U && typePosOnly U s
  | _ => true

theorem typePosOnly_lift (U : KName) :
    ∀ (e : RawExpr) (n c : Nat), typePosOnly U (e.lift n c) = typePosOnly U e
  | .bvar i, n, c => by simp only [RawExpr.lift]; split <;> rfl
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, n, c => by
      simp [RawExpr.lift, typePosOnly, typePosOnly_lift U f, typePosOnly_lift U a]
  | .lam _ _ b _, n, c => by simp [RawExpr.lift, typePosOnly, typePosOnly_lift U b]
  | .forallE _ t b _, n, c => by
      simp [RawExpr.lift, typePosOnly, typePosOnly_lift U t, typePosOnly_lift U b]
  | .letE _ _ v b _, n, c => by
      simp [RawExpr.lift, typePosOnly, typePosOnly_lift U v, typePosOnly_lift U b]
  | .proj _ _ s, n, c => by simp [RawExpr.lift, typePosOnly, typePosOnly_lift U s]

theorem typePosOnly_inst1 {U : KName} {u : RawExpr} (hu : typePosOnly U u = true) :
    ∀ (e : RawExpr) (c : Nat), typePosOnly U e = true → typePosOnly U (e.inst1 u c) = true
  | .bvar i, c, _ => by
      rw [RawExpr.inst1_bvar]
      split
      · rfl
      · split
        · split
          · rw [typePosOnly_lift]; exact hu
          · exact hu
        · rfl
  | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => h
  | .app f a, c, h => by
      simp only [typePosOnly, Bool.and_eq_true] at h
      have e1 := typePosOnly_inst1 hu f c h.1
      have e2 := typePosOnly_inst1 hu a c h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, typePosOnly, e1, e2]
  | .lam _ _ b _, c, h => by
      simp only [typePosOnly] at h
      have e2 := typePosOnly_inst1 hu b (c + 1) h
      simp only [RawExpr.inst1] at e2
      simp [RawExpr.inst1, RawExpr.instRev, typePosOnly, e2]
  | .forallE _ t b _, c, h => by
      simp only [typePosOnly, Bool.and_eq_true] at h
      have e1 := typePosOnly_inst1 hu t c h.1
      have e2 := typePosOnly_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e1 e2
      simp [RawExpr.inst1, RawExpr.instRev, typePosOnly, e1, e2]
  | .letE _ _ v b _, c, h => by
      simp only [typePosOnly, Bool.and_eq_true] at h
      have e2 := typePosOnly_inst1 hu v c h.1
      have e3 := typePosOnly_inst1 hu b (c + 1) h.2
      simp only [RawExpr.inst1] at e2 e3
      simp [RawExpr.inst1, RawExpr.instRev, typePosOnly, e2, e3]
  | .proj _ _ s, c, h => by
      simp only [typePosOnly, Bool.and_eq_true] at h
      have e1 := typePosOnly_inst1 hu s c h.2
      simp only [RawExpr.inst1] at e1
      simp only [RawExpr.inst1, RawExpr.instRev, typePosOnly, h.1, e1, Bool.and_self]

theorem typePosOnly_substLevelsRaw (U : KName) (ps : List KName) (ls : List KLevel) :
    ∀ e : RawExpr, typePosOnly U (substLevelsRaw ps ls e) = typePosOnly U e
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => by
      simp [substLevelsRaw, typePosOnly, typePosOnly_substLevelsRaw U ps ls f,
        typePosOnly_substLevelsRaw U ps ls a]
  | .lam _ _ b _ => by
      simp [substLevelsRaw, typePosOnly, typePosOnly_substLevelsRaw U ps ls b]
  | .forallE _ t b _ => by
      simp [substLevelsRaw, typePosOnly, typePosOnly_substLevelsRaw U ps ls t,
        typePosOnly_substLevelsRaw U ps ls b]
  | .letE _ _ v b _ => by
      simp [substLevelsRaw, typePosOnly, typePosOnly_substLevelsRaw U ps ls v,
        typePosOnly_substLevelsRaw U ps ls b]
  | .proj _ _ s => by simp [substLevelsRaw, typePosOnly, typePosOnly_substLevelsRaw U ps ls s]

/-- The head of an application whose arguments mention `U` only in type positions. -/
theorem typePosOnly_mkAppList {U : KName} :
    ∀ {h : RawExpr} {args : List RawExpr},
      typePosOnly U (RawExpr.mkAppList h args) = true → typePosOnly U h = true
  | _, [], hh => hh
  | h, a :: as, hh => by
      have := typePosOnly_mkAppList (h := .app h a) (args := as) hh
      simp only [typePosOnly, Bool.and_eq_true] at this
      exact this.1

/-- A `let` value of the context mentions `U` only in type positions. -/
def declTypePosOnly (U : KName) : RawLocalDecl → Bool
  | .cdecl _ => true
  | .ldecl _ v => typePosOnly U v

theorem lookupVal_typePosOnly {U : KName} {Γ : List RawLocalDecl} {i : Nat} {v A : RawExpr}
    (h : LocalValLookup Γ i v A) : Γ.all (declTypePosOnly U) = true → typePosOnly U v = true := by
  induction h with
  | zero =>
      intro hΓ; simp only [List.all_cons, declTypePosOnly, Bool.and_eq_true] at hΓ
      rw [typePosOnly_lift]; exact hΓ.1
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [typePosOnly_lift]; exact ih hΓ.2

/-- No constant allowed under `safety` is `U`, and no unfolding or literal expansion mentions `U`
outside a type position. -/
structure TypePosOnlyEnv (U : KName) (E : RawEnv) (safety : Safety) : Prop where
  allowed : ∀ {c ci}, E.lookup c = some ci → constAllowed safety ci → c ≠ U
  value : ∀ {c ci v}, E.lookup c = some ci → ci.deltaValue? = some v → typePosOnly U v = true
  natLit : ∀ n, typePosOnly U (natLitToRaw n) = true
  strLit : ∀ s, typePosOnly U (strLitToRaw s) = true

/-- **The invariant: safety is checked where constants are typed.** Without equations, if no
constant allowed under the checking safety is `U`, the terms of every derivable judgment of
`TypedDefEq` mention `U` only in type positions and project nothing out of it. So `U` is never
typed, and no structure whose type is headed by `U` is projected; the types of the judgment and of
the context may mention `U` freely. -/
theorem typePosOnly_of_typedDefEq {U : KName} {E : RawEnv} {safety : Safety}
    (hE : TypePosOnlyEnv U E safety) {ext : Bool} {pg : ProjGuardPolicy} {ps : List KName}
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr}
    (H : TypedDefEq ext pg E (fun _ => False) ps safety Γ e₁ e₂ A) :
    Γ.all (declTypePosOnly U) = true → typePosOnly U e₁ = true ∧ typePosOnly U e₂ = true := by
  induction H with
  | bvar => intro _; exact ⟨rfl, rfl⟩
  | symm _ ih => intro hΓ; exact ⟨(ih hΓ).2, (ih hΓ).1⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2⟩
  | sortDF => intro _; exact ⟨rfl, rfl⟩
  | constDF hc hall =>
      intro _
      have hne := hE.allowed hc hall
      exact ⟨by simp [typePosOnly, hne], by simp [typePosOnly, hne]⟩
  | appDF _ _ ihf iha =>
      intro hΓ
      exact ⟨by simp [typePosOnly, (ihf hΓ).1, (iha hΓ).1],
        by simp [typePosOnly, (ihf hΓ).2, (iha hΓ).2]⟩
  | lamDF _ _ _ ihb =>
      intro hΓ
      have hb := ihb (by simp [List.all_cons, declTypePosOnly, hΓ])
      exact ⟨by simp [typePosOnly, hb.1], by simp [typePosOnly, hb.2]⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      have hb := ihb (by simp [List.all_cons, declTypePosOnly, hΓ])
      exact ⟨by simp [typePosOnly, (ihA hΓ).1, hb.1], by simp [typePosOnly, (ihA hΓ).2, hb.2]⟩
  | defeqDF _ _ _ ihe => intro hΓ; exact ihe hΓ
  | beta _ _ ihe iha =>
      intro hΓ
      have he := (ihe (by simp [List.all_cons, declTypePosOnly, hΓ])).1
      have ha := (iha hΓ).1
      exact ⟨by simp [typePosOnly, he, ha], typePosOnly_inst1 ha _ 0 he⟩
  | eta _ ih =>
      intro hΓ
      have he := (ih hΓ).1
      exact ⟨by simp [typePosOnly, typePosOnly_lift, he], he⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1⟩
  | delta hc hall hdv =>
      intro _
      have hne := hE.allowed hc hall
      refine ⟨by simp [typePosOnly, hne], ?_⟩
      rw [typePosOnly_substLevelsRaw]; exact hE.value hc hdv
  | extra hdf => exact hdf.elim
  | bvarZeta _ hl => intro hΓ; exact ⟨rfl, lookupVal_typePosOnly hl hΓ⟩
  | letDF _ _ _ _ _ ihv ihb =>
      intro hΓ
      have hv := ihv hΓ
      have hb := ihb (by simp [List.all_cons, declTypePosOnly, hv.1, hΓ])
      exact ⟨by simp [typePosOnly, hv.1, hb.1], by simp [typePosOnly, hv.2, hb.2]⟩
  | zeta _ _ _ ihv ihb =>
      intro hΓ
      have hv := (ihv hΓ).1
      have hb := (ihb (by simp [List.all_cons, declTypePosOnly, hv, hΓ])).1
      exact ⟨by simp [typePosOnly, hv, hb], typePosOnly_inst1 hv _ 0 hb⟩
  | @natLitDF _ n _ _ _ _ => intro _; exact ⟨rfl, hE.natLit n⟩
  | @strLitDF _ s _ _ _ _ => intro _; exact ⟨rfl, hE.strLit s⟩
  | quotLiftBeta _ _ _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1⟩
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihsort ihs _ _ _ _ =>
      intro hΓ
      have hne : typePosOnly U (.const _ _) = true := typePosOnly_mkAppList (ihsort hΓ).1
      simp only [typePosOnly] at hne
      exact ⟨by simp [typePosOnly, hne, (ihs hΓ).1], by simp [typePosOnly, hne, (ihs hΓ).2]⟩
  | projBeta _ _ _ _ _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1⟩
  | structEta _ _ _ _ _ _ ihe ihs => intro hΓ; exact ⟨(ihe hΓ).1, (ihs hΓ).1⟩

/-! ### Safety at projections: an unsafe structure reached through a safe definition

`U : Type` is an unsafe structure whose unsafe constructor has the type `D2 := Prop → U`, and
`D1 := U` is a safe definition. In a safe declaration with `s : D1`, the kernel converts `D1` to `U`
and types `s.1 : Prop`, without checking the safety of `U`, as Lean's kernel does. `projDF` types
the same projection (`UnsafeViaDef.agreement`): `U : Type` is derived by unfolding `D1`, and the
safety of `U` is not re-checked at the projection. Such an environment is not well formed: the
safe definition `D1 := U` is refused at admission, since its value is typed only by `constDF`,
which asks `U` to be allowed (`SafetyControl`). -/

namespace UnsafeViaDef

def kU : KName := kN "U"
def kUmk : KName := kN "U.mk"
def kD1 : KName := kN "D1"
def kD2 : KName := kN "D2"

def uInfo : RawConstInfo :=
  .inductInfo kU [] (.sort (.succ .zero)) 0 0 0 [kU] [kUmk] false false true
def umkInfo : RawConstInfo := .ctorInfo kUmk [] (.const kD2 []) kU 0 0 1 true
def d1Info : RawConstInfo := .defnInfo kD1 [] (.sort (.succ .zero)) (.const kU []) .safe
def d2Val : RawExpr := .forallE an (.sort .zero) (.const kU []) biD
def d2Info : RawConstInfo := .defnInfo kD2 [] (.sort (.succ .zero)) d2Val .safe

/-- `litEnv` with the unsafe structure `U`, its constructor, and the definitions `D1`, `D2`. -/
def env : RawEnv where
  lookup n :=
    if n = kU then some uInfo else if n = kUmk then some umkInfo
    else if n = kD1 then some d1Info else if n = kD2 then some d2Info else litEnv.lookup n
  quotInit := false

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    (c = kU ∧ ci = uInfo) ∨ (c = kUmk ∧ ci = umkInfo) ∨ (c = kD1 ∧ ci = d1Info) ∨
      (c = kD2 ∧ ci = d2Info) ∨ litEnv.lookup c = some ci := by
  simp only [env] at h
  split at h
  · next hc => cases h; exact .inl ⟨hc, rfl⟩
  split at h
  · next hc => cases h; exact .inr (.inl ⟨hc, rfl⟩)
  split at h
  · next hc => cases h; exact .inr (.inr (.inl ⟨hc, rfl⟩))
  split at h
  · next hc => cases h; exact .inr (.inr (.inr (.inl ⟨hc, rfl⟩)))
  exact .inr (.inr (.inr (.inr h)))

theorem litEnv_not_new {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) :
    c ≠ kU ∧ c ≠ kUmk ∧ c ≠ kD1 ∧ c ≠ kD2 := by
  rcases litEnv_lookup_name h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kU, kUmk, kD1, kD2, kN, KName.natName, KName.natZeroName, KName.natSuccName,
      KName.charName, KName.charOfNat, KName.listName, KName.listNilName, KName.listConsName,
      KName.stringName, KName.stringOfList, KName.mkSimple, KName.mkStr2]

theorem env_extends {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) :
    env.lookup c = some ci := by
  obtain ⟨h1, h2, h3, h4⟩ := litEnv_not_new h
  simp [env, h1, h2, h3, h4, h]

theorem env_new_mono {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci)
    (hne : ci.levelParams ≠ []) : litEnv.lookup c = some ci := by
  rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h' <;>
    first | exact absurd rfl hne | exact h'

theorem env_U : env.lookup kU = some uInfo := by simp [env]
theorem env_Umk : env.lookup kUmk = some umkInfo := by simp [env, kU, kUmk, kN]
theorem env_D1 : env.lookup kD1 = some d1Info := by simp [env, kU, kUmk, kD1, kN]
theorem env_D2 : env.lookup kD2 = some d2Info := by simp [env, kU, kUmk, kD1, kD2, kN]

def nU : TTerm := nmT "U"
def nUmk : TTerm := nmT "U.mk"
def nD1 : TTerm := nmT "D1"
def nD2 : TTerm := nmT "D2"
def tUnsafe : TTerm := .app "s-unsafe" []
def tFFT : TTerm := .app "ind-flags" [.app "ff" [], .app "ff" [], .app "tt" []]
def sigU : TTerm := .app "env-sig" [nU, .app "sig" [tNil, tSort1, tUnsafe]]
def indU : TTerm := .app "env-ind" [nU, .app "ind-entry" [.app "ihdr" [nU, tNil, tSort1],
  .app "ind-counts" [.code 0, .code 0, .code 0],
  .app "imeta" [.app "cons" [nU, tNil], .app "cons" [nUmk, tNil], tFFT]]]
def sigUmk : TTerm := .app "env-sig" [nUmk, .app "sig" [tNil, cT "D2", tUnsafe]]
def ctorUmk : TTerm := .app "env-ctor" [nUmk, .app "ctor-entry" [.app "ihdr" [nUmk, tNil, cT "D2"],
  nU, .app "cinfo" [.code 0, .app "pair" [.code 0, .code 1], .app "tt" []]]]
def sigD1 : TTerm := .app "env-sig" [nD1, .app "sig" [tNil, tSort1, tSafe]]
def defD1 : TTerm := .app "env-def" [nD1, .app "def-info" [tNil, cT "U", tHint]]
def sigD2 : TTerm := .app "env-sig" [nD2, .app "sig" [tNil, tSort1, tSafe]]
def tD2Val : TTerm := .app "Pi" [tProp, .lam (cT "U")]
def defD2 : TTerm := .app "env-def" [nD2, .app "def-info" [tNil, tD2Val, tHint]]

def store (a : TTerm) : Prop :=
  a = sigU ∨ a = indU ∨ a = sigUmk ∨ a = ctorUmk ∨ a = sigD1 ∨ a = defD1 ∨ a = sigD2 ∨ a = defD2

/-- `s : D1`, checked under safe safety. -/
def fvS : TTerm := freshAtom 0
def ctx : TCtx :=
  [("Local", .app "local-decl" [fvS, .app "cdecl" [cT "D1"]]),
   ("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

abbrev Th := TypingTheory 8 store (typingLitRules ++ projRules)

theorem store_heads : StoreHeadsOnly store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem storeSim : StoreSim store env where
  sig := by
    intro c sg h
    simp only [store, sigU, indU, sigUmk, ctorUmk, sigD1, defD1, sigD2, defD2, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ |
      ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨kU, _, tNil, tSort1, tUnsafe, rfl, env_U, rfl, rfl, rfl, rfl,
        fun _ => rfl, by simp [uInfo, RawConstInfo.isPartial]⟩
    · exact ⟨kUmk, _, tNil, cT "D2", tUnsafe, rfl, env_Umk, rfl, rfl, rfl, rfl,
        fun _ => rfl, by simp [umkInfo, RawConstInfo.isPartial]⟩
    · exact ⟨kD1, _, tNil, tSort1, tSafe, rfl, env_D1, rfl, rfl, rfl, rfl,
        by simp [d1Info, RawConstInfo.isUnsafe], by simp [d1Info, RawConstInfo.isPartial]⟩
    · exact ⟨kD2, _, tNil, tSort1, tSafe, rfl, env_D2, rfl, rfl, rfl, rfl,
        by simp [d2Info, RawConstInfo.isUnsafe], by simp [d2Info, RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [store, sigU, indU, sigUmk, ctorUmk, sigD1, defD1, sigD2, defD2, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ |
      ⟨-, rfl, rfl⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨kD1, _, tNil, cT "U", tHint, .const kU [], rfl, env_D1, rfl, rfl,
        by simp [cT, nmT, trTm, toKName?, toKLevelList?, kU, kN], rfl⟩
    · exact ⟨kD2, _, tNil, tD2Val, tHint, d2Val, rfl, env_D2, rfl, rfl, rfl, rfl⟩

theorem storeIndSim : StoreIndSim store env where
  ind := by
    intro I e h
    simp only [store, sigU, indU, sigUmk, ctorUmk, sigD1, defD1, sigD2, defD2, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kU, tNil, tSort1, .app "cons" [nU, tNil], .app "cons" [nUmk, tNil], 0, 0, 0, [],
      .sort (.succ .zero), [kU], [kUmk], false, false, true, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      env_U⟩
  ctor := by
    intro c e h
    simp only [store, sigU, indU, sigUmk, ctorUmk, sigD1, defD1, sigD2, defD2, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kUmk, kU, tNil, cT "D2", nU, 0, 0, 1, [], .const kD2 [], true, rfl, rfl, rfl, rfl, rfl,
      rfl, env_Umk⟩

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

theorem prelude : PreludeLiterals env .safe := preludeLiterals_extend litEnv_prelude env_extends

theorem polyInstConv (pg : ProjGuardPolicy) : PolyInstConv true pg env (fun _ => False) [] .safe :=
  polyInstConv_of_litEnv env_extends env_new_mono

/-! The kernel's derivation of `s.1 : Prop`. -/

theorem mem_ctx_safety : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ ctx := by
  simp [ctx]

theorem derive_inferS : SDerivable Th ctx (.app "infer" [fvS, cT "D1"]) :=
  d_inferVar (x := fvS) (T := cT "D1") (b := 1) (by simp [typingLitRules, typingCoreRules])
    (by simp [ctx]) (by decide)

theorem derive_convD1 : SDerivable Th ctx (.app "conv" [cT "D1", cT "U", tSort1]) :=
  d_convDelta (c := nD1) (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (d_constSig (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide))
    (.assumption mem_ctx_safety) (by decide)

theorem derive_spine : SDerivable Th ctx (.app "e-spine" [cT "U", tNil, cT "U", tNil]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 56) rfl) rfl)
    (vs := [cT "U", tNil, tNil, tNil]) (bound := 1) rfl rfl (solWf_tauOf (by decide) (by decide))
    (.cons (.neq (by decide)) .nil) prems_nil rfl

theorem derive_convD2 : SDerivable Th ctx (.app "conv" [cT "D2", tD2Val, tSort1]) :=
  d_convDelta (c := nD2) (b := 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (d_constSig (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      (by decide))
    (.assumption mem_ctx_safety) (by decide)

theorem derive_ipip : SDerivable Th ctx (.app "inst-pi-params-ty" [cT "D2", tNil, cT "D2"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ipipTyNil)
    (vs := [cT "D2"]) (bound := 1) rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem derive_walk : SDerivable Th ctx
    (.app "proj-walk-ty" [nU, fvS, .app "ff" [], .code 0, .code 0, cT "D2", tProp]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := pwalkTyHitType)
    (vs := [cT "D2", tProp, .lam (cT "U"), tOne, nU, fvS, .code 0]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom .nil)
    (prems_cons (.req derive_convD2) prems_nil) rfl

theorem derive_ptype : SDerivable Th ctx
    (.app "proj-type-ty" [nU, .code 0, fvS, cT "D1", tProp]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ptypeTyGoZ)
    (vs := [cT "D1", cT "U", tOne, nU, tNil, tNil, tNil, tSort1, .code 0, .code 0, .code 0,
      .app "cons" [nU, tNil], nUmk, tFFT, .code 0, .app "ff" [], tNil, tNil, cT "D2", .code 1,
      .app "tt" [], .code 0, .code 1, cT "D2", cT "D2", fvS, tProp]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))))))))
    (prems_cons (.req derive_convD1) (prems_cons (.req derive_spine)
      (prems_cons (.req (d_store (Or.inr (Or.inl rfl)))) (prems_cons (.req d_sameLenNil)
      (prems_cons (.req (d_host FieldGap.host_add)) (prems_cons (.req d_listLenNil)
      (prems_cons (.req d_lvlIsZeroOne) (prems_cons (.req (d_listTakeZero (b := 1) (by decide)))
      (prems_cons (.req (d_store (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (prems_cons (.req (d_host FieldGap.host_succ)) (prems_cons (.req (d_host FieldGap.host_ble))
      (prems_cons (.req (d_instNil (b := 1) (by decide))) (prems_cons (.req derive_ipip)
      (prems_cons (.req derive_walk) prems_nil)))))))))))))) rfl

/-- **The kernel types `s.1 : Prop`** for the unsafe structure `U`, in a safe declaration. -/
theorem derive : SDerivable Th ctx (.app "infer" [.app "Proj" [nU, .code 0, fvS], tProp]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := tyProj)
    (vs := [fvS, cT "D1", nU, .code 0, tProp]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req derive_inferS) (prems_cons (.req derive_ptype) prems_nil)) rfl

theorem locals : LocalsTr true [] (ctxLocals ctx) [0] [.cdecl (.const kD1 [])] := by
  have h0 : LocalsTr true [] [(fvS, .app "cdecl" [cT "D1"])] [0] [.cdecl (.const kD1 [])] :=
    .cdecl .nil (by simp) (by simp [cT, nmT, trTm, toKName?, toKLevelList?, kD1, kN]) rfl
  simpa [ctx, ctxLocals, localEntry?, fvS] using h0

/-- The premises of `projDF` for `s.1` hold, although neither `U` nor `U.mk` is allowed under safe
checking: `U : Type` (by unfolding `D1`), `s : U`, `U.mk`'s type `D2` unfolds to `Prop → U`, and
the field's type `Prop` is formed. -/
theorem other_premises (pg : ProjGuardPolicy) :
    TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kD1 [])] (.const kU [])
      (.sort (.succ .zero)) ∧
    TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kD1 [])] (.bvar 0)
      (.const kU []) ∧
    TypedDefEq true pg env (fun _ => False) [] .safe [.cdecl (.const kD1 [])] (.const kD2 []) d2Val
      (.sort (.succ .zero)) ∧
    TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kD1 [])] (.sort .zero)
      (.sort (.succ .zero)) ∧
    ¬ constAllowed .safe uInfo ∧ ¬ constAllowed .safe umkInfo := by
  have hD1 : TypedDefEq true pg env (fun _ => False) [] .safe [.cdecl (.const kD1 [])]
      (.const kD1 []) (.const kU []) (.sort (.succ .zero)) := by
    have h := TypedDefEq.delta (ext := true) (pg := pg) (eqs := fun _ => False) (ps := [])
      (safety := .safe) (Γ := [.cdecl (.const kD1 [])]) (ls := []) env_D1
      ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl rfl rfl (by simp) rfl
    simpa [d1Info, RawConstInfo.levelParams, RawConstInfo.type, substLevelsRaw, substLevelRaw]
      using h
  have hs : TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kD1 [])] (.bvar 0)
      (.const kD1 []) := by
    have h := TypedDefEq.bvar (ext := true) (pg := pg) (E := env) (eqs := fun _ => False) (ps := [])
      (safety := .safe) (Γ := [.cdecl (.const kD1 [])]) (i := 0) .zeroC
    simpa [RawExpr.lift] using h
  refine ⟨.trans (.symm hD1) hD1, .defeqDF hD1 hs, ?_, .sortDF rfl rfl (fun _ => rfl),
    fun h => absurd (h.1 rfl) (by decide), fun h => absurd (h.1 rfl) (by decide)⟩
  have h := TypedDefEq.delta (ext := true) (pg := pg) (eqs := fun _ => False) (ps := [])
    (safety := .safe) (Γ := [.cdecl (.const kD1 [])]) (ls := []) env_D2
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl rfl rfl (by simp) rfl
  simpa [d2Info, RawConstInfo.levelParams, RawConstInfo.type, substLevelsRaw, substLevelRaw, d2Val]
    using h

/-- **The kernel and `projDF` agree.** `env` satisfies every hypothesis of the soundness statement,
the kernel derives `(infer (Proj U 0 s) Prop)` in a safe declaration, and `projDF` types the
translated projection at `Prop` in the translated context. -/
theorem agreement (pg : ProjGuardPolicy) :
    StoreHeadsOnly store ∧ StoreSim store env ∧ StoreIndSim store env ∧
    PolyInstConv true pg env (fun _ => False) [] .safe ∧ PreludeLiterals env .safe ∧
    ConvCtx env [] .safe ctx ∧
    SDerivable Th ctx (.app "infer" [.app "Proj" [nU, .code 0, fvS], tProp]) ∧
    LocalsTr true [] (ctxLocals ctx) [0] [.cdecl (.const kD1 [])] ∧
    trTm [0] 0 (.app "Proj" [nU, .code 0, fvS]) = some (.proj kU 0 (.bvar 0)) ∧
    TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kD1 [])]
      (.proj kU 0 (.bvar 0)) (.sort .zero) := by
  refine ⟨store_heads, storeSim, storeIndSim, polyInstConv pg, prelude, convCtx, derive, locals,
    by simp [trTm, nU, nmT, fvS, freshAtom, toKName?, toNat?, kU, kN], ?_⟩
  obtain ⟨hU, hs, hD2, hProp, -, -⟩ := other_premises pg
  refine TypedDefEq.projDF (ls := []) (params := []) (indices := []) (structLvl := .succ .zero)
    (fieldLvl := .succ .zero) (rTys := [.const kD2 []]) (stepDoms := []) (stepBodies := [])
    (stepLvls := []) (stepNms := []) (stepBis := []) (finalLvl := .succ .zero) (finalNm := an)
    (finalBody := .const kU []) (finalBi := biD)
    rfl env_U env_Umk (by decide) rfl rfl rfl rfl (fun _ h => by cases h) rfl hU hs
    rfl rfl rfl rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) hD2 hProp ?_
  cases pg
  · exact Or.inl rfl
  · exact Or.inl fun h => by have := h (fun _ => 0); simp [Level.eval] at this

end UnsafeViaDef

/-! ### Control: safety is still enforced where the kernel enforces it

`U : Type` is an unsafe structure with the unsafe constructor `U.mk : Prop → U`, and nothing else
mentions it. In a safe declaration nothing is projected out of `U`, whatever the subject and its
type, and `U` itself is typed at no sort: a structure type headed by `U` is typed only through the
constant `U`, whose `constDF` asks it to be allowed. So a safe definition `D := U` is not admitted
either. In an unsafe declaration the same projection is typed. -/

namespace SafetyControl

def kU : KName := kN "U"
def kUmk : KName := kN "U.mk"

def uInfo : RawConstInfo :=
  .inductInfo kU [] (.sort (.succ .zero)) 0 0 0 [kU] [kUmk] false false true
def mkTy : RawExpr := .forallE an (.sort .zero) (.const kU []) biD
def umkInfo : RawConstInfo := .ctorInfo kUmk [] mkTy kU 0 0 1 true

/-- `litEnv` with the unsafe structure `U` and its unsafe constructor. -/
def env : RawEnv where
  lookup n := if n = kU then some uInfo else if n = kUmk then some umkInfo else litEnv.lookup n
  quotInit := false

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    (c = kU ∧ ci = uInfo) ∨ (c = kUmk ∧ ci = umkInfo) ∨ litEnv.lookup c = some ci := by
  simp only [env] at h
  split at h
  · next hc => cases h; exact .inl ⟨hc, rfl⟩
  split at h
  · next hc => cases h; exact .inr (.inl ⟨hc, rfl⟩)
  exact .inr (.inr h)

theorem env_U : env.lookup kU = some uInfo := by simp [env]
theorem env_Umk : env.lookup kUmk = some umkInfo := by simp [env, kU, kUmk, kN]

theorem litEnv_ne_U {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) : c ≠ kU := by
  rcases litEnv_lookup_name h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kU, kN, KName.natName, KName.natZeroName, KName.natSuccName, KName.charName,
      KName.charOfNat, KName.listName, KName.listNilName, KName.listConsName, KName.stringName,
      KName.stringOfList, KName.mkSimple, KName.mkStr2]

theorem typePosOnly_strLit (s : String) : typePosOnly kU (strLitToRaw s) = true := by
  have h : ∀ cs : List Char, typePosOnly kU (cs.foldr (fun c acc =>
      .app (.app (.app (.const KName.listConsName [.zero]) (.const KName.charName []))
        (.app (.const KName.charOfNat []) (.natLit c.toNat))) acc)
      (.app (.const KName.listNilName [.zero]) (.const KName.charName []))) = true := by
    intro cs
    induction cs with
    | nil =>
        simp [typePosOnly, kU, kN, KName.listNilName, KName.charName, KName.mkSimple,
          KName.mkStr2]
    | cons c cs ih =>
        simp only [List.foldr_cons, typePosOnly, ih, Bool.and_true]
        simp [kU, kN, KName.listConsName, KName.charName, KName.charOfNat, KName.mkSimple,
          KName.mkStr2]
  simp only [strLitToRaw, typePosOnly, h, Bool.and_true]
  simp [kU, kN, KName.stringOfList, KName.mkStr2]

/-- In a safe declaration no allowed constant is `U`. -/
theorem typePosOnlyEnv : TypePosOnlyEnv kU env .safe where
  allowed := by
    intro c ci h hall
    rcases env_lookup h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | h'
    · exact absurd (hall.1 rfl) (by decide)
    · simp [kU, kUmk, kN]
    · exact litEnv_ne_U h'
  value := by
    intro c ci v h hv
    rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h'
    · cases hv
    · cases hv
    · rcases litEnv_lookup h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hv
  natLit n := by
    cases n <;> simp [natLitToRaw, typePosOnly, kU, kN, KName.natZeroName, KName.natSuccName,
      KName.mkStr2]
  strLit := typePosOnly_strLit

/-- **Refused in a safe declaration.** In any context whose `let` values do not mention `U` (its
hypotheses may have any type, `s : U` included), no projection out of `U` is typed, and `U` is
typed at no sort. In particular the value of a safe definition `D := U` is not typed. -/
theorem refused_safe (ext : Bool) (pg : ProjGuardPolicy) (ps : List KName) {Γ : List RawLocalDecl}
    (hΓ : Γ.all (declTypePosOnly kU) = true) (i : Nat) (s A T : RawExpr) :
    ¬ TypedHasType ext pg env (fun _ => False) ps .safe Γ (.proj kU i s) A ∧
    ¬ TypedHasType ext pg env (fun _ => False) ps .safe Γ (.const kU []) T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (typePosOnly_of_typedDefEq typePosOnlyEnv h hΓ).1
    simp [typePosOnly] at this
  · have := (typePosOnly_of_typedDefEq typePosOnlyEnv h hΓ).1
    simp [typePosOnly] at this

/-- `U : Type` in an unsafe declaration. -/
theorem typeU_unsafe (pg : ProjGuardPolicy) (Γ : List RawLocalDecl) :
    TypedHasType true pg env (fun _ => False) [] .unsafe_ Γ (.const kU []) (.sort (.succ .zero)) :=
  .constDF (ls := []) (ls' := []) env_U ⟨fun _ => rfl, fun h => by cases h⟩ rfl
    (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

/-- **Typed in an unsafe declaration.** With `s : U`, `s.1 : Prop`: the refusal above is the safety
of the constant `U`, and nothing else. -/
theorem typed_unsafe (pg : ProjGuardPolicy) :
    TypedHasType true pg env (fun _ => False) [] .unsafe_ [.cdecl (.const kU [])]
      (.proj kU 0 (.bvar 0)) (.sort .zero) := by
  refine TypedDefEq.projDF (ls := []) (params := []) (indices := []) (structLvl := .succ .zero)
    (fieldLvl := .succ .zero) (rTys := [mkTy]) (stepDoms := []) (stepBodies := [])
    (stepLvls := []) (stepNms := []) (stepBis := []) (finalLvl := .imax (.succ .zero) (.succ .zero))
    (finalNm := an) (finalBody := .const kU []) (finalBi := biD)
    rfl env_U env_Umk (by decide) rfl rfl rfl rfl (fun _ h => by cases h) rfl (typeU_unsafe pg _)
    (.bvar .zeroC) rfl rfl rfl rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0)
    (fun k => k.elim0) (.forallEDF (.sortDF rfl rfl (fun _ => rfl)) (typeU_unsafe pg _))
    (.sortDF rfl rfl (fun _ => rfl)) ?_
  cases pg
  · exact Or.inl rfl
  · exact Or.inl fun h => by have := h (fun _ => 0); simp [Level.eval] at this

end SafetyControl

/-! ## 8b. Candidate gap: the constructor's universe parameters

`projDF` instantiates the constructor's type with the structure's universe levels, and asks the
inductive type and its constructor to have as many universe parameters as there are levels. The
kernel's projection typing checks the levels against the inductive type's parameters only
(`same-len $us $ilps`); `inst-lvls` then instantiates the constructor's parameters without comparing
the lengths when its type mentions none of them. Lean's `instantiate_type_lparams` refuses such a
mismatch. The kernel's admission of an inductive block gives the constructors the block's
parameters, but `StoreIndSim` does not say so.

The witness: `I.{u} : Type` whose constructor is declared with parameters `u v`, type `E2 := Prop →
I.{0}`, and a safe definition `E1 := I.{0}`. With `s : E1` the kernel types `s.1 : Prop`; no rule of
`TypedDefEq` builds a projection of `I`. -/

namespace CtorLpsGap

def kI : KName := kN "I"
def kImk : KName := kN "I.mk"
def kE1 : KName := kN "E1"
def kE2 : KName := kN "E2"

def iInfo : RawConstInfo :=
  .inductInfo kI [kN "u"] (.sort (.succ .zero)) 0 0 0 [kI] [kImk] false false false
def imkInfo : RawConstInfo := .ctorInfo kImk [kN "u", kN "v"] (.const kE2 []) kI 0 0 1 false
def e1Info : RawConstInfo := .defnInfo kE1 [] (.sort (.succ .zero)) (.const kI [.zero]) .safe
def e2Val : RawExpr := .forallE an (.sort .zero) (.const kI [.zero]) biD
def e2Info : RawConstInfo := .defnInfo kE2 [] (.sort (.succ .zero)) e2Val .safe

/-- `litEnv` with `I`, its constructor with one universe parameter too many, `E1` and `E2`. -/
def env : RawEnv where
  lookup n :=
    if n = kI then some iInfo else if n = kImk then some imkInfo
    else if n = kE1 then some e1Info else if n = kE2 then some e2Info else litEnv.lookup n
  quotInit := false

theorem env_lookup {c : KName} {ci : RawConstInfo} (h : env.lookup c = some ci) :
    (c = kI ∧ ci = iInfo) ∨ (c = kImk ∧ ci = imkInfo) ∨ (c = kE1 ∧ ci = e1Info) ∨
      (c = kE2 ∧ ci = e2Info) ∨ litEnv.lookup c = some ci := by
  simp only [env] at h
  split at h
  · next hc => cases h; exact .inl ⟨hc, rfl⟩
  split at h
  · next hc => cases h; exact .inr (.inl ⟨hc, rfl⟩)
  split at h
  · next hc => cases h; exact .inr (.inr (.inl ⟨hc, rfl⟩))
  split at h
  · next hc => cases h; exact .inr (.inr (.inr (.inl ⟨hc, rfl⟩)))
  exact .inr (.inr (.inr (.inr h)))

theorem litEnv_not_new {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) :
    c ≠ kI ∧ c ≠ kImk ∧ c ≠ kE1 ∧ c ≠ kE2 := by
  rcases litEnv_lookup_name h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kI, kImk, kE1, kE2, kN, KName.natName, KName.natZeroName, KName.natSuccName,
      KName.charName, KName.charOfNat, KName.listName, KName.listNilName, KName.listConsName,
      KName.stringName, KName.stringOfList, KName.mkSimple, KName.mkStr2]

theorem env_extends {c : KName} {ci : RawConstInfo} (h : litEnv.lookup c = some ci) :
    env.lookup c = some ci := by
  obtain ⟨h1, h2, h3, h4⟩ := litEnv_not_new h
  simp [env, h1, h2, h3, h4, h]

theorem env_I : env.lookup kI = some iInfo := by simp [env]
theorem env_Imk : env.lookup kImk = some imkInfo := by simp [env, kI, kImk, kN]
theorem env_E1 : env.lookup kE1 = some e1Info := by simp [env, kI, kImk, kE1, kN]
theorem env_E2 : env.lookup kE2 = some e2Info := by simp [env, kI, kImk, kE1, kE2, kN]

def nI : TTerm := nmT "I"
def nImk : TTerm := nmT "I.mk"
def nE1 : TTerm := nmT "E1"
def nE2 : TTerm := nmT "E2"
def tPsU : TTerm := .app "cons" [nmT "u", tNil]
def tPsUV : TTerm := .app "cons" [nmT "u", .app "cons" [nmT "v", tNil]]
/-- `I.{0}`. -/
def tI0 : TTerm := .app "Const" [nI, tConsZ]
def sigI : TTerm := .app "env-sig" [nI, .app "sig" [tPsU, tSort1, tSafe]]
def indI : TTerm := .app "env-ind" [nI, .app "ind-entry" [.app "ihdr" [nI, tPsU, tSort1],
  .app "ind-counts" [.code 0, .code 0, .code 0],
  .app "imeta" [.app "cons" [nI, tNil], .app "cons" [nImk, tNil], FieldGap.tFFF]]]
def sigImk : TTerm := .app "env-sig" [nImk, .app "sig" [tPsUV, cT "E2", tSafe]]
def ctorImk : TTerm := .app "env-ctor" [nImk, .app "ctor-entry" [.app "ihdr" [nImk, tPsUV, cT "E2"],
  nI, .app "cinfo" [.code 0, .app "pair" [.code 0, .code 1], .app "ff" []]]]
def sigE1 : TTerm := .app "env-sig" [nE1, .app "sig" [tNil, tSort1, tSafe]]
def defE1 : TTerm := .app "env-def" [nE1, .app "def-info" [tNil, tI0, tHint]]
def sigE2 : TTerm := .app "env-sig" [nE2, .app "sig" [tNil, tSort1, tSafe]]
def tE2Val : TTerm := .app "Pi" [tProp, .lam tI0]
def defE2 : TTerm := .app "env-def" [nE2, .app "def-info" [tNil, tE2Val, tHint]]

def store (a : TTerm) : Prop :=
  a = sigI ∨ a = indI ∨ a = sigImk ∨ a = ctorImk ∨ a = sigE1 ∨ a = defE1 ∨ a = sigE2 ∨ a = defE2

/-- `s : E1`, checked under safe safety. -/
def fvS : TTerm := freshAtom 0
def ctx : TCtx :=
  [("Local", .app "local-decl" [fvS, .app "cdecl" [cT "E1"]]),
   ("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

abbrev Th := TypingTheory 8 store (typingLitRules ++ projRules)

theorem store_heads : StoreHeadsOnly store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem storeSim : StoreSim store env where
  sig := by
    intro c sg h
    simp only [store, sigI, indI, sigImk, ctorImk, sigE1, defE1, sigE2, defE2, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ |
      ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨kI, _, tPsU, tSort1, tSafe, rfl, env_I, rfl, rfl, rfl, rfl,
        by simp [iInfo, RawConstInfo.isUnsafe], by simp [iInfo, RawConstInfo.isPartial]⟩
    · exact ⟨kImk, _, tPsUV, cT "E2", tSafe, rfl, env_Imk, rfl, rfl, rfl, rfl,
        by simp [imkInfo, RawConstInfo.isUnsafe], by simp [imkInfo, RawConstInfo.isPartial]⟩
    · exact ⟨kE1, _, tNil, tSort1, tSafe, rfl, env_E1, rfl, rfl, rfl, rfl,
        by simp [e1Info, RawConstInfo.isUnsafe], by simp [e1Info, RawConstInfo.isPartial]⟩
    · exact ⟨kE2, _, tNil, tSort1, tSafe, rfl, env_E2, rfl, rfl, rfl, rfl,
        by simp [e2Info, RawConstInfo.isUnsafe], by simp [e2Info, RawConstInfo.isPartial]⟩
  defn := by
    intro c info h
    simp only [store, sigI, indI, sigImk, ctorImk, sigE1, defE1, sigE2, defE2, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ |
      ⟨-, rfl, rfl⟩
    all_goals first | exact absurd h (by decide) | skip
    · exact ⟨kE1, _, tNil, tI0, tHint, .const kI [.zero], rfl, env_E1, rfl, rfl, rfl, rfl⟩
    · exact ⟨kE2, _, tNil, tE2Val, tHint, e2Val, rfl, env_E2, rfl, rfl, rfl, rfl⟩

theorem storeIndSim : StoreIndSim store env where
  ind := by
    intro I e h
    simp only [store, sigI, indI, sigImk, ctorImk, sigE1, defE1, sigE2, defE2, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kI, tPsU, tSort1, .app "cons" [nI, tNil], .app "cons" [nImk, tNil], 0, 0, 0, [kN "u"],
      .sort (.succ .zero), [kI], [kImk], false, false, false, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      env_I⟩
  ctor := by
    intro c e h
    simp only [store, sigI, indI, sigImk, ctorImk, sigE1, defE1, sigE2, defE2, Term.app.injEq,
      List.cons.injEq, and_true] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | exact absurd h (by decide) | skip
    exact ⟨kImk, kI, tPsUV, cT "E2", nI, 0, 0, 1, [kN "u", kN "v"], .const kE2 [], false, rfl, rfl,
      rfl, rfl, rfl, rfl, env_Imk⟩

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

theorem prelude : PreludeLiterals env .safe := preludeLiterals_extend litEnv_prelude env_extends

/-- `PolyInstConv` holds: `I`'s type and `I.mk`'s type mention no universe parameter. -/
theorem polyInstConv (pg : ProjGuardPolicy) : PolyInstConv true pg env (fun _ => False) [] .safe where
  type := by
    intro Γ c ci ls T hc hall hne hls hlen hal hs
    rcases env_lookup hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h'
    · simp only [iInfo, RawConstInfo.type, RawConstInfo.levelParams, substLevelsRaw,
        substLevelRaw] at hal ⊢
      cases hal with
      | sort _ l hsem =>
          simp only [exprLevelsInScope] at hs
          exact ⟨.succ (.succ .zero), .sortDF rfl hs (fun ρ => (hsem ρ).symm)⟩
    · simp only [imkInfo, RawConstInfo.type, RawConstInfo.levelParams, substLevelsRaw,
        List.map_nil] at hal ⊢
      cases hal with
      | const _ _ vs hvs =>
          cases hvs
          have h := TypedDefEq.constDF (ext := true) (pg := pg) (eqs := fun _ => False) (ps := [])
            (safety := .safe) (Γ := Γ) (ls := []) (ls' := []) env_E2
            ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl (by simp) (by simp) rfl .nil
          exact ⟨.succ .zero, by simpa [e2Info, RawConstInfo.levelParams, RawConstInfo.type,
            substLevelsRaw, substLevelRaw] using h⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
    · obtain ⟨u, h⟩ := (litEnv_polyInstConv pg).type h' hall hne hls hlen hal hs
      exact ⟨u, typedDefEq_envMono env_extends (fun hq => absurd hq.1 (by simp [litEnv])) h⟩
  value := by
    intro Γ c ci val ls V hc hall hne hdv hls hlen hal hs
    rcases env_lookup hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h'
    · cases hdv
    · cases hdv
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact typedDefEq_envMono env_extends (fun hq => absurd hq.1 (by simp [litEnv]))
        ((litEnv_polyInstConv pg).value h' hall hne hdv hls hlen hal hs)

/-! The kernel's derivation of `s.1 : Prop`. -/

theorem mem_ctx_safety : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ ctx := by
  simp [ctx]

theorem derive_inferS : SDerivable Th ctx (.app "infer" [fvS, cT "E1"]) :=
  d_inferVar (x := fvS) (T := cT "E1") (b := 1) (by simp [typingLitRules, typingCoreRules])
    (by simp [ctx]) (by decide)

theorem derive_convE1 : SDerivable Th ctx (.app "conv" [cT "E1", tI0, tSort1]) :=
  d_convDelta (c := nE1) (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (d_constSig (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide))
    (.assumption mem_ctx_safety) (by decide)

theorem derive_convE2 : SDerivable Th ctx (.app "conv" [cT "E2", tE2Val, tSort1]) :=
  d_convDelta (c := nE2) (b := 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (d_constSig (b := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      (by decide))
    (.assumption mem_ctx_safety) (by decide)

theorem derive_spine : SDerivable Th ctx (.app "e-spine" [tI0, tNil, tI0, tNil]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 56) rfl) rfl)
    (vs := [tI0, tNil, tNil, tNil]) (bound := 1) rfl rfl (solWf_tauOf (by decide) (by decide))
    (.cons (.neq (by decide)) .nil) prems_nil rfl

theorem listLen1 {x : TTerm} (hg : goodVal 0 x = true) :
    SDerivable Th ctx (.app "list-len" [.app "cons" [x, tNil], .code 1]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 llenCons_eq) rfl)
    (vs := [tNil, .code 0, .code 1, x]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by simp [hg]; exact ⟨rfl, rfl, rfl⟩))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req d_listLenNil) (prems_cons (.req (d_host FieldGap.host_succ)) prems_nil)) rfl

/-- The levels `[0]` against `I`'s parameters `[u]`: the only length the kernel checks. -/
theorem derive_sameLen : SDerivable Th ctx (.app "same-len" [tConsZ, tPsU, .app "tt" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 slenGo_eq) rfl)
    (vs := [tConsZ, .code 1, tPsU, .code 1, .app "tt" []]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (listLen1 rfl)) (prems_cons (.req (listLen1 rfl))
      (prems_cons (.req (d_eqB 1)) prems_nil))) rfl

/-- `inst-lvls` instantiates the constructor's two parameters by one level: its type mentions
neither. -/
theorem derive_instLvls : SDerivable Th ctx (.app "inst-lvls" [tPsUV, tConsZ, cT "E2", cT "E2"]) := by
  have hnil : SDerivable Th ctx (.app "lvls-subst" [tPsUV, tConsZ, tNil, tNil]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part3 lssubNil_eq) rfl) (vs := [tPsUV, tConsZ])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
  exact typing_step (mem_typing_lp (mem_lpRules_of_part4 ilvlCnst_eq) rfl)
    (vs := [tPsUV, tConsZ, tNil, tNil, nE2]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) (.cons .atom .nil))
    (prems_cons (.req hnil) prems_nil) rfl

theorem derive_ipip : SDerivable Th ctx (.app "inst-pi-params-ty" [cT "E2", tNil, cT "E2"]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ipipTyNil)
    (vs := [cT "E2"]) (bound := 1) rfl rfl (solWf_tauOf (by decide) (by decide)) .nil prems_nil rfl

theorem derive_walk : SDerivable Th ctx
    (.app "proj-walk-ty" [nI, fvS, .app "ff" [], .code 0, .code 0, cT "E2", tProp]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := pwalkTyHitType)
    (vs := [cT "E2", tProp, .lam tI0, tOne, nI, fvS, .code 0]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom .nil)
    (prems_cons (.req derive_convE2) prems_nil) rfl

theorem derive_ptype : SDerivable Th ctx (.app "proj-type-ty" [nI, .code 0, fvS, cT "E1", tProp]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ptypeTyGoZ)
    (vs := [cT "E1", tI0, tOne, nI, tConsZ, tNil, tPsU, tSort1, .code 0, .code 0, .code 0,
      .app "cons" [nI, tNil], nImk, FieldGap.tFFF, .code 0, .app "ff" [], tNil, tPsUV, cT "E2",
      .code 1, .app "ff" [], .code 0, .code 1, cT "E2", cT "E2", fvS, tProp]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))))))))
    (prems_cons (.req derive_convE1) (prems_cons (.req derive_spine)
      (prems_cons (.req (d_store (Or.inr (Or.inl rfl)))) (prems_cons (.req derive_sameLen)
      (prems_cons (.req (d_host FieldGap.host_add)) (prems_cons (.req d_listLenNil)
      (prems_cons (.req d_lvlIsZeroOne) (prems_cons (.req (d_listTakeZero (b := 1) (by decide)))
      (prems_cons (.req (d_store (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (prems_cons (.req (d_host FieldGap.host_succ)) (prems_cons (.req (d_host FieldGap.host_ble))
      (prems_cons (.req derive_instLvls) (prems_cons (.req derive_ipip)
      (prems_cons (.req derive_walk) prems_nil)))))))))))))) rfl

/-- **The kernel types `s.1 : Prop`** for `I`, whose constructor has one universe parameter too
many. -/
theorem derive : SDerivable Th ctx (.app "infer" [.app "Proj" [nI, .code 0, fvS], tProp]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := tyProj)
    (vs := [fvS, cT "E1", nI, .code 0, tProp]) (bound := 1) rfl rfl
    (solWf_tauOf (by decide) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req derive_inferS) (prems_cons (.req derive_ptype) prems_nil)) rfl

theorem noProjEnv : NoProjEnv env where
  type := by
    intro c ci h
    rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h'
    any_goals rfl
    rcases litEnv_lookup h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  value := by
    intro c ci v h hv
    rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h'
    · cases hv
    · cases hv
    · cases hv; rfl
    · cases hv; rfl
    · rcases litEnv_lookup h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hv
  noStruct := by
    intro tn indLps indTy nP nI nN allNms ctorNm isRec isRefl uInd ctorLps ctorTy nF uCtor h hc
    rcases env_lookup h with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | h'
    · simp only [iInfo] at h'
      obtain ⟨-, hlps, -, -, -, -, -, hct, -, -, -⟩ := RawConstInfo.inductInfo.inj h'
      have hcn : ctorNm = kImk := (List.cons.inj hct).1
      subst hlps hcn
      rcases env_lookup hc with ⟨-, hc'⟩ | ⟨-, hc'⟩ | ⟨-, hc'⟩ | ⟨-, hc'⟩ | hc'
      · cases hc'
      · simp only [imkInfo] at hc'
        obtain ⟨-, hcl, -⟩ := RawConstInfo.ctorInfo.inj hc'
        subst hcl
        decide
      · cases hc'
      · cases hc'
      · exact absurd rfl (litEnv_not_new hc').2.1
    · cases h'
    · cases h'
    · cases h'
    · rcases litEnv_lookup h' with h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' <;>
        simp [natPreludeInfo, natZeroInfo, natSuccInfo, charInfo, charOfNatInfo, listInfo,
          listNilInfo, listConsInfo, stringInfo, stringOfListInfo] at h''

theorem locals : LocalsTr true [] (ctxLocals ctx) [0] [.cdecl (.const kE1 [])] := by
  have h0 : LocalsTr true [] [(fvS, .app "cdecl" [cT "E1"])] [0] [.cdecl (.const kE1 [])] :=
    .cdecl .nil (by simp) (by simp [cT, nmT, trTm, toKName?, toKLevelList?, kE1, kN]) rfl
  simpa [ctx, ctxLocals, localEntry?, fvS] using h0

/-- **Witness: the constructor-parameter gap.** `env` satisfies every hypothesis of the soundness
statement, the kernel derives `(infer (Proj I 0 s) Prop)`, and the judgment does not mean
`TypedHasType`: `projDF` asks `I` and `I.mk` to have the same number of universe parameters. -/
theorem ctorLps_gap_witness (pg : ProjGuardPolicy) :
    StoreHeadsOnly store ∧ StoreSim store env ∧ StoreIndSim store env ∧
    PolyInstConv true pg env (fun _ => False) [] .safe ∧ PreludeLiterals env .safe ∧
    ConvCtx env [] .safe ctx ∧
    SDerivable Th ctx (.app "infer" [.app "Proj" [nI, .code 0, fvS], tProp]) ∧
    litsOk (.app "Proj" [nI, .code 0, fvS]) = true ∧
    ¬ TypingMeaning pg env (fun _ => False) [] .safe ctx (.app "Proj" [nI, .code 0, fvS]) tProp := by
  refine ⟨store_heads, storeSim, storeIndSim, polyInstConv pg, prelude, convCtx, derive, by decide,
    fun h => ?_⟩
  obtain ⟨e', A', he, hA, _, _, hd⟩ := h [0] [.cdecl (.const kE1 [])] locals
  have h1 : trTm [0] 0 (.app "Proj" [nI, .code 0, fvS]) = some (.proj kI 0 (.bvar 0)) := by
    simp [trTm, nI, nmT, fvS, freshAtom, toKName?, toNat?, kI, kN]
  rw [h1] at he
  cases he
  have := (noProj_of_typedDefEq noProjEnv hd (by decide)).1
  simp [noProj] at this

/-- Every premise of `projDF` for `s.1` other than the equal parameter counts holds: `I.{0} : Type`
(by unfolding `E1`), `s : I.{0}`, `E2` unfolds to `Prop → I.{0}`, `Prop` is formed, and `I` and
`I.mk` are allowed. `I` has one universe parameter, `I.mk` two. -/
theorem other_premises (pg : ProjGuardPolicy) :
    TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kE1 [])] (.const kI [.zero])
      (.sort (.succ .zero)) ∧
    TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kE1 [])] (.bvar 0)
      (.const kI [.zero]) ∧
    TypedDefEq true pg env (fun _ => False) [] .safe [.cdecl (.const kE1 [])] (.const kE2 []) e2Val
      (.sort (.succ .zero)) ∧
    constAllowed .safe iInfo ∧ constAllowed .safe imkInfo ∧
    iInfo.levelParams.length = 1 ∧ imkInfo.levelParams.length = 2 := by
  have hE1 : TypedDefEq true pg env (fun _ => False) [] .safe [.cdecl (.const kE1 [])]
      (.const kE1 []) (.const kI [.zero]) (.sort (.succ .zero)) := by
    have h := TypedDefEq.delta (ext := true) (pg := pg) (eqs := fun _ => False) (ps := [])
      (safety := .safe) (Γ := [.cdecl (.const kE1 [])]) (ls := []) env_E1
      ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl rfl rfl (by simp) rfl
    simpa [e1Info, RawConstInfo.levelParams, RawConstInfo.type, substLevelsRaw, substLevelRaw]
      using h
  have hs : TypedHasType true pg env (fun _ => False) [] .safe [.cdecl (.const kE1 [])] (.bvar 0)
      (.const kE1 []) := by
    have h := TypedDefEq.bvar (ext := true) (pg := pg) (E := env) (eqs := fun _ => False) (ps := [])
      (safety := .safe) (Γ := [.cdecl (.const kE1 [])]) (i := 0) .zeroC
    simpa [RawExpr.lift] using h
  refine ⟨.trans (.symm hE1) hE1, .defeqDF hE1 hs, ?_,
    ⟨fun h => (by cases h), fun h => (by cases h)⟩, ⟨fun h => (by cases h), fun h => (by cases h)⟩,
    rfl, rfl⟩
  have h := TypedDefEq.delta (ext := true) (pg := pg) (eqs := fun _ => False) (ps := [])
    (safety := .safe) (Γ := [.cdecl (.const kE1 [])]) (ls := []) env_E2
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl rfl rfl (by simp) rfl
  simpa [e2Info, RawConstInfo.levelParams, RawConstInfo.type, substLevelsRaw, substLevelRaw, e2Val]
    using h

end CtorLpsGap

/-- **The typed projection rules are not sound under the hypotheses of the soundness statement**:
the constructor-parameter witness (`CtorLpsGap.ctorLps_gap_witness`). -/
theorem projRules_not_sound_ctorLps (pg : ProjGuardPolicy) :
    ¬ TypedRulesSound (typingLitRules ++ projRules) pg := by
  intro h
  obtain ⟨hS, hst, hind, hpoly, hlit, hΓ, hd, hok, hno⟩ := CtorLpsGap.ctorLps_gap_witness pg
  exact hno (h 8 CtorLpsGap.store CtorLpsGap.env (fun _ => False) [] .safe CtorLpsGap.ctx _ _ hS hst
    hind hpoly hlit hΓ hd hok)


/-! ## 9. Fresh premises

A `fresh` block with one premise, opened at every generative name. -/

theorem goodVal_fresh {k b : Nat} (h : k < b) : goodVal b (freshAtom k) = true := by
  simp [goodVal, freshAtom, locallyClosed, locallyClosedList, noMeta, noMetaList, namesOf,
    namesOfList, hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, h]

/-- The opened premise of `(fresh $x (p args))` at the name `k`. -/
def freshKid (τ : HOSolution) (x : Nat) (p : String) (args : List TTerm) :
    Nat → Fin 1 → ScopedPrem String TTerm :=
  fun k _ => .req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))

/-- The opened premise of `(fresh $x (with (fam fargs) (p args)))` at the name `k`. -/
def freshKidWith (τ : HOSolution) (x : Nat) (fam : String) (fargs : List TTerm) (p : String)
    (args : List TTerm) : Nat → Fin 1 → ScopedPrem String TTerm :=
  fun k _ => .withAssump fam (.app (lpFamHead fam) (fargs.map (hoSW (updLoc τ x (freshAtom k)) 0)))
    (.req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0))))

theorem premInst_fresh {st : TTerm → Prop} {wild : Nat → Bool} {b : Nat} {τ : HOSolution}
    {x : Nat} {p : String} {args : List TTerm} :
    PremInst st lpFamHead wild b τ (.fresh x [.atom p args])
      (List.ofFn (fun i => .all fun k => freshKid τ x p args k i)) := by
  refine .fresh (fun k _ => ?_)
  have h : List.ofFn (freshKid τ x p args k) =
      ([.req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))] ++ [] :
        List (ScopedPrem String TTerm)) := rfl
  rw [h]; exact .cons .atom .nil

theorem premInst_freshWith {st : TTerm → Prop} {wild : Nat → Bool} {b : Nat} {τ : HOSolution}
    {x : Nat} {fam : String} {fargs : List TTerm} {p : String} {args : List TTerm} :
    PremInst st lpFamHead wild b τ (.fresh x [.withAssump fam fargs [.atom p args]])
      (List.ofFn (fun i => .all fun k => freshKidWith τ x fam fargs p args k i)) := by
  refine .fresh (fun k _ => ?_)
  have h : List.ofFn (freshKidWith τ x fam fargs p args k) =
      (([ScopedPrem.req (Term.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))] ++ []).map
        (ScopedPrem.withAssump fam
          (Term.app (lpFamHead fam) (fargs.map (hoSW (updLoc τ x (freshAtom k)) 0)))) ++ [] :
        List (ScopedPrem String TTerm)) := rfl
  rw [h]; exact .cons (.withAssump (.cons .atom .nil)) .nil

/-! ## 10. Positive control: `Box.val`

`structure Box.{u} (α : Sort u) : Sort u where val : α`. In a declaration with universe parameter
`u`, context `α : Sort u`, `b : Box.{u} α`, the faithful rule types `b.1 : α`: the structure's sort
`u` does not normalize to zero (`lvl-is-zero u ff`), so the projection is unrestricted
(`pwalk-ty/hit-type`). The strict rule computes `lvl-is-nz u ff`, hence the maybe-Prop flag `tt`
(`BoxControl.strict_flag`), and asks `α` to be a proposition (`strict_demands_prop`). -/

namespace BoxControl

def nu : TTerm := nmT "u"
def tLu : TTerm := .app "l-param" [nu]
def tUs : TTerm := .app "cons" [tLu, tNil]
def tPs : TTerm := .app "cons" [nu, tNil]
def tSortU : TTerm := .app "Sort" [tLu]
def tSuccU : TTerm := .app "l-succ" [tLu]
def tImaxSU : TTerm := .app "l-imax" [tSuccU, tLu]
def nBox : TTerm := nmT "Box"
def nBoxMk : TTerm := nmT "Box.mk"
def tBoxC : TTerm := .app "Const" [nBox, tUs]
/-- `Sort u → Sort u`. -/
def tBoxTy : TTerm := .app "Pi" [tSortU, .lam tSortU]
/-- The constructor's type below its parameter `α`: `α → Box.{u} α`. -/
def tMkBody : TTerm := .app "Pi" [.bvar 0, .lam (.app "App" [tBoxC, .bvar 1])]
/-- `Box.mk.{u} : (α : Sort u) → α → Box.{u} α`. -/
def tMkTy : TTerm := .app "Pi" [tSortU, .lam tMkBody]
def fvA : TTerm := freshAtom 0
def fvB : TTerm := freshAtom 1
def tBoxA : TTerm := .app "App" [tBoxC, fvA]
/-- The field telescope after the parameter: `α → Box.{u} α`. -/
def tFldTy : TTerm := .app "Pi" [fvA, .lam tBoxA]

def sigBox : TTerm := .app "env-sig" [nBox, .app "sig" [tPs, tBoxTy, tSafe]]
def indBox : TTerm := .app "env-ind" [nBox, .app "ind-entry" [.app "ihdr" [nBox, tPs, tBoxTy],
  .app "ind-counts" [.code 1, .code 0, .code 0],
  .app "imeta" [.app "cons" [nBox, tNil], .app "cons" [nBoxMk, tNil], FieldGap.tFFF]]]
def sigBoxMk : TTerm := .app "env-sig" [nBoxMk, .app "sig" [tPs, tMkTy, tSafe]]
def ctorBoxMk : TTerm := .app "env-ctor" [nBoxMk, .app "ctor-entry" [.app "ihdr" [nBoxMk, tPs, tMkTy],
  nBox, .app "cinfo" [.code 0, .app "pair" [.code 1, .code 1], .app "ff" []]]]

def store (a : TTerm) : Prop := a = sigBox ∨ a = indBox ∨ a = sigBoxMk ∨ a = ctorBoxMk

/-- `b : Box.{u} α`, `α : Sort u`, universe parameter `u`, safe checking. -/
def ctx : TCtx :=
  [("Local", .app "local-decl" [fvB, .app "cdecl" [tBoxA]]),
   ("Local", .app "local-decl" [fvA, .app "cdecl" [tSortU]]),
   ("LParam", .app "lparam-in" [nu]),
   ("CtxSafety", .app "cur-safety" [.app "unit" [], tSafe])]

abbrev Th := TypingTheory 8 store (typingLitRules ++ projRules)
abbrev ThStrict := TypingTheory 8 store (typingLitRules ++ projRulesStrict)

theorem store_heads : StoreHeadsOnly store := by
  intro a ha
  simp only [store] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

section Derivation

variable {ts : List PaperRule} {Γ : TCtx}

/-! Levels. -/

theorem lvlOkU (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-ok" [tLu]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 1) rfl) rfl) (vs := [nu]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil)
    (prems_cons (.req (.assumption hlp)) prems_nil) rfl

theorem lvlsOkUs (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "lvls-ok" [tUs]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 lsokCons_eq) rfl) (vs := [tLu, tNil])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (lvlOkU hlp)) (prems_cons (.req d_lvlsOkNil) prems_nil)) rfl

theorem lvlEqU : SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-eq" [tLu, tLu]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 61) rfl) rfl) (vs := [tLu]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl

theorem lvlsEqUs : SDerivable (TypingTheory 8 store ts) Γ (.app "lvls-eq" [tUs, tUs]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 64) rfl) rfl)
    (vs := [tLu, tLu, tNil, tNil]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons .atom .nil)) (prems_cons (.req lvlEqU) (prems_cons (.req d_lvlsEqNil) prems_nil))
    rfl

theorem listLenOne {x : TTerm} {b : Nat} (hg : goodVal b x = true) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "list-len" [.app "cons" [x, tNil], .code 1]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 llenCons_eq) rfl)
    (vs := [tNil, .code 0, .code 1, x]) (bound := b) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by simp [hg]; exact ⟨rfl, rfl, rfl⟩))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req d_listLenNil) (prems_cons (.req (d_host FieldGap.host_succ)) prems_nil)) rfl

theorem sameLenUsPs : SDerivable (TypingTheory 8 store ts) Γ (.app "same-len" [tUs, tPs, .app "tt" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 slenGo_eq) rfl)
    (vs := [tUs, .code 1, tPs, .code 1, .app "tt" []]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (listLenOne (b := 0) rfl)) (prems_cons (.req (listLenOne (b := 0) rfl))
      (prems_cons (.req (d_eqB 1)) prems_nil))) rfl

theorem lvlLkpU : SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-lkp" [nu, tPs, tUs, tLu]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 34) rfl) rfl)
    (vs := [nu, tNil, tLu, tNil]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    .nil prems_nil rfl

theorem lvlSubstU : SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-subst" [tPs, tUs, tLu, tLu]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 37) rfl) rfl)
    (vs := [nu, tPs, tUs, tLu]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom .nil) (prems_cons (.req lvlLkpU) prems_nil) rfl

theorem lvlsSubstUs : SDerivable (TypingTheory 8 store ts) Γ (.app "lvls-subst" [tPs, tUs, tUs, tUs]) := by
  have hnil : SDerivable (TypingTheory 8 store ts) Γ (.app "lvls-subst" [tPs, tUs, tNil, tNil]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part3 lssubNil_eq) rfl) (vs := [tPs, tUs])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
  exact typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 42) rfl) rfl)
    (vs := [tPs, tUs, tLu, tLu, tNil, tNil]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req lvlSubstU) (prems_cons (.req hnil) prems_nil)) rfl

theorem lvlNormU : SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-norm" [tLu, tLu]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 29) rfl) rfl) (vs := [nu]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl

/-- `imax u u` normalizes to `u`. -/
theorem lvlNormImaxUU :
    SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-norm" [.app "l-imax" [tLu, tLu], tLu]) := by
  have hpeq : SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-norm-imax" [tLu, tLu, tLu]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 26) rfl) rfl) (vs := [nu]) (bound := 0)
      rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
  exact typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 32) rfl) rfl)
    (vs := [tLu, tLu, tLu, tLu, tLu]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req lvlNormU) (prems_cons (.req lvlNormU) (prems_cons (.req hpeq) prems_nil))) rfl

/-- `imax (u + 1) u` is normal. -/
theorem lvlNormImaxSU :
    SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-norm" [tImaxSU, tImaxSU]) := by
  have hmk : SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-mk-succ" [tLu, tSuccU]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 15) rfl) rfl) (vs := [tLu, tNil, tNil])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) .nil)
      prems_nil rfl
  have hs : SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-norm" [tSuccU, tSuccU]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 30) rfl) rfl) (vs := [tLu, tLu, tSuccU])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
      (prems_cons (.req lvlNormU) (prems_cons (.req hmk) prems_nil)) rfl
  have hgen : SDerivable (TypingTheory 8 store ts) Γ (.app "lvl-norm-imax" [tSuccU, tLu, tImaxSU]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 27) rfl) rfl) (vs := [tSuccU, nu])
      (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
      (.cons (.neq (by decide)) (.cons (.neq (by decide)) (.cons (.neq (by decide)) .nil))) prems_nil rfl
  exact typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 32) rfl) rfl)
    (vs := [tSuccU, tSuccU, tLu, tLu, tImaxSU]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req hs) (prems_cons (.req lvlNormU) (prems_cons (.req hgen) prems_nil))) rfl

/-! Universe instantiation of `Box`'s and `Box.mk`'s types at `u` itself. -/

theorem ilvlSortU : SDerivable (TypingTheory 8 store ts) Γ (.app "inst-lvls" [tPs, tUs, tSortU, tSortU]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 (i := 1) rfl) rfl)
    (vs := [tPs, tUs, tLu, tLu]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom .nil)) (prems_cons (.req lvlSubstU) prems_nil) rfl

theorem ilvlBoxTy : SDerivable (TypingTheory 8 store ts) Γ (.app "inst-lvls" [tPs, tUs, tBoxTy, tBoxTy]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 (i := 8) rfl) rfl)
    (vs := [tPs, tUs, tSortU, tSortU, tNil, .lam tSortU, .lam tSortU]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req ilvlSortU) (prems_cons (.all [] fun _ _ => .req ilvlSortU) prems_nil)) rfl

theorem isVarFresh (k : Nat) : SDerivable (TypingTheory 8 store ts) Γ (.app "is-expr-var" [freshAtom k]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 22) rfl) rfl)
    (vs := freshAtom k :: List.replicate 17 tNil) (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.replicate, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨goodVal_fresh (Nat.lt_succ_self k), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl)
      (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl) (.cons (.neq rfl) .nil)))))))))
    prems_nil rfl

theorem ilvlVar (k : Nat) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "inst-lvls" [tPs, tUs, freshAtom k, freshAtom k]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 (i := 5) rfl) rfl)
    (vs := [tPs, freshAtom k, tUs]) (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨rfl, goodVal_fresh (Nat.lt_succ_self k), rfl⟩))
    (.cons (.neq rfl) (.cons .atom .nil)) (prems_cons (.req (isVarFresh k)) prems_nil) rfl

theorem ilvlBoxC : SDerivable (TypingTheory 8 store ts) Γ (.app "inst-lvls" [tPs, tUs, tBoxC, tBoxC]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 ilvlCnst_eq) rfl)
    (vs := [tPs, tUs, tUs, tUs, nBox]) (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom .nil)) (prems_cons (.req lvlsSubstUs) prems_nil) rfl

theorem goodVal_boxApp (k : Nat) : goodVal (k + 1) (.app "App" [tBoxC, freshAtom k]) = true := by
  simp [goodVal, freshAtom, tBoxC, tUs, tLu, nu, nBox, nmT, tNil, locallyClosed, locallyClosedList,
    noMeta, noMetaList, namesOf, namesOfList, hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList]

theorem goodVal_lamBoxApp (k : Nat) :
    goodVal (k + 1) (.lam (.app "App" [tBoxC, freshAtom k])) = true := by
  simp [goodVal, freshAtom, tBoxC, tUs, tLu, nu, nBox, nmT, tNil, locallyClosed, locallyClosedList,
    noMeta, noMetaList, namesOf, namesOfList, hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList]

theorem ilvlBoxAppFresh (k : Nat) : SDerivable (TypingTheory 8 store ts) Γ
    (.app "inst-lvls" [tPs, tUs, .app "App" [tBoxC, freshAtom k], .app "App" [tBoxC, freshAtom k]]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 (i := 6) rfl) rfl)
    (vs := [tPs, tUs, tBoxC, tBoxC, freshAtom k, freshAtom k]) (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨rfl, rfl, rfl, rfl, goodVal_fresh (Nat.lt_succ_self k),
        goodVal_fresh (Nat.lt_succ_self k)⟩))
    (.cons (.neq rfl) (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req ilvlBoxC) (prems_cons (.req (ilvlVar k)) prems_nil)) rfl

/-- `inst-lvls` of `Box.mk`'s type below its parameter, opened at `k`. -/
theorem ilvlMkBodyFresh (k : Nat) : SDerivable (TypingTheory 8 store ts) Γ
    (.app "inst-lvls" [tPs, tUs, .app "Pi" [freshAtom k, .lam (.app "App" [tBoxC, freshAtom k])],
      .app "Pi" [freshAtom k, .lam (.app "App" [tBoxC, freshAtom k])]]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 (i := 8) rfl) rfl)
    (vs := [tPs, tUs, freshAtom k, freshAtom k, tNil, .lam (.app "App" [tBoxC, freshAtom k]),
      .lam (.app "App" [tBoxC, freshAtom k])]) (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨rfl, rfl, goodVal_fresh (Nat.lt_succ_self k), goodVal_fresh (Nat.lt_succ_self k), rfl,
        goodVal_lamBoxApp k, goodVal_lamBoxApp k⟩))
    (.cons (.neq rfl) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req (ilvlVar k)) (prems_cons (.all [] fun _ _ => .req (ilvlBoxAppFresh k)) prems_nil))
    rfl

theorem ilvlMkTy : SDerivable (TypingTheory 8 store ts) Γ (.app "inst-lvls" [tPs, tUs, tMkTy, tMkTy]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part4 (i := 8) rfl) rfl)
    (vs := [tPs, tUs, tSortU, tSortU, tNil, .lam tMkBody, .lam tMkBody]) (bound := 0) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom (.cons premInst_fresh .nil)))
    (prems_cons (.req ilvlSortU) (prems_cons (.all [] fun k _ => .req (ilvlMkBodyFresh k)) prems_nil))
    rfl

/-! Conversions. -/

theorem convVar {x A : TTerm} {b : Nat} (hm : ("Local", Term.app "local-decl" [x, .app "cdecl" [A]]) ∈ Γ)
    (hg : [x, A].all (goodVal b) = true) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "conv" [x, x, A]) :=
  typing_step (mem_typing_conv (by simp [convRules])) (r := cvVar) (vs := [x, A]) (bound := b)
    rfl rfl (solWf_tauOf (Nat.le_refl _) hg) (.cons .atom .nil)
    (prems_cons (.req (d_varType hm hg)) prems_nil) rfl

/-- `Box.{u} : Sort u → Sort u` converts with itself (`cv/const`, with `inst-lvls` at `u`). -/
theorem convBoxC (hsaf : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
    (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "conv" [tBoxC, tBoxC, tBoxTy]) :=
  typing_step (mem_typing_conv (by simp [convRules])) (r := cvConst)
    (vs := [nBox, tPs, tBoxTy, tSafe, tSafe, tUs, tUs, tBoxTy]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))
    (prems_cons (.req (d_constSig (b := 0) (Or.inl rfl) (by decide)))
      (prems_cons (.req (.assumption hsaf)) (prems_cons (.req (d_safetyOk (b := 0) (by decide)))
      (prems_cons (.req sameLenUsPs) (prems_cons (.req (lvlsOkUs hlp))
      (prems_cons (.req (lvlsOkUs hlp)) (prems_cons (.req lvlsEqUs)
      (prems_cons (.req ilvlBoxTy) prems_nil)))))))) rfl

/-- `Box.{u} x` converts with itself at `Sort u`, for `x : Sort u`. -/
theorem convBoxApp {x : TTerm} {b : Nat}
    (hsaf : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
    (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ) (hx : goodVal b x = true)
    (hconv : SDerivable (TypingTheory 8 store ts) Γ (.app "conv" [x, x, tSortU])) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "conv" [.app "App" [tBoxC, x], .app "App" [tBoxC, x], tSortU]) :=
  typing_step (mem_typing_conv (by simp [convRules])) (r := cvApp)
    (vs := [tBoxC, tBoxC, tSortU, .lam tSortU, x, x]) (bound := b) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨rfl, rfl, rfl, rfl, hx, hx⟩))
    (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (convBoxC hsaf hlp)) (prems_cons (.req hconv) prems_nil)) rfl

theorem convSortU (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "conv" [tSortU, tSortU, .app "Sort" [tSuccU]]) :=
  typing_step (mem_typing_conv (by simp [convRules])) (r := cvSort) (vs := [tLu, tLu]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil)))
    (prems_cons (.req (lvlOkU hlp)) (prems_cons (.req (lvlOkU hlp)) (prems_cons (.req lvlEqU)
      prems_nil))) rfl

/-- Below one more local declaration `e`, `Box.{u} x` still converts with itself. -/
theorem convBoxAppUnder {x : TTerm} {b : Nat} (e : String × TTerm)
    (hsaf : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
    (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ)
    (hmx : ("Local", Term.app "local-decl" [x, .app "cdecl" [tSortU]]) ∈ Γ)
    (hx : goodVal b x = true) :
    SDerivable (TypingTheory 8 store ts) (e :: Γ)
      (.app "conv" [.app "App" [tBoxC, x], .app "App" [tBoxC, x], tSortU]) :=
  convBoxApp (b := b) (List.mem_cons_of_mem e hsaf) (List.mem_cons_of_mem e hlp) hx
    (convVar (b := b) (List.mem_cons_of_mem e hmx) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨hx, rfl⟩))

/-- `α → Box.{u} α` converts with itself at `Sort u` (`cv/pi`, opening the codomain). -/
theorem convFldTy (hsaf : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
    (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ)
    (hmA : ("Local", Term.app "local-decl" [fvA, .app "cdecl" [tSortU]]) ∈ Γ) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "conv" [tFldTy, tFldTy, tSortU]) :=
  typing_step (mem_typing_conv (by simp [convRules])) (r := cvPi)
    (vs := [fvA, fvA, tLu, tNil, .lam tBoxA, .lam tBoxA, tLu, tLu]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons premInst_freshWith (.cons .atom .nil)))
    (prems_cons (.req (convVar (x := fvA) (A := tSortU) (b := 1) hmA (by decide)))
      (prems_cons (.all [] fun _ _ => .withAssump (.req
        (convBoxAppUnder (x := fvA) (b := 1) _ hsaf hlp hmA (by decide))))
      (prems_cons (.req lvlNormImaxUU) prems_nil))) rfl

/-- `Box.mk`'s type below its parameter, opened at `k`, converts with itself at `Sort u`. -/
theorem convMkBodyFresh (k : Nat)
    (hsaf : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
    (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ)
    (hmk : ("Local", Term.app "local-decl" [freshAtom k, .app "cdecl" [tSortU]]) ∈ Γ) :
    SDerivable (TypingTheory 8 store ts) Γ
      (.app "conv" [.app "Pi" [freshAtom k, .lam (.app "App" [tBoxC, freshAtom k])],
        .app "Pi" [freshAtom k, .lam (.app "App" [tBoxC, freshAtom k])], tSortU]) :=
  typing_step (mem_typing_conv (by simp [convRules])) (r := cvPi)
    (vs := [freshAtom k, freshAtom k, tLu, tNil, .lam (.app "App" [tBoxC, freshAtom k]),
      .lam (.app "App" [tBoxC, freshAtom k]), tLu, tLu]) (bound := k + 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨goodVal_fresh (Nat.lt_succ_self k), goodVal_fresh (Nat.lt_succ_self k), rfl, rfl,
        goodVal_lamBoxApp k, goodVal_lamBoxApp k, rfl, rfl⟩))
    (.cons .atom (.cons premInst_freshWith (.cons .atom .nil)))
    (prems_cons (.req (convVar (x := freshAtom k) (A := tSortU) (b := k + 1) hmk (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨goodVal_fresh (Nat.lt_succ_self k), rfl⟩)))
      (prems_cons (.all [] fun _ _ => .withAssump (.req
        (convBoxAppUnder (x := freshAtom k) (b := k + 1) _ hsaf hlp hmk
          (goodVal_fresh (Nat.lt_succ_self k)))))
      (prems_cons (.req lvlNormImaxUU) prems_nil))) rfl

/-- `Box.mk`'s type converts with itself at `Sort (imax (u + 1) u)`. -/
theorem convMkTy (hsaf : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ Γ)
    (hlp : ("LParam", Term.app "lparam-in" [nu]) ∈ Γ) :
    SDerivable (TypingTheory 8 store ts) Γ (.app "conv" [tMkTy, tMkTy, .app "Sort" [tImaxSU]]) :=
  typing_step (mem_typing_conv (by simp [convRules])) (r := cvPi)
    (vs := [tSortU, tSortU, tSuccU, tNil, .lam tMkBody, .lam tMkBody, tLu, tImaxSU]) (bound := 0)
    rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons premInst_freshWith (.cons .atom .nil)))
    (prems_cons (.req (convSortU hlp))
      (prems_cons (.all [] fun k _ => .withAssump (.req (convMkBodyFresh k
        (List.mem_cons_of_mem _ hsaf) (List.mem_cons_of_mem _ hlp) List.mem_cons_self)))
      (prems_cons (.req lvlNormImaxSU) prems_nil))) rfl

end Derivation

/-! The derivation in the control context. -/

theorem mem_safety : ("CtxSafety", Term.app "cur-safety" [.app "unit" [], tSafe]) ∈ ctx := by
  simp [ctx]
theorem mem_lparam : ("LParam", Term.app "lparam-in" [nu]) ∈ ctx := by simp [ctx]
theorem mem_A : ("Local", Term.app "local-decl" [fvA, .app "cdecl" [tSortU]]) ∈ ctx := by simp [ctx]
theorem mem_B : ("Local", Term.app "local-decl" [fvB, .app "cdecl" [tBoxA]]) ∈ ctx := by simp [ctx]

theorem host_add101 : natHostRel 8 (.app "Nat.add" [.code 1, .code 0, .code 1]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩
theorem host_sub110 : natHostRel 8 (.app "Nat.sub" [.code 1, .code 1, .code 0]) := by
  simp only [natHostRel]; exact ⟨by decide, by decide⟩

section InContext

variable {ts : List PaperRule}

theorem derive_convBoxA : SDerivable (TypingTheory 8 store ts) ctx (.app "conv" [tBoxA, tBoxA, tSortU]) :=
  convBoxApp (b := 1) mem_safety mem_lparam (by decide) (convVar (b := 1) mem_A (by decide))

theorem derive_spine : SDerivable (TypingTheory 8 store ts) ctx
    (.app "e-spine" [tBoxA, tNil, tBoxC, .app "cons" [fvA, tNil]]) := by
  have hend : SDerivable (TypingTheory 8 store ts) ctx
      (.app "e-spine" [tBoxC, .app "cons" [fvA, tNil], tBoxC, .app "cons" [fvA, tNil]]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 56) rfl) rfl)
      (vs := [tBoxC, tNil, tNil, .app "cons" [fvA, tNil]]) (bound := 1) rfl rfl
      (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons (.neq (by decide)) .nil) prems_nil rfl
  exact typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 55) rfl) rfl)
    (vs := [tBoxC, fvA, tNil, tBoxC, .app "cons" [fvA, tNil]]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil) (prems_cons (.req hend) prems_nil) rfl

/-- `(lvl-is-zero u ff)`: the faithful flag for `Box`'s sort. -/
theorem derive_lvlIsZeroU : SDerivable (TypingTheory 8 store ts) ctx (.app "lvl-is-zero" [tLu, .app "ff" []]) :=
  typing_step (mem_typing_lp (mem_lpRules_of_part3 (i := 13) rfl) rfl) (vs := [tLu, tLu])
    (bound := 0) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons (.neq (by decide)) .nil)) (prems_cons (.req lvlNormU) prems_nil) rfl

theorem derive_take : SDerivable (TypingTheory 8 store ts) ctx
    (.app "list-take" [.code 1, .app "cons" [fvA, tNil], .app "some" [.app "cons" [fvA, tNil]]]) := by
  have hc : SDerivable (TypingTheory 8 store ts) ctx
      (.app "ltake-c" [fvA, .app "some" [tNil], .app "some" [.app "cons" [fvA, tNil]]]) :=
    typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 84) rfl) rfl) (vs := [fvA, tNil])
      (bound := 1) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
  exact typing_step (mem_typing_lp (mem_lpRules_of_part9 (i := 82) rfl) rfl)
    (vs := [.code 1, .code 0, tNil, .app "some" [tNil], fvA, .app "some" [.app "cons" [fvA, tNil]]])
    (bound := 1) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons (.neq (by decide)) (.cons .atom (.cons .atom (.cons .atom .nil))))
    (prems_cons (.req (d_host host_sub110)) (prems_cons (.req (d_listTakeZero (b := 0) (by decide)))
      (prems_cons (.req hc) prems_nil))) rfl

end InContext

theorem derive_ipip : SDerivable Th ctx (.app "inst-pi-params-ty" [tMkTy, .app "cons" [fvA, tNil], tFldTy]) := by
  have hnil : SDerivable Th ctx (.app "inst-pi-params-ty" [tFldTy, tNil, tFldTy]) :=
    typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ipipTyNil)
      (vs := [tFldTy]) (bound := 1) rfl rfl (solWf_tauOf (Nat.le_refl _) (by decide)) .nil prems_nil rfl
  exact typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ipipTyCons)
    (vs := [tMkTy, tSortU, .lam tMkBody, tImaxSU, fvA, tNil, tFldTy]) (bound := 1) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (convMkTy mem_safety mem_lparam)) (prems_cons (.req hnil) prems_nil)) rfl

/-- `pwalk-ty/hit-type`: the flag is `ff`, and the field's type is `α`. -/
theorem derive_walk : SDerivable Th ctx
    (.app "proj-walk-ty" [nBox, fvB, .app "ff" [], .code 0, .code 0, tFldTy, fvA]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := pwalkTyHitType)
    (vs := [tFldTy, fvA, .lam tBoxA, tLu, nBox, fvB, .code 0]) (bound := 2) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom .nil)
    (prems_cons (.req (convFldTy mem_safety mem_lparam mem_A)) prems_nil) rfl

theorem derive_ptype : SDerivable Th ctx (.app "proj-type-ty" [nBox, .code 0, fvB, tBoxA, fvA]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := ptypeTyGoZ)
    (vs := [tBoxA, tBoxA, tLu, nBox, tUs, .app "cons" [fvA, tNil], tPs, tBoxTy, .code 1, .code 0,
      .code 0, .app "cons" [nBox, tNil], nBoxMk, FieldGap.tFFF, .code 1, .app "ff" [],
      .app "cons" [fvA, tNil], tPs, tMkTy, .code 1, .app "ff" [], .code 0, .code 1, tMkTy, tFldTy,
      fvB, fvA]) (bound := 2) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide))
    (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom (.cons .atom
      (.cons .atom .nil))))))))))))))
    (prems_cons (.req derive_convBoxA) (prems_cons (.req derive_spine)
      (prems_cons (.req (d_store (Or.inr (Or.inl rfl)))) (prems_cons (.req sameLenUsPs)
      (prems_cons (.req (d_host host_add101)) (prems_cons (.req (listLenOne (b := 1) (by decide)))
      (prems_cons (.req derive_lvlIsZeroU) (prems_cons (.req derive_take)
      (prems_cons (.req (d_store (Or.inr (Or.inr (Or.inr rfl)))))
      (prems_cons (.req (d_host FieldGap.host_succ)) (prems_cons (.req (d_host FieldGap.host_ble))
      (prems_cons (.req ilvlMkTy) (prems_cons (.req derive_ipip)
      (prems_cons (.req derive_walk) prems_nil)))))))))))))) rfl

/-- **Positive control: the faithful rule types `b.1 : α`** for `b : Box.{u} α`. -/
theorem derive : SDerivable Th ctx (.app "infer" [.app "Proj" [nBox, .code 0, fvB], fvA]) :=
  typing_step (mem_typing_ty (List.mem_append_right _ (by simp [projRules]))) (r := tyProj)
    (vs := [fvB, tBoxA, nBox, .code 0, fvA]) (bound := 2) rfl rfl
    (solWf_tauOf (Nat.le_refl _) (by decide)) (.cons .atom (.cons .atom .nil))
    (prems_cons (.req (d_inferVar (x := fvB) (T := tBoxA) (b := 2)
      (by simp [typingLitRules, typingCoreRules]) mem_B (by decide)))
      (prems_cons (.req derive_ptype) prems_nil)) rfl

end BoxControl


/-! ## 11. Negative controls: the maybe-Prop flag

Inversions of the typed projection rules: a walk whose maybe-Prop flag is `tt` reaches its target
field only through `pwalk-ty/hit-prop`, which asks the field's type to be a proposition. With the
faithful rule the flag is `lvl-is-zero` of the structure's sort, with the strict one the negation of
`lvl-is-nz`. -/

/-- The judgments of typed projection typing. -/
def projHeads : List String := ["proj-type-ty", "inst-pi-params-ty", "proj-walk-ty"]

/-- No rule of the kernel concludes a judgment of typed projection typing. -/
theorem lpRules_noProjHead :
    lpRules.all (fun r => r.concls.all (fun c => match c with
      | .app h _ => !projHeads.contains h
      | _ => true)) = true := by
  simp only [lpRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

/-- A judgment of typed projection typing is concluded only by a rule of `ts`. -/
theorem projHead_rule_of_concl {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hS : StoreHeadsOnly store) {inst : ScopedInst String TTerm}
    (hr : TypingTheory maxNat store ts inst) {h : String} {args : List TTerm}
    (hh : h ∈ projHeads) (hc : inst.concl = .app h args) :
    ∃ r ∈ ts, InferInst (withNatHostRels maxNat store) lpFamHead r inst := by
  have hns : h ∉ lpStoreHeads := by
    simp only [projHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> decide
  have hnn : NatOp.ofName? h = none := by
    simp only [projHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> decide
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
        · have hlp' : r ∈ lpRules := (List.mem_filter.mp hlp).1
          have hcl := List.all_eq_true.mp lpRules_closedUnder _ hlp'
          have hno := List.all_eq_true.mp lpRules_noProjHead _ hlp'
          obtain ⟨c, τ, bound, hk, hcs, _, _, hce⟩ := hi
          unfold closedUnder at hcl
          rw [hk, hcs] at hcl
          rw [hcs] at hno
          cases c with
          | app ch cargs =>
              simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne,
                ne_eq] at hcl
              rw [hc, hoSW_app_of_ne hcl.1] at hce
              have hch : h = ch := (Term.app.inj hce).1
              subst hch
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hno
              exact contains_false_of hno hh
          | _ => simp at hcl
        · obtain ⟨args', hargs⟩ := convRules_concludeConv _ hcv
          have := inst_head_of_concl hi hargs (by decide) hc
          simp only [projHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl <;> simp at this
      · exact ⟨r, hts', hi⟩

/-- The rules of the typed theory with either projection rule. -/
def allRules : List PaperRule := typingLitRules ++ projRules ++ [ptypeTyGo]

theorem allRules_eq : allRules =
    [tySort, tyVar, tyConst, tyApp, tyLam, tyPi, tyLet, tyConv, tyNat, tyStr, tyProj, ptypeTyGoZ,
     ipipTyNil, ipipTyCons, pwalkTyHitType, pwalkTyHitProp, pwalkTyStepType, pwalkTyStepPropNdep,
     pwalkTyStepPropDep, ptypeTyGo] := rfl

/-- An atom premise of a rule instance is among the instance's premises. -/
theorem req_mem_of_atom {st : TTerm → Prop} {fh : String → String} {wild : Nat → Bool} {b : Nat}
    {τ : HOSolution} : ∀ {prems : List PaperPrem} {ps : List (ScopedPrem String TTerm)},
    PremListInst st fh wild b τ prems ps → ∀ {q : String} {args : List TTerm},
    PaperPrem.atom q args ∈ prems → ScopedPrem.req (.app q (args.map (hoSW τ 0))) ∈ ps
  | _, _, .nil, _, _, h => absurd h List.not_mem_nil
  | _, _, .cons hp hps, _, _, h => by
      rcases List.mem_cons.mp h with h' | h'
      · subst h'
        cases hp with | atom => exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ (req_mem_of_atom hps h')

/-- **A walk that hits its target field.** With the flag `ff` nothing is asked; with any other flag
the flag is `tt` and the field's type must be a proposition. -/
theorem walk_hit {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule} (hS : StoreHeadsOnly store)
    (hts : ∀ r ∈ ts, r ∈ allRules) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {I s f i ty out : TTerm}
    (hd : SDerivable (TypingTheory maxNat store ts) Γ (.app "proj-walk-ty" [I, s, f, i, i, ty, out])) :
    f = .app "ff" [] ∨ (f = .app "tt" [] ∧
      SDerivable (TypingTheory maxNat store ts) Γ (.app "check-ty" [out, tProp])) := by
  generalize hj : Term.app "proj-walk-ty" [I, s, f, i, i, ty, out] = j at hd
  cases hd with
  | assumption hm => subst hj; exact (not_mem_ctx_of_head hΓ (by decide) hm).elim
  | rule hr hp =>
      rename_i inst
      obtain ⟨r, hrm, hi⟩ := projHead_rule_of_concl hS hr (by decide) hj.symm
      have hmem := hts r hrm
      rw [allRules_eq] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
      rw [← hj] at hce
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; cases hcs; simp [hoSW, hoSWAppFrom, hoSWList] at hce; done)
        | skip
      · -- `pwalk-ty/hit-type`
        cases hcs
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        exact .inl hce.2.2.1
      · -- `pwalk-ty/hit-prop`
        cases hcs
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        refine .inr ⟨hce.2.2.1, ?_⟩
        have hm := req_mem_of_atom hpi (q := "check-ty")
          (args := [.loc 1, .app "Sort" [.app "l-zero" []]]) (by simp [pwalkTyHitProp])
        have h1 := hp _ hm
        cases h1 with
        | req h1 =>
            rw [hce.2.2.2.2.2.2]
            simpa [hoSW, hoSWAppFrom, hoSWList, tProp, tZero] using h1
      · -- `pwalk-ty/step-type`
        cases hcs
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        exact .inl hce.2.2.1
      · -- `pwalk-ty/step-prop-ndep`: the walk is not at its target
        exfalso
        cases hcs
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨hneq, -⟩ := inv_prem_neq hpi
        exact hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hneq
          (hce.2.2.2.1.symm.trans hce.2.2.2.2.1)
      · -- `pwalk-ty/step-prop-dep`
        exfalso
        cases hcs
        simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          Term.app.injEq, List.cons.injEq, true_and, and_true] at hce
        obtain ⟨hneq, -⟩ := inv_prem_neq hpi
        exact hoDiffers_neq_loc_loc hwf (by decide) (by decide) (by decide) (by decide) hneq
          (hce.2.2.2.1.symm.trans hce.2.2.2.2.1)


theorem litProj_eq : typingLitRules ++ projRules =
    [tySort, tyVar, tyConst, tyApp, tyLam, tyPi, tyLet, tyConv, tyNat, tyStr, tyProj, ptypeTyGoZ,
     ipipTyNil, ipipTyCons, pwalkTyHitType, pwalkTyHitProp, pwalkTyStepType, pwalkTyStepPropNdep,
     pwalkTyStepPropDep] := rfl

theorem litProjStrict_eq : typingLitRules ++ projRulesStrict =
    [tySort, tyVar, tyConst, tyApp, tyLam, tyPi, tyLet, tyConv, tyNat, tyStr, tyProj, ptypeTyGo,
     ipipTyNil, ipipTyCons, pwalkTyHitType, pwalkTyHitProp, pwalkTyStepType, pwalkTyStepPropNdep,
     pwalkTyStepPropDep] := rfl

theorem litProj_sub : ∀ r ∈ typingLitRules ++ projRules, r ∈ allRules :=
  fun _ h => List.mem_append_left _ h

theorem litProjStrict_sub : ∀ r ∈ typingLitRules ++ projRulesStrict, r ∈ allRules := by
  intro r h
  rw [litProjStrict_eq] at h
  rw [allRules_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem litProjStrict_concludeTyping : ConcludesTyping (typingLitRules ++ projRulesStrict) := by
  intro r hr
  rw [litProjStrict_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

/-- A derived judgment outside typing and conversion is derived in the kernel's own theory. -/
theorem typing_to_lean {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hts : ConcludesTyping ts) {Γ : TCtx} {head : String} {args : List TTerm}
    (hne : head ∉ typingDependentHeads) (hnc : head ≠ "conv")
    (h : SDerivable (TypingTheory maxNat store ts) Γ (.app head args)) :
    SDerivable (LeanTheory maxNat store) Γ (.app head args) :=
  conv_conservative convRules_concludeConv
    (typing_conservative hts h (fun _ _ he => (Term.app.inj he).1 ▸ hne))
    (fun _ he => hnc (Term.app.inj he).1)

/-- **Faithful rule, first field.** A derivation of the projection type of field `0` either gives
the structure a sort that does not normalize to zero, or proves the field's type a proposition. -/
theorem faithful_hit0 {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {I s st T : TTerm}
    (hd : SDerivable (TypingTheory maxNat store (typingLitRules ++ projRules)) Γ
      (.app "proj-type-ty" [I, .code 0, s, st, T])) :
    (∃ su, SDerivable (TypingTheory maxNat store (typingLitRules ++ projRules)) Γ
      (.app "lvl-is-zero" [su, .app "ff" []])) ∨
    SDerivable (TypingTheory maxNat store (typingLitRules ++ projRules)) Γ (.app "check-ty" [T, tProp]) := by
  generalize hj : Term.app "proj-type-ty" [I, .code 0, s, st, T] = j at hd
  cases hd with
  | assumption hm => subst hj; exact (not_mem_ctx_of_head hΓ (by decide) hm).elim
  | rule hr hp =>
      rename_i inst
      obtain ⟨r, hrm, hi⟩ := projHead_rule_of_concl hS hr (by decide) hj.symm
      rw [litProj_eq] at hrm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
      rw [← hj] at hce
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; cases hcs; simp [hoSW, hoSWAppFrom, hoSWList] at hce; done)
        | skip
      cases hcs
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, Term.app.injEq,
        List.cons.injEq, true_and, and_true] at hce
      obtain ⟨-, hidx, -, -, hT⟩ := hce
      have h7 := hp _ (req_mem_of_atom hpi (q := "lvl-is-zero") (args := [.loc 2, .loc 15])
        (by simp [ptypeTyGoZ]))
      have h14 := hp _ (req_mem_of_atom hpi (q := "proj-walk-ty")
        (args := [.loc 3, .loc 25, .loc 15, .code 0, .loc 21, .loc 24, .loc 26]) (by simp [ptypeTyGoZ]))
      cases h7 with | req h7 => ?_
      cases h14 with | req h14 => ?_
      simp only [List.map, hoSW] at h7 h14
      rw [← hidx] at h14
      rcases walk_hit hS litProj_sub hΓ h14 with hff | ⟨-, hchk⟩
      · rw [hff] at h7; exact .inl ⟨_, h7⟩
      · rw [hT]; exact .inr hchk

/-- **Strict rule, first field.** A derivation of the projection type of field `0` either gives the
structure a strictly nonzero sort, or proves the field's type a proposition. -/
theorem strict_hit0 {maxNat : Nat} {store : TTerm → Prop} (hS : StoreHeadsOnly store) {Γ : TCtx}
    (hΓ : CtxOnlyFamHeads Γ) {I s st T : TTerm}
    (hd : SDerivable (TypingTheory maxNat store (typingLitRules ++ projRulesStrict)) Γ
      (.app "proj-type-ty" [I, .code 0, s, st, T])) :
    (∃ su, SDerivable (TypingTheory maxNat store (typingLitRules ++ projRulesStrict)) Γ
      (.app "lvl-is-nz" [su, .app "tt" []])) ∨
    SDerivable (TypingTheory maxNat store (typingLitRules ++ projRulesStrict)) Γ
      (.app "check-ty" [T, tProp]) := by
  generalize hj : Term.app "proj-type-ty" [I, .code 0, s, st, T] = j at hd
  cases hd with
  | assumption hm => subst hj; exact (not_mem_ctx_of_head hΓ (by decide) hm).elim
  | rule hr hp =>
      rename_i inst
      obtain ⟨r, hrm, hi⟩ := projHead_rule_of_concl hS hr (by decide) hj.symm
      rw [litProjStrict_eq] at hrm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      obtain ⟨c, τ, bound, _, hcs, hwf, hpi, hce⟩ := hi
      rw [← hj] at hce
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; cases hcs; simp [hoSW, hoSWAppFrom, hoSWList] at hce; done)
        | skip
      cases hcs
      simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte, Term.app.injEq,
        List.cons.injEq, true_and, and_true] at hce
      obtain ⟨-, hidx, -, -, hT⟩ := hce
      have h7 := hp _ (req_mem_of_atom hpi (q := "lvl-is-nz") (args := [.loc 2, .loc 15])
        (by simp [ptypeTyGo]))
      have h8 := hp _ (req_mem_of_atom hpi (q := "bool-not") (args := [.loc 15, .loc 16])
        (by simp [ptypeTyGo]))
      have h15 := hp _ (req_mem_of_atom hpi (q := "proj-walk-ty")
        (args := [.loc 3, .loc 26, .loc 16, .code 0, .loc 22, .loc 25, .loc 27]) (by simp [ptypeTyGo]))
      cases h7 with | req h7 => ?_
      cases h8 with | req h8 => ?_
      cases h15 with | req h15 => ?_
      simp only [List.map, hoSW] at h7 h8 h15
      rw [← hidx] at h15
      rcases walk_hit hS litProjStrict_sub hΓ h15 with hff | ⟨-, hchk⟩
      · rw [hff] at h8
        obtain ⟨bv, hbv, hnb⟩ := bool_not_sound hS hΓ
          (typing_to_lean litProjStrict_concludeTyping (by decide) (by decide) h8)
        cases bv
        · simp [mkBool] at hnb
        · simp only [mkBool, ↓reduceIte] at hbv
          rw [hbv] at h7
          exact .inl ⟨_, h7⟩
      · rw [hT]; exact .inr hchk

/-- The sort `Prop` normalizes to zero: `(lvl-is-zero l-zero ff)` has no derivation. -/
theorem not_lvlIsZero_zero_ff {maxNat : Nat} {store : TTerm → Prop} {ts : List PaperRule}
    (hS : StoreHeadsOnly store) (hts : ConcludesTyping ts) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) :
    ¬ SDerivable (TypingTheory maxNat store ts) Γ (.app "lvl-is-zero" [tZero, .app "ff" []]) := by
  intro h
  rcases lvl_is_zero_sound hS hΓ (ku := .zero) rfl (typing_to_lean hts (by decide) (by decide) h) with
    ⟨h1, -⟩ | ⟨-, h2⟩
  · exact absurd h1 (by decide)
  · exact h2 (fun _ => rfl)

/-- **Negative control: a data field out of a structure in `Prop`.** In the faithful theory, a
projection of the first field whose structure sort is `Prop` (zero) asks the field's type to be a
proposition: the only other way out is a structure sort that does not normalize to zero. -/
theorem prop_structure_field_demands_prop {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {I s st T : TTerm}
    (hd : SDerivable (TypingTheory maxNat store (typingLitRules ++ projRules)) Γ
      (.app "proj-type-ty" [I, .code 0, s, st, T])) :
    (∃ su, su ≠ tZero ∧ SDerivable (TypingTheory maxNat store (typingLitRules ++ projRules)) Γ
      (.app "lvl-is-zero" [su, .app "ff" []])) ∨
    SDerivable (TypingTheory maxNat store (typingLitRules ++ projRules)) Γ (.app "check-ty" [T, tProp]) := by
  rcases faithful_hit0 hS hΓ hd with ⟨su, hsu⟩ | h
  · refine .inl ⟨su, fun he => ?_, hsu⟩
    subst he
    exact not_lvlIsZero_zero_ff hS litProj_concludeTyping hΓ hsu
  · exact .inr h

namespace BoxControl

theorem ctx_fam : CtxOnlyFamHeads ctx :=
  ctxOnlyFamHeads_cons (fam := "Local") (ctxOnlyFamHeads_cons (fam := "Local")
    (ctxOnlyFamHeads_cons (fam := "LParam") (ctxOnlyFamHeads_cons (fam := "CtxSafety")
      ctxOnlyFamHeads_nil (by decide)) (by decide)) (by decide)) (by decide)

/-- The faithful flag of `Box`'s sort `u`: it does not normalize to zero. -/
theorem faithful_flag : ¬ SDerivable Th ctx (.app "lvl-is-zero" [tLu, .app "tt" []]) := by
  intro h
  rcases lvl_is_zero_sound store_heads ctx_fam (ku := .param (kN "u")) rfl
    (typing_to_lean litProj_concludeTyping (by decide) (by decide) h) with ⟨-, h1⟩ | ⟨h2, -⟩
  · have := h1 (fun _ => 1)
    simp [Level.eval] at this
  · exact absurd h2 (by decide)

/-- The strict flag of `Box`'s sort `u`: `u` is not strictly nonzero, so the strict rule flags the
structure as maybe-Prop. -/
theorem strict_flag : ¬ SDerivable ThStrict ctx (.app "lvl-is-nz" [tLu, .app "tt" []]) := by
  intro h
  have := lvl_is_nz_sound store_heads ctx_fam (ku := .param (kN "u")) rfl
    (typing_to_lean litProjStrict_concludeTyping (by decide) (by decide) h)
  simp [mkBool, Level.isNeverZero] at this

/-- **Negative control: the strict rule rejects `b.1 : α`** unless it gives `Box α` a strictly
nonzero sort other than `u` (`Box α : Sort u`), or proves `α` a proposition. -/
theorem strict_demands_prop {st T : TTerm}
    (hd : SDerivable ThStrict ctx (.app "proj-type-ty" [nBox, .code 0, fvB, st, T])) :
    (∃ su, su ≠ tLu ∧ SDerivable ThStrict ctx (.app "lvl-is-nz" [su, .app "tt" []])) ∨
    SDerivable ThStrict ctx (.app "check-ty" [T, tProp]) := by
  rcases strict_hit0 store_heads ctx_fam hd with ⟨su, hsu⟩ | h
  · refine .inl ⟨su, fun he => ?_, hsu⟩
    subst he
    exact strict_flag hsu
  · exact .inr h

end BoxControl

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypingProj
