module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Positive and negative controls for `DerivedSigMor`-backed module interpretations

Covers all five required test families, each with both positive and negative witnesses
and zero `sorry` / custom axioms:

1. **`Pair`/`Link` arity & binary-to-collection packing**:
   - permutation `Pair(x:A, y:B) ↦ Link(y:B, x:A)` (flat, nested, under binder, full `Value`),
   - packing `Par(p:P, q:P) ↦ Par(ps:Bag(P))` (commutative monoid with unit `Zero`),
   - negative formation refusals on arity mismatch (`Pair(a0)` AND unrelated `Box(a0, a1)`),
   - negative typing refusal (`Pair(x:A, y:B) ↦ Link(y:A, x:A)`) and non-commutative pack refusal.
2. **Capture under a binder & binder-introducing derived template**:
   - `λ x. Pair(^0, ^1) ↦ λ x. Link(^1, ^0)` preserves both bound and outer free indices,
   - binder-introducing derived template `Wrap(t) ↦ λ z. Link(z, t)` applied to `Wrap(^0)`
     lifts outer `^0` to `^1` under `λ z` with zero capture (`≠ λ z. Link(^0, ^0)`).
3. **Non-injective maps (constructor collapse & sort identification)**:
   - constructor collapse `{c, d} ↦ e` into `{e, f}` (`f` outside image),
   - sort identification `S1, S2 ↦ T`,
   - negative arity refusal on `c(x)`.
4. **Composed renaming (`replace` composed with `export ... as ...`)**:
   - `SourceInterpretation.comp` (`DerivedSigMor.comp`) agrees with sequential execution,
   - full `Value` pipeline preserves origins, exports, and relocated `RuleBindingSpec` paths,
   - negative refusals on missing sort and sort collision.
5. **Nested derived template composed with constructor replacement on parsed `.module` sources**:
   - `F(A(x, y)) = Box(Pair(x, y))` composed with `G` swapping `Pair => Swap` from parsed
     `.module` declarations (`NestedDerivedSrc`, `NestedDerivedMid`, `NestedDerivedTgt`),
   - verifies `(F.comp G).childPath` and instantiates `comp_childPath_eq_movePath` and `comp_movePath`,
   - direct composition equals successive translation for BOTH distinct `x, y` AND equal-valued
     `x, x` beneath a binder (`Bind ^u.(A x x)`), checking both occurrence and binder depth on both routes,
   - negative dropping control (`Pair(x, y) ↦ Box(y)`): slot 0 dropped (`none`, relocation refused)
     and slot 1 relocated to `[0, 0]`, matching sequential translation.
-/

@[expose] public section

set_option autoImplicit false

section ParsedNestedModules
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module NestedDerivedSrc {
  Theory Src() {
    Types { T; }
    Terms {
      A . x:T, y:T |- "a" x y : T;
      Bind . ^body:[T -> T] |- "bind" body : T;
    }
    Rewrites {
      UseDistinct . x:T, y:T |- (Bind ^u.(A x y)) ~> (Bind ^u.(A x y));
      UseEqual . x:T |- (Bind ^u.(A x x)) ~> (Bind ^u.(A x x));
    }
  }
  theory Src()
}

Module NestedDerivedMid {
  Theory Mid() {
    Types { T; }
    Terms {
      Box . z:T |- "box" z : T;
      Pair . x:T, y:T |- "pair" x y : T;
      Bind . ^body:[T -> T] |- "bind" body : T;
    }
  }
  theory Mid()
}

Module NestedDerivedTgt {
  Theory Mid() {
    Types { T; }
    Terms {
      Box . z:T |- "box" z : T;
      Pair . x:T, y:T |- "pair" x y : T;
      Bind . ^body:[T -> T] |- "bind" body : T;
    }
  }
  Theory Tgt() {
    Mid()
    Replacements { Pair => Swap . y:T, x:T |- "swap" y x : T; }
  }
  theory Tgt()
}

end ParsedNestedModules

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity DerivedSigMor
  withMetas MetaOp mapArities mapArity castArgsArity)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement

def mkOrigin (kind : Kind) (tag : String) : Origin :=
  { inst := 0, kind := kind, name := tag }

def mkSortItem (name : String) : Item :=
  { origin := mkOrigin .sort name, label := (.sort, name), body := .sort (TypeDecl.plain name) }

def mkTermItem (rule : GrammarRule) : Item :=
  { origin := mkOrigin .term rule.label, label := (.term, rule.label), body := .term rule }

def mkEqItem (e : Equation) : Item :=
  { origin := mkOrigin .equation e.name, label := (.equation 0, e.name), body := .equation e }

def mkRewriteItem (r : RewriteRule) : Item :=
  { origin := mkOrigin .rewrite r.name, label := (.rewrite 0, r.name), body := .rewrite r }

def mkValue (entries : List Item) (exports : List String := []) : Value :=
  { entries, exports, instanceOf := [], binaryCollections := [],
    declaredBare := [], operations := [], lexical := [] }

def findRewrite? (v : Value) (name : String) : Option RewriteRule :=
  match v.entries.find? (·.label == (.rewrite 0, name)) with
  | some item =>
      match item.body with
      | .rewrite r => some r
      | _ => none
  | none => none

/-- Build a sort-preserving `DerivedSigMor` between typed signatures from a constructor handler;
collections, binders, multi-binders, and substitutions pass through via `strictTemplate`. -/
def mkTypedCtorMor {r₁ r₂ : List GrammarRule}
    (onCtor : (idx : Fin r₁.length) → (slots : List ValueSort) →
      (ok : paramSlots (r₁.get idx).params = some slots) →
      Term (withMetas (typedSignature r₂)
        (mapArities (id : ValueSort → ValueSort) ((typedSignature r₁).arity (.ctor idx slots ok))))
        [] (.expr (.base (r₁.get idx).category))) :
    DerivedSigMor (typedSignature r₁) (typedSignature r₂) where
  sortMap := id
  template
    | .ctor idx slots ok => onCtor idx slots ok
    | .coll kind count rest elem => strictTemplate (U := typedSignature r₂) (.coll kind count rest elem)
    | .lam name dom cod => strictTemplate (U := typedSignature r₂) (.lam name dom cod)
    | .mlam n names dom cod => strictTemplate (U := typedSignature r₂) (.mlam n names dom cod)
    | .subst dom cod => strictTemplate (U := typedSignature r₂) (.subst dom cod)

/-- Build a sort-preserving `DerivedSigMor` between arity signatures from an operator handler;
binders, multi-binders, substitutions, and collections pass through via `strictTemplate`. -/
def mkErasedOpMor {a₁ a₂ : List (String × Nat)}
    (onApply : (label : String) → (n : Nat) → (∀ k, (label, k) ∈ a₁ → n = k) →
      Term (withMetas (aritySignature a₂)
        (mapArities (id : (aritySignature a₁).Srt → (aritySignature a₂).Srt) (List.replicate n ([], ())))) [] ()) :
    DerivedSigMor (aritySignature a₁) (aritySignature a₂) where
  sortMap := id
  template
    | .apply label n ok => onApply label n ok
    | .lambda name => strictTemplate (U := aritySignature a₂) (s := ()) (.lambda name)
    | .multiLambda n names => strictTemplate (U := aritySignature a₂) (s := ()) (.multiLambda n names)
    | .subst => strictTemplate (U := aritySignature a₂) (s := ()) .subst
    | .collection kind count rest => strictTemplate (U := aritySignature a₂) (s := ()) (.collection kind count rest)

theorem mkErasedOpMor_preservesCoreForms {a₁ a₂ : List (String × Nat)}
    (onApply : (label : String) → (n : Nat) → (∀ k, (label, k) ∈ a₁ → n = k) →
      Term (withMetas (aritySignature a₂)
        (mapArities (id : (aritySignature a₁).Srt → (aritySignature a₂).Srt) (List.replicate n ([], ())))) [] ()) :
    PreservesCoreForms (mkErasedOpMor onApply) where
  sort_id := rfl
  on_lambda {_ name} xs := readback_fill_strict_op (.lambda name) xs
  on_multiLambda {_ n names} xs := readback_fill_strict_op (.multiLambda n names) xs
  on_subst {_} xs := readback_fill_strict_op .subst xs
  on_collection {_ k count rest} xs := readback_fill_strict_op (.collection k count rest) xs

/-! ## Control 1: `Pair`/`Link` arity, permutation, packing, and formation refusals -/

section Control1

def pairRule : GrammarRule :=
  { label := "Pair", category := "P"
    params := [.simple "x" (.base "A"), .simple "y" (.base "B")]
    syntaxPattern := [] }

def linkRule : GrammarRule :=
  { label := "Link", category := "P"
    params := [.simple "y" (.base "B"), .simple "x" (.base "A")]
    syntaxPattern := [] }

def badTypedLinkRule : GrammarRule :=
  { label := "Link", category := "P"
    params := [.simple "y" (.base "A"), .simple "x" (.base "A")]
    syntaxPattern := [] }

def boxRule : GrammarRule :=
  { label := "Box", category := "B"
    params := [.simple "p" (.base "P")]
    syntaxPattern := [] }

def pairSwapRewrite : RewriteRule :=
  { name := "rPair"
    typeContext := [("a0", .base "A"), ("b0", .base "B"), ("a1", .base "A"), ("b1", .base "B")]
    premises := []
    left := .apply "Pair" [.fvar "a0", .apply "Box" [.apply "Pair" [.fvar "a1", .fvar "b1"]]]
    right := .lambda (some "x") (.apply "Pair" [.bvar 0, .fvar "b0"]) }

def pairValue : Value :=
  mkValue [mkSortItem "A", mkSortItem "B", mkSortItem "P",
           mkTermItem pairRule, mkTermItem boxRule, mkRewriteItem pairSwapRewrite]
    ["A", "B", "P"]

def pairToLinkRow : Replacement := mkReplacement "Pair" linkRule
def pairToBadLinkRow : Replacement := mkReplacement "Pair" badTypedLinkRule

/-- Positive: `Pair(x:A, y:B) ↦ Link(y:B, x:A)` elaborates cleanly via `DerivedSigMor`,
reordering arguments in flat, nested, and binder-scoped positions while preserving origins
and exports, and satisfies `ReplacementSpec`. -/
theorem control1_pair_link_ok :
    ∃ result, elaborateReplacement pairValue pairToLinkRow = .ok result ∧
      ReplacementSpec pairValue pairToLinkRow result ∧
      result.exports = ["A", "B", "P"] ∧
      result.entries.map (·.origin) = pairValue.entries.map (·.origin) ∧
      ∃ r', findRewrite? result "rPair" = some r' ∧
        r'.left = .apply "Link" [.apply "Box" [.apply "Link" [.fvar "b1", .fvar "a1"]], .fvar "a0"] ∧
        r'.right = .lambda (some "x") (.apply "Link" [.fvar "b0", .bvar 0]) := by
  have hRun : (elaborateReplacement pairValue pairToLinkRow).isOk = true := by decide +kernel
  cases h : elaborateReplacement pairValue pairToLinkRow with
  | error e => rw [h] at hRun; cases hRun
  | ok result =>
      refine ⟨result, rfl, elaborateReplacement_meets_spec pairValue pairToLinkRow h, ?_, ?_, ?_⟩
      · have hE : ((elaborateReplacement pairValue pairToLinkRow).toOption.map (·.exports)) =
            some ["A", "B", "P"] := by decide +kernel
        rw [h] at hE; exact Option.some.inj hE
      · have hO : ((elaborateReplacement pairValue pairToLinkRow).toOption.map (fun v => v.entries.map (·.origin))) =
            some (pairValue.entries.map (·.origin)) := by decide +kernel
        rw [h] at hO; exact Option.some.inj hO
      · have hRw : ((elaborateReplacement pairValue pairToLinkRow).toOption.bind (fun v => findRewrite? v "rPair")) =
            some { pairSwapRewrite with
              left := .apply "Link" [.apply "Box" [.apply "Link" [.fvar "b1", .fvar "a1"]], .fvar "a0"]
              right := .lambda (some "x") (.apply "Link" [.fvar "b0", .bvar 0]) } := by decide +kernel
        rw [h] at hRw
        exact ⟨_, hRw, rfl, rfl⟩

/-- Negative (arity mismatch on replaced constructor): unary `Pair(a0)` against binary `Pair`
is refused at term formation with `.arity "Pair" 2 1`. -/
theorem control1_pair_unary_refused :
    let badRule : RewriteRule :=
      { name := "rBadPair", typeContext := [("a0", .base "A")], premises := []
        left := .apply "Pair" [.fvar "a0"], right := .fvar "a0" }
    let badVal := mkValue [mkSortItem "A", mkSortItem "B", mkSortItem "P",
                           mkTermItem pairRule, mkTermItem boxRule, mkRewriteItem badRule]
    elaborateReplacement badVal pairToLinkRow = .error (.arity "Pair" 2 1) := rfl

/-- Negative (exact `FormationError` witness): `formPattern` reports `("Pair", 2, 1)`. -/
theorem control1_pair_formation_error :
    formPattern [("Pair", 2), ("Box", 1)] 0 (.apply "Pair" [.fvar "a0"]) (Nat.le_refl _) =
      .error ("Pair", 2, 1) := rfl

/-- Negative (whole-signature formation refusal): an UNRELATED declared constructor `Box(a0, a1)`
with wrong arity (expected 1, got 2) is ALSO refused at formation! -/
theorem control1_unrelated_box_arity_refused :
    let badRule : RewriteRule :=
      { name := "rBadBox", typeContext := [("a0", .base "A"), ("a1", .base "A")], premises := []
        left := .apply "Box" [.fvar "a0", .fvar "a1"], right := .fvar "a0" }
    let badVal := mkValue [mkSortItem "A", mkSortItem "B", mkSortItem "P",
                           mkTermItem pairRule, mkTermItem boxRule, mkRewriteItem badRule]
    (elaborateReplacement badVal pairToLinkRow).isOk = false := rfl

/-- Negative (incompatible parameter sorts): `Pair(x:A, y:B) ↦ Link(y:A, x:A)` is refused
with `.replaceTyping "Pair" "Link"`. -/
theorem control1_bad_typing_refused :
    elaborateReplacement pairValue pairToBadLinkRow = .error (.replaceTyping "Pair" "Link") := rfl

-- Binary-to-collection packing control: commutative monoid `(Par, Zero)` packed to `HashBag(P)`
def zeroRule : GrammarRule :=
  { label := "Zero", category := "P", params := [], syntaxPattern := [] }

def parBinaryRule : GrammarRule :=
  { label := "Par", category := "P"
    params := [.simple "p" (.base "P"), .simple "q" (.base "P")]
    syntaxPattern := [] }

def parBagRule : GrammarRule :=
  { label := "Par", category := "P"
    params := [.simple "ps" (.collection .hashBag (.base "P"))]
    syntaxPattern := [] }

def parCommEq : Equation :=
  { name := "eqParComm", typeContext := [("p", .base "P"), ("q", .base "P")], premises := []
    left := .apply "Par" [.fvar "p", .fvar "q"]
    right := .apply "Par" [.fvar "q", .fvar "p"] }

def parAssocEq : Equation :=
  { name := "eqParAssoc", typeContext := [("p", .base "P"), ("q", .base "P"), ("r", .base "P")], premises := []
    left := .apply "Par" [.apply "Par" [.fvar "p", .fvar "q"], .fvar "r"]
    right := .apply "Par" [.fvar "p", .apply "Par" [.fvar "q", .fvar "r"]] }

def parUnitEq : Equation :=
  { name := "eqParUnit", typeContext := [("p", .base "P")], premises := []
    left := .apply "Par" [.fvar "p", .apply "Zero" []]
    right := .fvar "p" }

def parRewrite : RewriteRule :=
  { name := "rPar", typeContext := [("p", .base "P"), ("q", .base "P")], premises := []
    left := .apply "Par" [.fvar "p", .fvar "q"]
    right := .apply "Par" [.fvar "q", .fvar "p"] }

def parValue : Value :=
  mkValue [mkSortItem "P", mkTermItem zeroRule, mkTermItem parBinaryRule,
           mkEqItem parCommEq, mkEqItem parAssocEq, mkEqItem parUnitEq,
           mkRewriteItem parRewrite] ["P"]

def parNonCommValue : Value :=
  mkValue [mkSortItem "P", mkTermItem zeroRule, mkTermItem parBinaryRule,
           mkEqItem parAssocEq, mkEqItem parUnitEq, mkRewriteItem parRewrite] ["P"]

def parPackRow : Replacement := mkReplacement "Par" parBagRule

/-- Positive (binary-to-collection packing): commutative monoid `(Par, Zero)` packs `Par(p, q)`
into `Par({p, q})` via the same `DerivedSigMor` path and records `Par`'s origin in
`binaryCollections`. -/
theorem control1_pack_par_ok :
    ∃ result, elaborateReplacement parValue parPackRow = .ok result ∧
      ReplacementSpec parValue parPackRow result ∧
      result.binaryCollections = [mkOrigin .term "Par"] ∧
      ∃ r', findRewrite? result "rPar" = some r' ∧
        r'.left = .apply "Par" [.collection .hashBag [.fvar "p", .fvar "q"] none] ∧
        r'.right = .apply "Par" [.collection .hashBag [.fvar "q", .fvar "p"] none] := by
  have hRun : (elaborateReplacement parValue parPackRow).isOk = true := by decide +kernel
  cases h : elaborateReplacement parValue parPackRow with
  | error e => rw [h] at hRun; cases hRun
  | ok result =>
      refine ⟨result, rfl, elaborateReplacement_meets_spec parValue parPackRow h, ?_, ?_⟩
      · have hB : ((elaborateReplacement parValue parPackRow).toOption.map (·.binaryCollections)) =
            some [mkOrigin .term "Par"] := by decide +kernel
        rw [h] at hB; exact Option.some.inj hB
      · have hRw : ((elaborateReplacement parValue parPackRow).toOption.bind (fun v => findRewrite? v "rPar")) =
            some { parRewrite with
              left := .apply "Par" [.collection .hashBag [.fvar "p", .fvar "q"] none]
              right := .apply "Par" [.collection .hashBag [.fvar "q", .fvar "p"] none] } := by decide +kernel
        rw [h] at hRw
        exact ⟨_, hRw, rfl, rfl⟩

/-- Negative (faithfulness refusal): packing a binary op into `HashBag` without commutativity
is refused by `checkFaithful` with `.replaceAddsLaws "Par" "Par" "commutativity"`. -/
theorem control1_pack_noncomm_refused :
    elaborateReplacement parNonCommValue parPackRow =
      .error (.replaceAddsLaws "Par" "Par" "commutativity") := rfl

end Control1

/-! ## Control 2: Capture avoidance under binders & binder-introducing derived template -/

section Control2

def wrapSrcArities : List (String × Nat) := [("Wrap", 1), ("Link", 2)]
def wrapTgtArities : List (String × Nat) := [("Link", 2)]

/-- Template `λ z. Link(^0, slot₀)` in `withMetas (aritySignature wrapTgtArities) [([], ())]`:
introduces a fresh binder `z` around `Link`, placing `z` (`^0`) in arg 0 and the incoming
argument `slot₀` in arg 1. Under `DerivedSigMor.mapTerm`, any outer free index `^k` in `slot₀`
is automatically shifted to `^(k+1)` so `z` never captures it! -/
def wrapIntroTemplate :
    Term (withMetas (aritySignature wrapTgtArities) [([], ())]) [] () :=
  let S := withMetas (aritySignature wrapTgtArities) [([], ())]
  have hLinkOk : ∀ k, ("Link", k) ∈ wrapTgtArities → 2 = k := by
    intro k hk; simp [wrapTgtArities] at hk; exact hk.symm
  let zVar : Term S (([()] : List (aritySignature wrapTgtArities).Srt) ++ []) () := Term.var .zero
  let slot0InBody : Term S (([()] : List (aritySignature wrapTgtArities).Srt) ++ []) () :=
    Term.op (S := S) (.inr (MetaOp.mk ⟨0, by decide⟩)) .nil
  let linkBody : Term S (([()] : List (aritySignature wrapTgtArities).Srt) ++ []) () :=
    Term.op (S := S) (.inl (.apply "Link" 2 hLinkOk)) (.cons zVar (.cons slot0InBody .nil))
  Term.op (S := S) (.inl (.lambda (some "z"))) (.cons linkBody .nil)

/-- Binder-introducing `DerivedSigMor` sending `Wrap(t) ↦ λ z. Link(z, t)` and keeping `Link`. -/
def wrapDerivedMor :
    DerivedSigMor (aritySignature wrapSrcArities) (aritySignature wrapTgtArities) :=
  mkErasedOpMor fun label n ok =>
    if hW : label = "Wrap" then
      have hn : n = 1 := ok 1 (by simp [wrapSrcArities, hW])
      castTemplateSlots (by rw [hn]; rfl) wrapIntroTemplate
    else
      have hTgt : ∀ k, (label, k) ∈ wrapTgtArities → n = k := fun k hk =>
        ok k (by simp [wrapSrcArities, wrapTgtArities] at hk ⊢; exact Or.inr hk)
      strictTemplate (U := aritySignature wrapTgtArities) (s := ()) (.apply label n hTgt)

/-- Positive (capture-avoiding binder introduction): `Wrap(^0)` maps to `λ z. Link(^0, ^1)` —
the outer bound variable `^0` is shifted to `^1` inside `λ z`, avoiding capture by `z` (`^0`)! -/
theorem control2_binder_intro_no_capture :
    applyErased wrapDerivedMor (.apply "Wrap" [.bvar 0]) =
      .ok (.lambda (some "z") (.apply "Link" [.bvar 0, .bvar 1])) := rfl

/-- Positive (nested under an existing binder): `λ x. Wrap(^0)` maps to
`λ x. λ z. Link(^0, ^1)`, preserving `x` as `^1` inside `λ z`. -/
theorem control2_nested_binder_no_capture :
    applyErased wrapDerivedMor (.lambda (some "x") (.apply "Wrap" [.bvar 0])) =
      .ok (.lambda (some "x") (.lambda (some "z") (.apply "Link" [.bvar 0, .bvar 1]))) := rfl

/-- Negative: the captured term `λ z. Link(^0, ^0)` is strictly distinct from the result. -/
theorem control2_captured_output_rejected :
    applyErased wrapDerivedMor (.apply "Wrap" [.bvar 0]) ≠
      .ok (.lambda (some "z") (.apply "Link" [.bvar 0, .bvar 0])) := by
  rw [control2_binder_intro_no_capture]
  intro h
  cases h

/-- Negative: ill-formed binary `Wrap(^0, ^1)` is refused at formation with `("Wrap", 1, 2)`. -/
theorem control2_wrap_arity_refused :
    applyErased wrapDerivedMor (.apply "Wrap" [.bvar 0, .bvar 1]) =
      .error ("Wrap", 1, 2) := rfl

/-- Positive (existing binder with outer free `^1` under `Pair ↦ Link`): `λ x. Pair(^0, ^1)`
maps to `λ x. Link(^1, ^0)`, keeping both indices intact. -/
theorem control2_pair_under_binder_open :
    let openRw : RewriteRule :=
      { name := "rOpen", typeContext := [], premises := []
        left := .lambda (some "x") (.apply "Pair" [.bvar 0, .bvar 1])
        right := .lambda (some "x") (.apply "Pair" [.bvar 1, .bvar 0]) }
    let val := mkValue [mkSortItem "A", mkSortItem "B", mkSortItem "P",
                        mkTermItem pairRule, mkRewriteItem openRw]
    (elaborateReplacement val pairToLinkRow).toOption.bind (fun v => findRewrite? v "rOpen") =
      some { openRw with
        left := .lambda (some "x") (.apply "Link" [.bvar 1, .bvar 0])
        right := .lambda (some "x") (.apply "Link" [.bvar 0, .bvar 1]) } := by
  decide +kernel

end Control2

/-! ## Control 3: Non-injective maps (constructor collapse & sort identification) -/

section Control3

def cRule : GrammarRule := { label := "c", category := "A", params := [], syntaxPattern := [] }
def dRule : GrammarRule := { label := "d", category := "A", params := [], syntaxPattern := [] }
def eRule : GrammarRule := { label := "e", category := "A", params := [], syntaxPattern := [] }
def fRule : GrammarRule := { label := "f", category := "A", params := [], syntaxPattern := [] }

def collapseSrcArities : List (String × Nat) := [("c", 0), ("d", 0)]

/-- Typed non-injective constructor collapse `{c, d} ↦ e` into `{e, f}` (`f` outside image). -/
def collapseTypedMor :
    DerivedSigMor (typedSignature [cRule, dRule]) (typedSignature [eRule, fRule]) :=
  mkTypedCtorMor fun idx slots ok =>
    have hCat : ([cRule, dRule].get idx).category = "A" := by
      cases idx using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact Fin.elim0 k
    have hSlots : ([cRule, dRule].get idx).params = [] := by
      cases idx using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact Fin.elim0 k
    have hS : slots = [] := by rw [hSlots] at ok; exact Option.some.inj ok.symm
    have hEmpty : mapArities (id : ValueSort → ValueSort)
        ((typedSignature [cRule, dRule]).arity (.ctor idx slots ok)) = [] := by
      subst hS; rfl
    castTemplateSlots hEmpty.symm
      (castTermSort (by rw [hCat]; rfl)
        (Term.op (S := withMetas (typedSignature [eRule, fRule]) [])
          (.inl (.ctor ⟨0, by decide⟩ [] rfl)) .nil))

def emptyDecl (S : Signature) : PEmpty → MetaArity S := fun x => nomatch x

/-- Positive (non-injective constructor collapse): both `c` and `d` map to the exact same
target term `e`! -/
theorem control3_collapse_c_and_d_same :
    let d := emptyDecl (typedSignature [cRule, dRule])
    let cTerm : Term (Mettapedia.OSLF.Binding.ContextualFamily.signature (typedSignature [cRule, dRule]) d)
        [] (ValueSort.expr (.base "A")) :=
      Term.op (.inl (.ctor ⟨0, by decide⟩ [] rfl)) .nil
    let dTerm : Term (Mettapedia.OSLF.Binding.ContextualFamily.signature (typedSignature [cRule, dRule]) d)
        [] (ValueSort.expr (.base "A")) :=
      Term.op (.inl (.ctor ⟨1, by decide⟩ [] rfl)) .nil
    collapseTypedMor.mapTerm d (Mettapedia.OSLF.Binding.mapVar id) cTerm =
      collapseTypedMor.mapTerm d (Mettapedia.OSLF.Binding.mapVar id) dTerm := rfl

/-- Negative (target `f` is outside the image of `{c, d}`): `c`'s image is `e`, not `f`. -/
theorem control3_collapse_f_not_hit :
    let d := emptyDecl (typedSignature [cRule, dRule])
    let cTerm : Term (Mettapedia.OSLF.Binding.ContextualFamily.signature (typedSignature [cRule, dRule]) d)
        [] (ValueSort.expr (.base "A")) :=
      Term.op (.inl (.ctor ⟨0, by decide⟩ [] rfl)) .nil
    let fTerm : Term (Mettapedia.OSLF.Binding.ContextualFamily.signature (typedSignature [eRule, fRule])
        (collapseTypedMor.mapDeclaration d)) [] (ValueSort.expr (.base "A")) :=
      Term.op (.inl (.ctor ⟨1, by decide⟩ [] rfl)) .nil
    collapseTypedMor.mapTerm d (Mettapedia.OSLF.Binding.mapVar id) cTerm ≠ fTerm := by
  dsimp only
  intro h
  cases h

-- Sort identification: `S1, S2 ↦ T` (`c1 : S1`, `c2 : S2` both map to sort `T`)
def s1Rule : GrammarRule := { label := "c1", category := "S1", params := [], syntaxPattern := [] }
def s2Rule : GrammarRule := { label := "c2", category := "S2", params := [], syntaxPattern := [] }
def t1Rule : GrammarRule := { label := "t1", category := "T", params := [], syntaxPattern := [] }
def t2Rule : GrammarRule := { label := "t2", category := "T", params := [], syntaxPattern := [] }

def mergeSortName (s : String) : String :=
  if s = "S1" ∨ s = "S2" then "T" else s

def mergeTypeExpr : TypeExpr → TypeExpr
  | .base s => .base (mergeSortName s)
  | .arrow a b => .arrow (mergeTypeExpr a) (mergeTypeExpr b)
  | .multiBinder inner => .multiBinder (mergeTypeExpr inner)
  | .collection k e => .collection k (mergeTypeExpr e)

def mergeValueSort : ValueSort → ValueSort
  | .expr t => .expr (mergeTypeExpr t)
  | .abs d c => .abs (mergeTypeExpr d) (mergeTypeExpr c)
  | .multiAbs d c => .multiAbs (mergeTypeExpr d) (mergeTypeExpr c)

/-- Non-injective sort-identifying `DerivedSigMor` collapsing `S1` and `S2` onto `T`. -/
def sortIdentifyMor :
    DerivedSigMor (typedSignature [s1Rule, s2Rule]) (typedSignature [t1Rule, t2Rule]) where
  sortMap := mergeValueSort
  template
    | .ctor ⟨0, _⟩ slots ok =>
        have hEmpty : slots = [] := by simpa [s1Rule, paramSlots] using ok.symm
        castTemplateSlots (by subst hEmpty; rfl)
          (Term.op (S := withMetas (typedSignature [t1Rule, t2Rule]) [])
            (.inl (.ctor ⟨0, by decide⟩ [] rfl)) .nil)
    | .ctor ⟨1, _⟩ slots ok =>
        have hEmpty : slots = [] := by simpa [s2Rule, paramSlots] using ok.symm
        castTemplateSlots (by subst hEmpty; rfl)
          (Term.op (S := withMetas (typedSignature [t1Rule, t2Rule]) [])
            (.inl (.ctor ⟨1, by decide⟩ [] rfl)) .nil)
    | .coll kind count rest elem =>
        castTemplateSlots (by simp [typedSignature, typedArity, mapArities, mapArity, mergeValueSort])
          (Term.op (S := withMetas (typedSignature [t1Rule, t2Rule]) (List.replicate count ([], ValueSort.expr (mergeTypeExpr elem))))
            (.inl (.coll kind count rest (mergeTypeExpr elem)))
            (DerivedSigMor.genericArgs (U := typedSignature [t1Rule, t2Rule])
              (List.replicate count ([], ValueSort.expr (mergeTypeExpr elem)))))
    | .lam name dom cod =>
        Term.op (S := withMetas (typedSignature [t1Rule, t2Rule]) [([ValueSort.expr (mergeTypeExpr dom)], ValueSort.expr (mergeTypeExpr cod))])
          (.inl (.lam name (mergeTypeExpr dom) (mergeTypeExpr cod)))
          (DerivedSigMor.genericArgs (U := typedSignature [t1Rule, t2Rule])
            [([ValueSort.expr (mergeTypeExpr dom)], ValueSort.expr (mergeTypeExpr cod))])
    | .mlam n names dom cod =>
        castTemplateSlots (by simp [typedSignature, typedArity, mapArities, mapArity, mergeValueSort])
          (Term.op (S := withMetas (typedSignature [t1Rule, t2Rule]) [(List.replicate n (ValueSort.expr (mergeTypeExpr dom)), ValueSort.expr (mergeTypeExpr cod))])
            (.inl (.mlam n names (mergeTypeExpr dom) (mergeTypeExpr cod)))
            (DerivedSigMor.genericArgs (U := typedSignature [t1Rule, t2Rule])
              [(List.replicate n (ValueSort.expr (mergeTypeExpr dom)), ValueSort.expr (mergeTypeExpr cod))]))
    | .subst dom cod =>
        Term.op (S := withMetas (typedSignature [t1Rule, t2Rule]) [([ValueSort.expr (mergeTypeExpr dom)], ValueSort.expr (mergeTypeExpr cod)), ([], ValueSort.expr (mergeTypeExpr dom))])
          (.inl (.subst (mergeTypeExpr dom) (mergeTypeExpr cod)))
          (DerivedSigMor.genericArgs (U := typedSignature [t1Rule, t2Rule])
            [([ValueSort.expr (mergeTypeExpr dom)], ValueSort.expr (mergeTypeExpr cod)), ([], ValueSort.expr (mergeTypeExpr dom))])

/-- Positive (sort identification): distinct source sorts `S1` and `S2` map to the same target
sort `T` under `sortIdentifyMor`. -/
theorem control3_sort_identification_noninjective :
    sortIdentifyMor.sortMap (.expr (.base "S1")) = sortIdentifyMor.sortMap (.expr (.base "S2")) ∧
      ValueSort.expr (.base "S1") ≠ ValueSort.expr (.base "S2") :=
  ⟨rfl, by decide⟩

/-- Negative: applying a 0-ary collapsed constructor `c` to an argument `c(x)` is refused at
formation with `("c", 0, 1)`. -/
theorem control3_arity_refusal_under_quotient :
    formPattern collapseSrcArities 0 (.apply "c" [.fvar "x"]) (Nat.le_refl _) =
      .error ("c", 0, 1) := rfl

end Control3

/-! ## Control 4: Composed renaming (`replace` composed with `export ... as ...`) -/

section Control4

def kRule : GrammarRule :=
  { label := "K", category := "P"
    params := [.simple "x" (.base "A"), .simple "y" (.base "B")]
    syntaxPattern := [] }

def lRule : GrammarRule :=
  { label := "L", category := "P"
    params := [.simple "y" (.base "B"), .simple "x" (.base "A")]
    syntaxPattern := [] }

def kRewrite : RewriteRule :=
  { name := "rK"
    typeContext := [("a0", .base "A"), ("b0", .base "B")]
    premises := []
    left := .apply "K" [.fvar "a0", .fvar "b0"]
    right := .lambda (some "x") (.apply "K" [.bvar 0, .fvar "b0"])
    bindings := some
      { dependencies := [("b0", [.base "A"])]
        occurrences :=
          [{ name := "b0", site := .right, path := [0, 1], arguments := [.fvar "a0"] }] } }

def kValue : Value :=
  mkValue [mkSortItem "A", mkSortItem "B", mkSortItem "P",
           mkTermItem kRule, mkRewriteItem kRewrite] ["A", "B", "P"]

def kToLRow : Replacement := mkReplacement "K" lRule
def exportARow : Export := mkExport "A" (some "A'")
def exportMissingRow : Export := mkExport "Missing" (some "M'")
def exportCollideRow : Export := mkExport "A" (some "B")

def kToLPlan : ReplacementPlan kRule lRule :=
  Option.get (buildReplacementPlan kRule lRule) (by decide)

def kReplaceInterp :
    SourceInterpretation [kRule] (replaceRules [kRule] kRule lRule)
      (replacementSourceArities [kRule] kRule lRule)
      (declaredArities (replaceRules [kRule] kRule lRule)) :=
  SourceInterpretation.ofReplacement [kRule] kRule lRule kToLPlan
    (by intro idx _; cases idx using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i)
    (by decide)
    (by intro r hr hEq; simp at hr; rw [hr] at hEq; simp [kRule, lRule] at hEq)

def kRenameInterp :
    SourceInterpretation (replaceRules [kRule] kRule lRule)
      ((replaceRules [kRule] kRule lRule).map (renameGrammarRuleSort "A" "A'"))
      (declaredArities (replaceRules [kRule] kRule lRule))
      (declaredArities ((replaceRules [kRule] kRule lRule).map (renameGrammarRuleSort "A" "A'"))) :=
  SourceInterpretation.ofRename (replaceRules [kRule] kRule lRule) "A" "A'"

/-- Positive (categorical composition): composing `SourceInterpretation.ofReplacement` (`K ↦ L`)
with `SourceInterpretation.ofRename` (`A ↦ A'`) via `SourceInterpretation.comp` (`DerivedSigMor.comp`)
agrees with sequential execution on patterns. -/
theorem control4_comp_agrees_with_sequential :
    let I_comp := kReplaceInterp.comp kRenameInterp
    let p := Pattern.lambda (some "x") (.apply "K" [.bvar 0, .fvar "b0"])
    (I_comp.applyPattern p).toOption = ((kReplaceInterp.applyPattern p).bind kRenameInterp.applyPattern).toOption ∧
      (I_comp.applyPattern p).toOption = some (.lambda (some "x") (.apply "L" [.fvar "b0", .bvar 0])) := by
  decide +kernel

/-- Positive (full `Value` sequential pipeline): `replace K with L` followed by `export A as A'`
renames sort `A` to `A'`, updates `K` to `L`, relocates the `RuleBindingSpec` occurrence path
from `[0, 1]` to `[0, 0]` and its dependency sort from `A` to `A'`, updates `exports`, and
preserves all item origins. -/
theorem control4_replace_then_export_ok :
    ((elaborateReplacement kValue kToLRow).bind (elaborateExport 1 · exportARow)).toOption.map
      (fun v₂ => (v₂.entries.map (·.origin), v₂.exports, findRewrite? v₂ "rK")) =
      some (kValue.entries.map (·.origin), ["A'", "B", "P", "A'"],
        some {
          name := "rK"
          typeContext := [("a0", .base "A'"), ("b0", .base "B")]
          premises := []
          left := .apply "L" [.fvar "b0", .fvar "a0"]
          right := .lambda (some "x") (.apply "L" [.fvar "b0", .bvar 0])
          bindings := some
            { dependencies := [("b0", [.base "A'"])]
              occurrences :=
                [{ name := "b0", site := .right, path := [0, 0], arguments := [.fvar "a0"] }] }
        }) := by
  decide +kernel

/-- Negative (missing sort): `export Missing as M'` is refused with `.renameMissing "Missing"`. -/
theorem control4_export_missing_refused :
    elaborateExport 1 kValue exportMissingRow = .error (.renameMissing "Missing") := rfl

/-- Negative (sort collision): `export A as B` when `B` is already declared is refused! -/
theorem control4_export_collision_refused :
    (elaborateExport 1 kValue exportCollideRow).isOk = false := by
  decide +kernel

end Control4

/-! ## Control 5: Nested derived template composed with replacement on parsed `.module` sources -/

section Control5

def nestedARule : GrammarRule :=
  { label := "A", category := "T"
    params := [.simple "x" (.base "T"), .simple "y" (.base "T")]
    syntaxPattern := [.terminal "a", .nonTerminal "x", .nonTerminal "y"] }

def nestedBindRule : GrammarRule :=
  { label := "Bind", category := "T"
    params := [.abstraction "body" (.arrow (.base "T") (.base "T"))]
    syntaxPattern := [.terminal "bind", .nonTerminal "body"] }

def nestedBoxRule : GrammarRule :=
  { label := "Box", category := "T"
    params := [.simple "z" (.base "T")]
    syntaxPattern := [.terminal "box", .nonTerminal "z"] }

def nestedPairRule : GrammarRule :=
  { label := "Pair", category := "T"
    params := [.simple "x" (.base "T"), .simple "y" (.base "T")]
    syntaxPattern := [.terminal "pair", .nonTerminal "x", .nonTerminal "y"] }

def nestedSwapRule : GrammarRule :=
  { label := "Swap", category := "T"
    params := [.simple "y" (.base "T"), .simple "x" (.base "T")]
    syntaxPattern := [.terminal "swap", .nonTerminal "y", .nonTerminal "x"] }

def nestedSrcRules : List GrammarRule := [nestedARule, nestedBindRule]
def nestedMidRules : List GrammarRule := [nestedBoxRule, nestedPairRule, nestedBindRule]
def nestedTgtRules : List GrammarRule := replaceRules nestedMidRules nestedPairRule nestedSwapRule

def nestedMidArities : List (String × Nat) :=
  replacementSourceArities nestedMidRules nestedPairRule nestedSwapRule

def nestedSrcArities : List (String × Nat) :=
  ("A", 2) :: nestedMidArities

def nestedTgtArities : List (String × Nat) :=
  declaredArities nestedTgtRules

/-- Parsed `UseDistinct` rewrite from `NestedDerivedSrc`, proved equal to the elaborated module row. -/
def nestedUseDistinctBase : RewriteRule :=
  { name := "UseDistinct"
    typeContext := [("x", .base "T"), ("y", .base "T")]
    premises := []
    left := .apply "Bind" [.lambda (some "u") (.apply "A" [.fvar "x", .fvar "y"])]
    right := .apply "Bind" [.lambda (some "u") (.apply "A" [.fvar "x", .fvar "y"])] }

/-- Parsed `UseEqual` rewrite from `NestedDerivedSrc`, proved equal to the elaborated module row. -/
def nestedUseEqualBase : RewriteRule :=
  { name := "UseEqual"
    typeContext := [("x", .base "T")]
    premises := []
    left := .apply "Bind" [.lambda (some "u") (.apply "A" [.fvar "x", .fvar "x"])]
    right := .apply "Bind" [.lambda (some "u") (.apply "A" [.fvar "x", .fvar "x"])] }

/-- Confirm all three parsed `.module` sources elaborate cleanly, that their elaborated term lists
equal `nestedSrcRules`, `nestedMidRules`, and `nestedTgtRules` (with `NestedDerivedTgt`'s
`Replacements` block producing `replaceRules nestedMidRules nestedPairRule nestedSwapRule`),
and that both parsed rewrites equal `nestedUseDistinctBase` and `nestedUseEqualBase`. -/
theorem control5_parsed_modules_elaborate :
    NestedDerivedSrc.language.toOption.map (·.terms) = some nestedSrcRules ∧
    NestedDerivedMid.language.toOption.map (·.terms) = some nestedMidRules ∧
    NestedDerivedTgt.language.toOption.map (·.terms) = some nestedTgtRules ∧
    NestedDerivedSrc.language.toOption.bind (fun l => l.rewrites.find? (·.name == "UseDistinct")) =
      some nestedUseDistinctBase ∧
    NestedDerivedSrc.language.toOption.bind (fun l => l.rewrites.find? (·.name == "UseEqual")) =
      some nestedUseEqualBase := by
  decide +kernel

/-- Typed `DerivedSigMor` for `F : Src → Mid`, mapping `A(x, y) ↦ Box(Pair(x, y))` and keeping `Bind`. -/
def nestedFTypedMor :
    DerivedSigMor (typedSignature nestedSrcRules) (typedSignature nestedMidRules) :=
  mkTypedCtorMor fun idx slots ok => by
    cases idx using Fin.cases with
    | zero =>
        have hSlots : slots = [.expr (.base "T"), .expr (.base "T")] := Option.some.inj ok.symm
        let S := withMetas (typedSignature nestedMidRules) [([], .expr (.base "T")), ([], .expr (.base "T"))]
        let x0 : Term S [] (.expr (.base "T")) := Term.op (S := S) (.inr (MetaOp.mk ⟨0, by decide⟩)) .nil
        let x1 : Term S [] (.expr (.base "T")) := Term.op (S := S) (.inr (MetaOp.mk ⟨1, by decide⟩)) .nil
        let pairTm : Term S [] (.expr (.base "T")) :=
          Term.op (S := S) (.inl (.ctor ⟨1, by decide⟩ [.expr (.base "T"), .expr (.base "T")] rfl))
            (.cons x0 (.cons x1 .nil))
        exact castTemplateSlots (by subst hSlots; rfl)
          (Term.op (S := S) (.inl (.ctor ⟨0, by decide⟩ [.expr (.base "T")] rfl)) (.cons pairTm .nil))
    | succ j =>
        cases j using Fin.cases with
        | zero =>
            have hSlots : slots = [.abs (.base "T") (.base "T")] := Option.some.inj ok.symm
            let S := withMetas (typedSignature nestedMidRules) [([], .abs (.base "T") (.base "T"))]
            let b0 : Term S [] (.abs (.base "T") (.base "T")) := Term.op (S := S) (.inr (MetaOp.mk ⟨0, by decide⟩)) .nil
            exact castTemplateSlots (by subst hSlots; rfl)
              (Term.op (S := S) (.inl (.ctor ⟨2, by decide⟩ [.abs (.base "T") (.base "T")] rfl)) (.cons b0 .nil))
        | succ k => exact Fin.elim0 k

/-- Erased template `Box(Pair(slot₀, slot₁))` in `withMetas (aritySignature nestedMidArities) [([], ()), ([], ())]`. -/
def nestedBoxPairTemplate :
    Term (withMetas (aritySignature nestedMidArities) [([], ()), ([], ())]) [] () :=
  let S := withMetas (aritySignature nestedMidArities) [([], ()), ([], ())]
  have hBoxOk : ∀ k, ("Box", k) ∈ nestedMidArities → 1 = k := by
    intro k hk; simp [nestedMidArities, replacementSourceArities, declaredArities,
      nestedMidRules, nestedBoxRule, nestedPairRule, nestedBindRule, nestedSwapRule] at hk; exact hk.symm
  have hPairOk : ∀ k, ("Pair", k) ∈ nestedMidArities → 2 = k := by
    intro k hk; simp [nestedMidArities, replacementSourceArities, declaredArities,
      nestedMidRules, nestedBoxRule, nestedPairRule, nestedBindRule, nestedSwapRule] at hk; exact hk.symm
  Term.op (S := S) (.inl (.apply "Box" 1 hBoxOk))
    (.cons (Term.op (S := S) (.inl (.apply "Pair" 2 hPairOk))
      (.cons (Term.op (.inr (MetaOp.mk ⟨0, by decide⟩)) .nil)
        (.cons (Term.op (.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) .nil))) .nil)

/-- Erased `DerivedSigMor` for `F : Src → Mid`, mapping `A(x, y) ↦ Box(Pair(x, y))` and preserving all other constructors and core forms. -/
def nestedFErasedMor :
    DerivedSigMor (aritySignature nestedSrcArities) (aritySignature nestedMidArities) :=
  mkErasedOpMor fun label n ok =>
    if hA : label = "A" then
      match n, ok with
      | 2, _ => nestedBoxPairTemplate
      | m, ok =>
          have hm : m = 2 := ok 2 (by simp [nestedSrcArities, hA])
          castTemplateSlots (by rw [hm]; rfl) nestedBoxPairTemplate
    else
      strictTemplate (U := aritySignature nestedMidArities) (s := ())
        (.apply label n fun k hk => ok k (List.mem_cons_of_mem _ hk))

/-- Unified `SourceInterpretation` `F` mapping `A(x, y) ↦ Box(Pair(x, y))` with nested child paths
`A.0 ↦ [0, 0]` and `A.1 ↦ [0, 1]`. -/
def nestedF :
    SourceInterpretation nestedSrcRules nestedMidRules nestedSrcArities nestedMidArities :=
  SourceInterpretation.ofDerived id id nestedFTypedMor nestedFErasedMor id
    (fun op i => if op = "A" then match i with | 0 => some [0, 0] | 1 => some [0, 1] | _ => none else some [i])

def nestedPairToSwapPlan : ReplacementPlan nestedPairRule nestedSwapRule :=
  Option.get (buildReplacementPlan nestedPairRule nestedSwapRule) (by decide)

/-- Genuine `SourceInterpretation.ofReplacement` `G` swapping `Pair(x, y) => Swap(y, x)` on the
parsed `NestedDerivedMid` / `NestedDerivedTgt` grammar rules. -/
def nestedG :
    SourceInterpretation nestedMidRules nestedTgtRules nestedMidArities nestedTgtArities :=
  SourceInterpretation.ofReplacement nestedMidRules nestedPairRule nestedSwapRule nestedPairToSwapPlan
    (by
      intro idx hLbl
      cases idx using Fin.cases with
      | zero => simp [nestedMidRules, nestedBoxRule, nestedPairRule] at hLbl
      | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [nestedMidRules, nestedBindRule, nestedPairRule] at hLbl
              | succ m => exact Fin.elim0 m)
    (by decide)
    (by
      intro r hr hEq; simp [nestedMidRules] at hr
      rcases hr with rfl | rfl | rfl <;>
        simp [nestedBoxRule, nestedPairRule, nestedBindRule, nestedSwapRule] at hEq)

/-- Dropping negative-control interpretation `G_drop : Mid → Mid` sending `Pair(x, y) ↦ Box(y)`,
dropping slot 0 (`childPath "Pair" 0 = none`) and moving slot 1 to `[0]`. -/
def nestedDropTypedMor :
    DerivedSigMor (typedSignature nestedMidRules) (typedSignature nestedMidRules) :=
  mkTypedCtorMor fun idx slots ok => by
    cases idx using Fin.cases with
    | zero => exact strictTemplate (U := typedSignature nestedMidRules) (.ctor ⟨0, by decide⟩ slots ok)
    | succ j =>
        cases j using Fin.cases with
        | zero =>
            have hSlots : slots = [.expr (.base "T"), .expr (.base "T")] := Option.some.inj ok.symm
            let S := withMetas (typedSignature nestedMidRules) [([], .expr (.base "T")), ([], .expr (.base "T"))]
            let x1 : Term S [] (.expr (.base "T")) := Term.op (S := S) (.inr (MetaOp.mk ⟨1, by decide⟩)) .nil
            exact castTemplateSlots (by subst hSlots; rfl)
              (Term.op (S := S) (.inl (.ctor ⟨0, by decide⟩ [.expr (.base "T")] rfl)) (.cons x1 .nil))
        | succ k =>
            cases k using Fin.cases with
            | zero => exact strictTemplate (U := typedSignature nestedMidRules) (.ctor ⟨2, by decide⟩ slots ok)
            | succ m => exact Fin.elim0 m

def nestedDropPairTemplate :
    Term (withMetas (aritySignature (declaredArities nestedMidRules)) [([], ()), ([], ())]) [] () :=
  let S := withMetas (aritySignature (declaredArities nestedMidRules)) [([], ()), ([], ())]
  have hBoxOk : ∀ k, ("Box", k) ∈ declaredArities nestedMidRules → 1 = k := by
    intro k hk; simp [declaredArities, nestedMidRules, nestedBoxRule, nestedPairRule, nestedBindRule] at hk; exact hk.symm
  Term.op (S := S) (.inl (.apply "Box" 1 hBoxOk)) (.cons (Term.op (.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) .nil)

def nestedDropErasedMor :
    DerivedSigMor (aritySignature nestedMidArities) (aritySignature (declaredArities nestedMidRules)) :=
  mkErasedOpMor fun label n ok =>
    if hP : label = "Pair" then
      match n, ok with
      | 2, _ => nestedDropPairTemplate
      | m, ok =>
          have hm : m = 2 := ok 2 (by simp [nestedMidArities, replacementSourceArities, declaredArities,
            nestedMidRules, nestedBoxRule, nestedPairRule, nestedBindRule, nestedSwapRule, hP])
          castTemplateSlots (by rw [hm]; rfl) nestedDropPairTemplate
    else
      strictTemplate (U := aritySignature (declaredArities nestedMidRules)) (s := ())
        (.apply label n fun k hk => ok k (by
          simp [nestedMidArities, replacementSourceArities, declaredArities,
            nestedMidRules, nestedBoxRule, nestedPairRule, nestedBindRule, nestedSwapRule] at hk ⊢; exact Or.inr hk))

def nestedGDrop :
    SourceInterpretation nestedMidRules nestedMidRules
      nestedMidArities (declaredArities nestedMidRules) :=
  SourceInterpretation.ofDerived id id nestedDropTypedMor nestedDropErasedMor id
    (fun op i => if op = "Pair" then match i with | 1 => some [0] | _ => none else some [i])

/-- Confirm the exact composed `childPath` equation on the nested derived template:
`(nestedF.comp nestedG).childPath "A" 0 = some [0, 1]` and `1 = some [0, 0]`, NOT the
un-swapped `[0, 0]` / `[0, 1]`. -/
theorem control5_comp_childPath_nested :
    (nestedF.comp nestedG).childPath "A" 0 = some [0, 1] ∧
    (nestedF.comp nestedG).childPath "A" 1 = some [0, 0] ∧
    (nestedF.comp nestedG).childPath "A" 0 ≠ nestedF.childPath "A" 0 := by
  decide +kernel

private theorem nestedF_templatePattern_other (probe : Nat → String)
    (op : String) (hA : op ≠ "A") (m : Nat) (ok : ∀ k, (op, k) ∈ nestedSrcArities → m = k) :
    templatePattern probe (nestedFErasedMor.template (sort := ()) (.apply op m ok)) =
      .apply op (List.ofFn fun idx : Fin m => .fvar (probe idx.val)) := by
  dsimp only [nestedFErasedMor, mkErasedOpMor]
  simp only [hA, ↓reduceDIte]
  exact templatePattern_strictTemplate probe op m _

/-- Structural contract: `nestedF` satisfies `ChildPathOnTemplate`, proved cleanly via
`templatePattern_strictTemplate`, `compChildPath_eq_of_declared`, and `compChildPath_eq_of_strict`. -/
theorem control5_nestedF_childPathOnTemplate : nestedF.ChildPathOnTemplate := by
  have hReaches : ∀ (op : String) (n : Nat) (ok : ∀ k, (op, k) ∈ nestedSrcArities → n = k)
      (i : Nat) (_ : i < n) (first : List Nat), nestedF.childPath op i = some first →
      ∀ probe : Nat → String,
        Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?
          (templatePattern probe (nestedF.erased.template (sort := ()) (.apply op n ok))) first =
          some (probe i) := by
    intro op n ok i hi first hfc probe
    by_cases hA : op = "A"
    · subst hA; have hn : n = 2 := ok 2 (by simp [nestedSrcArities]); subst hn
      dsimp only [nestedF, SourceInterpretation.ofDerived] at hfc; simp only [↓reduceIte] at hfc
      have hT : templatePattern probe (nestedF.erased.template (sort := ()) (.apply "A" 2 ok)) =
          .apply "Box" [.apply "Pair" [.fvar (probe 0), .fvar (probe 1)]] := rfl
      rw [hT]
      match i, hi, hfc with
      | 0, _, hfc => cases hfc; rfl
      | 1, _, hfc => cases hfc; rfl
    · dsimp only [nestedF, SourceInterpretation.ofDerived] at hfc; simp only [hA, ↓reduceIte] at hfc
      cases hfc
      rw [show templatePattern probe (nestedF.erased.template (sort := ()) (.apply op n ok)) =
          .apply op (List.ofFn fun idx : Fin n => .fvar (probe idx.val)) from
        nestedF_templatePattern_other probe op hA n ok]
      simp [Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?, hi]
  refine ⟨hReaches, fun gChildPath op n ok i hi first hfc => ?_⟩
  by_cases hA : op = "A"
  · exact compChildPath_eq_of_declared nestedF gChildPath op n ok i first hfc
      (by subst hA; rfl) (hReaches op n ok i hi first hfc)
  · exact compChildPath_eq_of_strict nestedF gChildPath op n ok i hi first hfc
      (by dsimp [nestedF, SourceInterpretation.ofDerived]; simp [hA])
      (fun probe m ok' => nestedF_templatePattern_other probe op hA m ok')

/-- Helper: `nestedF` satisfies `PreservesCoreForms` (one line via `mkErasedOpMor_preservesCoreForms`). -/
theorem control5_nestedF_preservesCoreForms : PreservesCoreForms nestedF.erased :=
  mkErasedOpMor_preservesCoreForms _

/-- Direct instantiation of the general equational theorems `SourceInterpretation.comp_childPath_eq_movePath`
and `SourceInterpretation.comp_movePath` on `(nestedF, nestedG)` and `(nestedF, nestedGDrop)` for
EVERY arity-well-formed pattern `p` and occurrence path `path`. -/
theorem control5_comp_movePath_general {p q : Pattern} (hf : nestedF.applyPattern p = .ok q)
    (path : List Nat) :
    (nestedF.comp nestedG).movePath p path = (nestedF.movePath p path).bind (nestedG.movePath q) ∧
    (nestedF.comp nestedGDrop).movePath p path = (nestedF.movePath p path).bind (nestedGDrop.movePath q) :=
  ⟨SourceInterpretation.comp_movePath nestedF nestedG
      control5_nestedF_childPathOnTemplate control5_nestedF_preservesCoreForms hf path,
   SourceInterpretation.comp_movePath nestedF nestedGDrop
      control5_nestedF_childPathOnTemplate control5_nestedF_preservesCoreForms hf path⟩

private theorem except_eq_ok_of_toOption {ε α : Type} {e : Except ε α} {a : α}
    (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error _ => cases h
  | ok x => exact congrArg Except.ok (Option.some.inj h)

/-- Parsed `UseDistinct` rewrite from `NestedDerivedSrc` enriched with a `RuleBindingSpec`
tracking BOTH `x` (`[0, 0, 0]`) and `y` (`[0, 0, 1]`) under the `Bind ^u` binder. -/
def nestedUseDistinctRule : RewriteRule :=
  { nestedUseDistinctBase with
    bindings := some
      { dependencies := [("x", [.base "T"]), ("y", [.base "T"])]
        occurrences :=
          [ { name := "x", site := .left, path := [0, 0, 0], arguments := [.bvar 0] }
          , { name := "y", site := .left, path := [0, 0, 1], arguments := [.bvar 0] } ] } }

def nestedUseDistinctExpected : RewriteRule :=
  { nestedUseDistinctBase with
    left := .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Swap" [.fvar "y", .fvar "x"]])]
    right := .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Swap" [.fvar "y", .fvar "x"]])]
    bindings := some
      { dependencies := [("x", [.base "T"]), ("y", [.base "T"])]
        occurrences :=
          [ { name := "x", site := .left, path := [0, 0, 0, 1], arguments := [.bvar 0] }
          , { name := "y", site := .left, path := [0, 0, 0, 0], arguments := [.bvar 0] } ] } }

/-- Positive control (distinct `x, y` beneath a binder on parsed `.module` source):
direct `(nestedF.comp nestedG).applyRewriteRule` equals successive `nestedF` then `nestedG`,
swapping `x` to `[0, 0, 0, 1]` and `y` to `[0, 0, 0, 0]` while verifying BOTH `occurrenceAt?`
AND `occurrenceDepthAtSite? = some 1` on BOTH routes! -/
theorem control5_distinct_under_binder :
    let direct := (nestedF.comp nestedG).applyRewriteRule nestedUseDistinctRule
    let sequential := (nestedF.applyRewriteRule nestedUseDistinctRule).bind fun (mid, ok1) =>
      if ok1 then nestedG.applyRewriteRule mid else .ok (mid, false)
    direct = sequential ∧
    direct = .ok (nestedUseDistinctExpected, true) ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? nestedUseDistinctExpected.left [0, 0, 0, 1] = some "x" ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? nestedUseDistinctExpected.left [0, 0, 0, 0] = some "y" ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? nestedUseDistinctExpected .left [0, 0, 0, 1] = some 1 ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? nestedUseDistinctExpected .left [0, 0, 0, 0] = some 1 := by
  have hDir : (nestedF.comp nestedG).applyRewriteRule nestedUseDistinctRule =
      .ok (nestedUseDistinctExpected, true) :=
    except_eq_ok_of_toOption (by decide +kernel)
  have hSeq : ((nestedF.applyRewriteRule nestedUseDistinctRule).bind fun (mid, ok1) =>
      if ok1 then nestedG.applyRewriteRule mid else .ok (mid, false)) =
      .ok (nestedUseDistinctExpected, true) :=
    except_eq_ok_of_toOption (by decide +kernel)
  refine ⟨hDir.trans hSeq.symm, hDir, by decide, by decide, by decide, by decide⟩

/-- Parsed `UseEqual` rewrite from `NestedDerivedSrc` (`Bind ^u.(A x x)`) enriched with a
`RuleBindingSpec` tracking BOTH equal-valued `x` positions under `^u` with distinct argument lists
(`[.bvar 0]` for slot 0 vs `[.fvar "x"]` for slot 1). This is the exact case where an un-pushed
nested `childPath` silently passes both the occurrence-name and depth guards while pointing at
the wrong slot! -/
def nestedUseEqualRule : RewriteRule :=
  { nestedUseEqualBase with
    bindings := some
      { dependencies := [("x", [.base "T"])]
        occurrences :=
          [ { name := "x", site := .left, path := [0, 0, 0], arguments := [.bvar 0] }
          , { name := "x", site := .left, path := [0, 0, 1], arguments := [.fvar "x"] } ] } }

def nestedUseEqualExpected : RewriteRule :=
  { nestedUseEqualBase with
    left := .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Swap" [.fvar "x", .fvar "x"]])]
    right := .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Swap" [.fvar "x", .fvar "x"]])]
    bindings := some
      { dependencies := [("x", [.base "T"])]
        occurrences :=
          [ { name := "x", site := .left, path := [0, 0, 0, 1], arguments := [.bvar 0] }
          , { name := "x", site := .left, path := [0, 0, 0, 0], arguments := [.fvar "x"] } ] } }

/-- Positive control (equal-valued `x, x` beneath a binder on parsed `.module` source):
direct `(nestedF.comp nestedG).applyRewriteRule` equals successive `nestedF` then `nestedG`,
swapping the slot-0 occurrence (`arguments := [.bvar 0]`) to `[0, 0, 0, 1]` and the slot-1
occurrence (`arguments := [.fvar "x"]`) to `[0, 0, 0, 0]` (`[0, 0, 0, 1] ≠ [0, 0, 0, 0]`),
verifying both `occurrenceAt? = some "x"` and `occurrenceDepthAtSite? = some 1` on both routes! -/
theorem control5_equal_valued_under_binder :
    let direct := (nestedF.comp nestedG).applyRewriteRule nestedUseEqualRule
    let sequential := (nestedF.applyRewriteRule nestedUseEqualRule).bind fun (mid, ok1) =>
      if ok1 then nestedG.applyRewriteRule mid else .ok (mid, false)
    direct = sequential ∧
    ([0, 0, 0, 1] : List Nat) ≠ [0, 0, 0, 0] ∧
    direct = .ok (nestedUseEqualExpected, true) ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? nestedUseEqualExpected.left [0, 0, 0, 1] = some "x" ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? nestedUseEqualExpected.left [0, 0, 0, 0] = some "x" ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? nestedUseEqualExpected .left [0, 0, 0, 1] = some 1 ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? nestedUseEqualExpected .left [0, 0, 0, 0] = some 1 := by
  have hDir : (nestedF.comp nestedG).applyRewriteRule nestedUseEqualRule =
      .ok (nestedUseEqualExpected, true) :=
    except_eq_ok_of_toOption (by decide +kernel)
  have hSeq : ((nestedF.applyRewriteRule nestedUseEqualRule).bind fun (mid, ok1) =>
      if ok1 then nestedG.applyRewriteRule mid else .ok (mid, false)) =
      .ok (nestedUseEqualExpected, true) :=
    except_eq_ok_of_toOption (by decide +kernel)
  refine ⟨hDir.trans hSeq.symm, by decide, hDir, by decide, by decide, by decide, by decide⟩

/-- Parsed `UseDistinct` rewrite tracking ONLY the surviving slot 1 (`y` at `[0, 0, 1]`). -/
def nestedUseSlot1Rule : RewriteRule :=
  { nestedUseDistinctBase with
    bindings := some
      { dependencies := [("y", [.base "T"])]
        occurrences :=
          [{ name := "y", site := .left, path := [0, 0, 1], arguments := [.bvar 0] }] } }

def nestedUseDistinctDropExpected : RewriteRule :=
  { nestedUseDistinctBase with
    left := .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Box" [.fvar "y"]])]
    right := .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Box" [.fvar "y"]])]
    bindings := none }

def nestedUseSlot1DropExpected : RewriteRule :=
  { nestedUseDistinctBase with
    left := .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Box" [.fvar "y"]])]
    right := .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Box" [.fvar "y"]])]
    bindings := some
      { dependencies := [("y", [.base "T"])]
        occurrences := [{ name := "y", site := .left, path := [0, 0, 0, 0], arguments := [.bvar 0] }] } }

/-- Negative control (dropping slot 0 in `G_drop : Pair(x, y) ↦ Box(y)`):
- `(nestedF.comp nestedGDrop).childPath "A" 0 = none`, while slot 1 relocates to `some [0, 0]`;
- Direct `(nestedF.comp nestedGDrop).applyRewriteRule` refuses relocating the dropped slot-0
  occurrence (`(_, false)`, `bindings := none`), matching sequential `nestedF` then `nestedGDrop`;
- Meanwhile slot 1 (`y`) relocates cleanly to `[0, 0, 0, 0]` (occurrence `some "y"`, depth `some 1`)
  on both routes. -/
theorem control5_dropping_negative :
    (nestedF.comp nestedGDrop).childPath "A" 0 = none ∧
    (nestedF.comp nestedGDrop).childPath "A" 1 = some [0, 0] ∧
    (nestedF.comp nestedGDrop).applyRewriteRule nestedUseDistinctRule =
      ((nestedF.applyRewriteRule nestedUseDistinctRule).bind fun (mid, ok1) =>
        if ok1 then nestedGDrop.applyRewriteRule mid else .ok (mid, false)) ∧
    (nestedF.comp nestedGDrop).applyRewriteRule nestedUseDistinctRule =
      .ok (nestedUseDistinctDropExpected, false) ∧
    (nestedF.comp nestedGDrop).applyRewriteRule nestedUseSlot1Rule =
      ((nestedF.applyRewriteRule nestedUseSlot1Rule).bind fun (mid, ok1) =>
        if ok1 then nestedGDrop.applyRewriteRule mid else .ok (mid, false)) ∧
    (nestedF.comp nestedGDrop).applyRewriteRule nestedUseSlot1Rule =
      .ok (nestedUseSlot1DropExpected, true) ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? nestedUseSlot1DropExpected.left [0, 0, 0, 0] = some "y" ∧
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? nestedUseSlot1DropExpected .left [0, 0, 0, 0] = some 1 := by
  have hDropDir : (nestedF.comp nestedGDrop).applyRewriteRule nestedUseDistinctRule =
      .ok (nestedUseDistinctDropExpected, false) :=
    except_eq_ok_of_toOption (by decide +kernel)
  have hDropSeq : ((nestedF.applyRewriteRule nestedUseDistinctRule).bind fun (mid, ok1) =>
      if ok1 then nestedGDrop.applyRewriteRule mid else .ok (mid, false)) =
      .ok (nestedUseDistinctDropExpected, false) :=
    except_eq_ok_of_toOption (by decide +kernel)
  have hKeepDir : (nestedF.comp nestedGDrop).applyRewriteRule nestedUseSlot1Rule =
      .ok (nestedUseSlot1DropExpected, true) :=
    except_eq_ok_of_toOption (by decide +kernel)
  have hKeepSeq : ((nestedF.applyRewriteRule nestedUseSlot1Rule).bind fun (mid, ok1) =>
      if ok1 then nestedGDrop.applyRewriteRule mid else .ok (mid, false)) =
      .ok (nestedUseSlot1DropExpected, true) :=
    except_eq_ok_of_toOption (by decide +kernel)
  refine ⟨by decide +kernel, by decide +kernel, hDropDir.trans hDropSeq.symm, hDropDir,
    hKeepDir.trans hKeepSeq.symm, hKeepDir, by decide, by decide⟩

end Control5

#print axioms control1_pair_link_ok
#print axioms control1_pair_unary_refused
#print axioms control1_pair_formation_error
#print axioms control1_unrelated_box_arity_refused
#print axioms control1_bad_typing_refused
#print axioms control1_pack_par_ok
#print axioms control1_pack_noncomm_refused
#print axioms control2_binder_intro_no_capture
#print axioms control2_nested_binder_no_capture
#print axioms control2_captured_output_rejected
#print axioms control2_wrap_arity_refused
#print axioms control2_pair_under_binder_open
#print axioms control3_collapse_c_and_d_same
#print axioms control3_collapse_f_not_hit
#print axioms control3_sort_identification_noninjective
#print axioms control3_arity_refusal_under_quotient
#print axioms control4_comp_agrees_with_sequential
#print axioms control4_replace_then_export_ok
#print axioms control4_export_missing_refused
#print axioms control4_export_collision_refused
#print axioms control5_parsed_modules_elaborate
#print axioms control5_comp_childPath_nested
#print axioms control5_nestedF_childPathOnTemplate
#print axioms control5_nestedF_preservesCoreForms
#print axioms control5_comp_movePath_general
#print axioms control5_distinct_under_binder
#print axioms control5_equal_valued_under_binder
#print axioms control5_dropping_negative

end Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationControls
