module

public import Mettapedia.Languages.HOLLight.QDag
public import Mettapedia.Languages.OpenTheory.DerivedRulesConnectives
public import Mettapedia.Logic.TierZero.Certification.Systems.GSLTCalculus
public import Mettapedia.Logic.TierZero.Certification.Systems.HOLLight
public import Mettapedia.Logic.TierZero.Certification.Systems.HOLProofs
public import Mettapedia.Logic.TierZero.Certification.Criterion
public import Mettapedia.Logic.TierZero.Certification.Derived

/-!
# Faithful GSLT outsourcing to HOL Light and HOLR v2 (`HOLLight.QDag`)

Any validated GSLT calculus (`ValidatedCalculusLanguageDef`) and its proof
graphs can be outsourced to HOL Light and the HOLR v2 shared-bank machine
(`HOLLight.QDag`) as an independent external trusted computing base, with HOL
acting as a universal metalogic and **without classical HOL leakage**.

## Architecture

1. **Injective deep-data encoding of GSLT patterns and rule instances.**
   Every `Pattern` (including `.bvar`, `.fvar`, `.apply`, `.lambda`,
   `.multiLambda`, `.subst`, and `.collection` with binder display metadata and
   collection rests) and every `InferenceChecker.RuleInstance` encodes
   injectively into variable-free, type-variable-free OpenTheory/HOL Light
   terms over concrete atomic base types (`natTy`, `patTy`, `patListTy`,
   `instTy`), with computable left-inverse decoders (`decodePattern?`,
   `decodeRuleInstance?`). A GSLT judgment `pat` becomes the atomic Boolean
   application `GSLT_Derives (encodePattern pat) : bool`.
2. **Pure HOL Light Horn policy (`gsltPolicy`).**
   Each grounded rule application `RuleApplication definition ri premises concl`
   becomes a single hypothesis-free, variable-free Boolean axiom sequent
   `⊢ (encodeRuleInstance ri = encodeRuleInstance ri) = encodeHorn premises concl`,
   where implication is encoded purely via HOL Light primitive equality and
   lambda abstraction (`p = ((λg. g T = T) = (λg. g p = q))`) with zero
   auxiliary logical constants and zero auxiliary axioms. Because the rule
   instance is carried explicitly in the reflexive tag, `gsltPolicy definition`
   has a computable `DecidablePred` instance (`gsltPolicyB`) requiring no proof
   search.
3. **Conservative reflection without classical leakage.**
   An explicit standard extensional Henkin model (`gsltHenkinModel definition`)
   interprets `GSLT_Derives` as exact GSLT signature provability and validates
   every axiom of `gsltPolicy definition` as well as full classical HOL logic
   (including excluded middle `∀p. p ∨ ¬p`). Through `OpenTheory.derives_models`
   and `HOLLight.derives_shared`, even with all ten HOL Light primitive rules
   (and even if classical excluded middle is added as an extra axiom), HOL Light
   derives `⊢ GSLT_Derives (encodePattern pat)` if and only if the GSLT
   calculus derives `pat` (`hol_provable_iff_gslt_provable`,
   `classical_em_does_not_leak`).
4. **Direct HOLR v2 compilation with exact linear DAG-size preservation.**
   A single zero-axiom schematic modus-ponens lemma `thMP` (proved once from
   HOL Light's primitive rules) compiles any `InferenceChecker.Derivation` into
   a `HOLLight.QDag.Component (gsltPolicy definition)` and any chronological
   GSLT proof graph into a shared `ProofExecution.Receipt` graph and
   `Layout.Row` program of exact length `thMPReceipts.length + ∑ (3 + 5 * arity)`—
   linear in DAG nodes and arities with zero tree unrolling. Storage routing
   (`KEEP`/`TAKE`/`BORROW`, bank slot reuse via `Layout.Placement`) remains
   strictly independent of GSLT inference witnesses.
5. **Exact authority via `DeBruijn.through` and data-level `ReadBack`.**
   Provability reflects across `HOLLight.ProofSystem.checker`,
   `HOLLight.QDag.Authority.evaluate`, `HOLLight.QDag.Layout.run`,
   `HOLProofs.Obtained`, and `OpenTheory.PolicyPrimitiveRule`. On the structured
   Horn-cut export fragment, a computable `readBack` recovers the exact
   `InferenceChecker.Derivation` (`readBackDerivation_compileDerivation`).

## Structural mismatches flagged explicitly

* **Binders and local scope vs simply-typed HOL `Abs` and flat hypotheses.**
  GSLT patterns retain multi-sorted scoped binders (`.bvar`, `.lambda` with
  display names, `.multiLambda`, explicit `.subst`, collections) and local
  hypothesis structure; HOL Light has simply-typed single-variable `.abs`
  modulo alpha canonicalization and flat `Finset CanonicalTerm` hypotheses.
  Encoding patterns as deep first-order data in `patTy` preserves GSLT binder
  distinctions that HOL Light's alpha-canonical `Abs` would collapse
  (`encodePattern_preserves_binder_metadata`).
* **Non-classical / directed GSLT rules vs classical HOL `bool`.**
  A naive shallow embedding mapping GSLT judgments directly to HOL Booleans and
  connectives leaks classical laws (`¬¬P → P`) into non-classical calculi
  (`Controls.shallow_embedding_classical_leakage`), whereas the deep predicate
  `GSLT_Derives` blocks classical leakage unconditionally
  (`Controls.deep_vs_shallow_contrast`).
* **Axiom-provenance granularity vs sequent provability.**
  HOL Light's `Theorem` tracks the finite set of axiom sequents used in a
  derivation (`Theorem.axioms`). Two distinct GSLT derivations of one pattern
  yield HOL Light theorems with identical sequents but distinct axiom sets
  (`Controls.distinct_derivations_distinct_provenance`).
* **Non-unit translation cost.**
  One GSLT inference node of arity `k` does not map to one HOL Light step; it
  compiles to `3 + 5 * k` primitive HOL Light steps after the fixed `thMP`
  prelude (`compileGSLTDag_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.HOLLightExport

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight
open Mettapedia.Logic
open Mettapedia.Logic.TierZero.QDag
open Mettapedia.Logic.TierZero.Certification
open Mettapedia.TypeTheory

/-! ## Section 1: Injective encoding of GSLT patterns and rule instances -/

/-- Concrete nullary OpenTheory type operator in the `"GSLT"` namespace. -/
def gsltTypeOp (component : String) : TypeOp :=
  .mk ⟨["GSLT"], component⟩ .undefined

/-- Concrete nullary atomic OpenTheory type in the `"GSLT"` namespace. -/
def gsltAtomicRawTy (component : String) : Ty :=
  .op (gsltTypeOp component) []

/-- Concrete undefined OpenTheory constant with explicit namespace and component. -/
def gsltConst (ns : List String) (component : String) : Const :=
  .mk ⟨"GSLT" :: ns, component⟩ .undefined

/-- Atomic base type for encoded natural numbers (binder indices and arities). -/
def natTy : Ty := gsltAtomicRawTy "nat"

/-- Atomic base type for encoded GSLT `Pattern`s. -/
def patTy : Ty := gsltAtomicRawTy "pat"

/-- Atomic base type for encoded `List Pattern`s. -/
def patListTy : Ty := gsltAtomicRawTy "patList"

/-- Atomic base type for encoded `InferenceChecker.RuleInstance`s. -/
def instTy : Ty := gsltAtomicRawTy "inst"

theorem gsltAtomicRawTy_isAtomic (component : String) :
    (gsltAtomicRawTy component).IsAtomic := by
  refine ⟨rfl, ?_⟩
  simp [gsltAtomicRawTy, gsltTypeOp, Ty.isBool, TypeOp.bool, TypeOp.same, Name.global]

theorem natTy_isAtomic : natTy.IsAtomic := gsltAtomicRawTy_isAtomic "nat"
theorem patTy_isAtomic : patTy.IsAtomic := gsltAtomicRawTy_isAtomic "pat"
theorem patListTy_isAtomic : patListTy.IsAtomic := gsltAtomicRawTy_isAtomic "patList"
theorem instTy_isAtomic : instTy.IsAtomic := gsltAtomicRawTy_isAtomic "inst"

/-- Base atomic HOL type for `natTy`. -/
def natAtomicTy : AtomicTy := ⟨natTy, natTy_isAtomic⟩
/-- Base atomic HOL type for `patTy`. -/
def patAtomicTy : AtomicTy := ⟨patTy, patTy_isAtomic⟩
/-- Base atomic HOL type for `patListTy`. -/
def patListAtomicTy : AtomicTy := ⟨patListTy, patListTy_isAtomic⟩
/-- Base atomic HOL type for `instTy`. -/
def instAtomicTy : AtomicTy := ⟨instTy, instTy_isAtomic⟩

@[simp] theorem natTy_toHOL : natTy.toHOL = .base natAtomicTy :=
  Ty.toHOL_of_isAtomic natTy_isAtomic
@[simp] theorem patTy_toHOL : patTy.toHOL = .base patAtomicTy :=
  Ty.toHOL_of_isAtomic patTy_isAtomic
@[simp] theorem patListTy_toHOL : patListTy.toHOL = .base patListAtomicTy :=
  Ty.toHOL_of_isAtomic patListTy_isAtomic
@[simp] theorem instTy_toHOL : instTy.toHOL = .base instAtomicTy :=
  Ty.toHOL_of_isAtomic instTy_isAtomic

/-- Collection-type tag string. -/
def collTypeTag : CollType → String
  | .vec => "vec"
  | .hashBag => "hashBag"
  | .hashSet => "hashSet"

/-- Inverse of `collTypeTag`. -/
def decodeCollTypeTag? : String → Option CollType
  | "vec" => some .vec
  | "hashBag" => some .hashBag
  | "hashSet" => some .hashSet
  | _ => none

@[simp] theorem decodeCollTypeTag?_collTypeTag (ct : CollType) :
    decodeCollTypeTag? (collTypeTag ct) = some ct := by
  cases ct <;> rfl

/-- Constant encoding a natural number `n` via unary namespace tag length. -/
def natConst (n : Nat) : Const :=
  gsltConst ("nat" :: List.replicate n "S") ""

/-- Constant encoding `.bvar n`. -/
def bvarConst (n : Nat) : Const :=
  gsltConst ("bvar" :: List.replicate n "S") ""

/-- Constant encoding `.fvar x`. -/
def fvarConst (x : String) : Const :=
  gsltConst ["fvar"] x

/-- Constant encoding `.apply head`. -/
def applyConst (head : String) : Const :=
  gsltConst ["apply"] head

/-- Constant encoding `.lambda none`. -/
def lamNoneConst : Const :=
  gsltConst ["lamNone"] ""

/-- Constant encoding `.lambda (some name)`. -/
def lamSomeConst (name : String) : Const :=
  gsltConst ["lamSome"] name

/-- Constant encoding `.multiLambda _ names`. -/
def multiLamConst (names : List String) : Const :=
  gsltConst ("multiLam" :: names) ""

/-- Constant encoding `.subst`. -/
def substConst : Const :=
  gsltConst ["subst"] ""

/-- Constant encoding `.collection ct _ none`. -/
def collNoneConst (ct : CollType) : Const :=
  gsltConst ["collNone", collTypeTag ct] ""

/-- Constant encoding `.collection ct _ (some rest)`. -/
def collSomeConst (ct : CollType) (rest : String) : Const :=
  gsltConst ["collSome", collTypeTag ct] rest

/-- Constant encoding `[] : List Pattern`. -/
def patNilConst : Const :=
  gsltConst ["nil"] ""

/-- Constant encoding `List.cons : Pattern → List Pattern → List Pattern`. -/
def patConsConst : Const :=
  gsltConst ["cons"] ""

/-- Constant encoding `InferenceChecker.RuleInstance` head `id`. -/
def ruleInstConst (id : String) : Const :=
  gsltConst ["ruleInst"] id

/-- The uninterpreted unary derivability predicate `GSLT_Derives : patTy → bool`. -/
def derivesConst : Const :=
  gsltConst ["Derives"] ""

theorem gsltConst_ne_equality (ns : List String) (comp : String) :
    gsltConst ns comp ≠ Const.equality := by
  intro h
  have := congrArg (fun c : Const => match c with | .mk name _ => name.namespaceComponents) h
  simp [gsltConst, Const.equality, Name.global] at this

@[simp] theorem equalityOperand?_gsltConst (ns : List String) (comp : String) (ann : Ty) :
    equalityOperand? (gsltConst ns comp) ann = none := by
  cases h : equalityOperand? (gsltConst ns comp) ann with
  | none => rfl
  | some op =>
      exact absurd ((equalityOperand?_eq_some_iff _ _ _).mp h).1 (gsltConst_ne_equality ns comp)

/-! ### Source and canonical term builders -/

/-- Source-level primitive equality term `(= : ty → ty → bool) l r`. -/
def eqSource (ty : Ty) (l r : SourceTerm) : SourceTerm :=
  .app (.app (.const Const.equality (Ty.equality ty)) l) r

theorem eqSource_inferType {ty : Ty} {l r : SourceTerm}
    (hl : l.inferType = some ty) (hr : r.inferType = some ty) :
    (eqSource ty l r).inferType = some Ty.bool := by
  simp [eqSource, Ty.equality, hl, hr]

theorem eqSource_toDB (binders : List SourceVar) (ty : Ty) (l r : SourceTerm) :
    (eqSource ty l r).toDB binders =
      CanonicalTerm.equalityDB ty (l.toDB binders) (r.toDB binders) := by
  simp [eqSource, CanonicalTerm.equalityDB]

/-- Build a checked constant source term. -/
def mkConstChecked (c : Const) (ty : Ty) : CheckedSourceTerm :=
  ⟨.const c ty, ty, by simp⟩

/-- Build a checked application source term from checked function and argument. -/
def mkAppChecked (f a : CheckedSourceTerm) {dom cod : Ty}
    (hf : f.ty = .function dom cod) (ha : a.ty = dom) : CheckedSourceTerm :=
  ⟨.app f.source a.source, cod, by
    simp [f.checked, a.checked, hf, ha]⟩

/-- Build a checked primitive equality source term between equal-typed terms. -/
def mkEqChecked (l r : CheckedSourceTerm) (heq : l.ty = r.ty) : CheckedSourceTerm :=
  ⟨eqSource l.ty l.source r.source, Ty.bool,
    eqSource_inferType l.checked (heq ▸ r.checked)⟩

@[simp] theorem mkConstChecked_canonical_term (c : Const) (ty : Ty) :
    (mkConstChecked c ty).canonical.term = .const c ty := by
  simp [mkConstChecked, CheckedSourceTerm.canonical]

@[simp] theorem mkAppChecked_canonical_term (f a : CheckedSourceTerm) {dom cod : Ty}
    (hf : f.ty = .function dom cod) (ha : a.ty = dom) :
    (mkAppChecked f a hf ha).canonical.term = .app f.canonical.term a.canonical.term := by
  simp [mkAppChecked, CheckedSourceTerm.canonical]

@[simp] theorem mkEqChecked_canonical_term (l r : CheckedSourceTerm) (heq : l.ty = r.ty) :
    (mkEqChecked l r heq).canonical.term =
      CanonicalTerm.equalityDB l.ty l.canonical.term r.canonical.term := by
  simp [mkEqChecked, CheckedSourceTerm.canonical, eqSource_toDB]

@[simp] theorem mkEqChecked_canonical_ty (l r : CheckedSourceTerm) (heq : l.ty = r.ty) :
    (mkEqChecked l r heq).canonical.ty = Ty.bool := rfl

theorem mkEqChecked_canonical_eq (l r : CheckedSourceTerm) (heq : l.ty = r.ty) :
    (mkEqChecked l r heq).canonical =
      CanonicalTerm.equalityOfSameType l.canonical r.canonical heq := by
  apply CanonicalTerm.ext_term
  rw [mkEqChecked_canonical_term]
  rfl

/-! ### Encoding `Nat`, `Pattern`, `List Pattern`, `RuleInstance`, and judgments -/

/-- Source encoding of a natural number. -/
def encodeNatSource (n : Nat) : SourceTerm :=
  .const (natConst n) natTy

/-- Canonical `DBTerm` encoding of a natural number. -/
def encodeNatDB (n : Nat) : DBTerm :=
  .const (natConst n) natTy

theorem encodeNatSource_inferType (n : Nat) :
    (encodeNatSource n).inferType = some natTy := by
  simp [encodeNatSource]

theorem encodeNatSource_toDB (binders : List SourceVar) (n : Nat) :
    (encodeNatSource n).toDB binders = encodeNatDB n := by
  simp [encodeNatSource, encodeNatDB]

/-- Checked encoded natural number of type `natTy`. -/
def encodeNatChecked (n : Nat) : CheckedSourceTerm :=
  ⟨encodeNatSource n, natTy, encodeNatSource_inferType n⟩

/-- Canonical encoded natural number of type `natTy`. -/
def encodeNat (n : Nat) : CanonicalTerm :=
  ⟨encodeNatDB n, natTy, by simp [encodeNatDB]⟩

@[simp] theorem encodeNatChecked_canonical (n : Nat) :
    (encodeNatChecked n).canonical = encodeNat n := by
  apply CanonicalTerm.ext_term
  exact encodeNatSource_toDB [] n

mutual
/-- Source encoding of any `Pattern` (variable-free, of type `patTy`). -/
def encodePatternSource : Pattern → SourceTerm
  | .bvar n => .const (bvarConst n) patTy
  | .fvar x => .const (fvarConst x) patTy
  | .apply head args =>
      .app (.const (applyConst head) (.function patListTy patTy))
        (encodePatternListSource args)
  | .lambda none body =>
      .app (.const lamNoneConst (.function patTy patTy)) (encodePatternSource body)
  | .lambda (some name) body =>
      .app (.const (lamSomeConst name) (.function patTy patTy)) (encodePatternSource body)
  | .multiLambda arity names body =>
      .app (.app (.const (multiLamConst names) (.function natTy (.function patTy patTy)))
        (encodeNatSource arity)) (encodePatternSource body)
  | .subst body repl =>
      .app (.app (.const substConst (.function patTy (.function patTy patTy)))
        (encodePatternSource body)) (encodePatternSource repl)
  | .collection ct elems none =>
      .app (.const (collNoneConst ct) (.function patListTy patTy))
        (encodePatternListSource elems)
  | .collection ct elems (some rest) =>
      .app (.const (collSomeConst ct rest) (.function patListTy patTy))
        (encodePatternListSource elems)
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

/-- Source encoding of a `List Pattern` (variable-free, of type `patListTy`). -/
def encodePatternListSource : List Pattern → SourceTerm
  | [] => .const patNilConst patListTy
  | p :: ps =>
      .app (.app (.const patConsConst (.function patTy (.function patListTy patListTy)))
        (encodePatternSource p)) (encodePatternListSource ps)
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

mutual
/-- Canonical `DBTerm` encoding of any `Pattern` (of type `patTy`). -/
def encodePatternDB : Pattern → DBTerm
  | .bvar n => .const (bvarConst n) patTy
  | .fvar x => .const (fvarConst x) patTy
  | .apply head args =>
      .app (.const (applyConst head) (.function patListTy patTy))
        (encodePatternListDB args)
  | .lambda none body =>
      .app (.const lamNoneConst (.function patTy patTy)) (encodePatternDB body)
  | .lambda (some name) body =>
      .app (.const (lamSomeConst name) (.function patTy patTy)) (encodePatternDB body)
  | .multiLambda arity names body =>
      .app (.app (.const (multiLamConst names) (.function natTy (.function patTy patTy)))
        (encodeNatDB arity)) (encodePatternDB body)
  | .subst body repl =>
      .app (.app (.const substConst (.function patTy (.function patTy patTy)))
        (encodePatternDB body)) (encodePatternDB repl)
  | .collection ct elems none =>
      .app (.const (collNoneConst ct) (.function patListTy patTy))
        (encodePatternListDB elems)
  | .collection ct elems (some rest) =>
      .app (.const (collSomeConst ct rest) (.function patListTy patTy))
        (encodePatternListDB elems)
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

/-- Canonical `DBTerm` encoding of a `List Pattern` (of type `patListTy`). -/
def encodePatternListDB : List Pattern → DBTerm
  | [] => .const patNilConst patListTy
  | p :: ps =>
      .app (.app (.const patConsConst (.function patTy (.function patListTy patListTy)))
        (encodePatternDB p)) (encodePatternListDB ps)
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

mutual
theorem encodePatternSource_toDB (binders : List SourceVar) :
    ∀ p : Pattern, (encodePatternSource p).toDB binders = encodePatternDB p
  | .bvar _ => by simp [encodePatternSource, encodePatternDB]
  | .fvar _ => by simp [encodePatternSource, encodePatternDB]
  | .apply head args => by
      simp [encodePatternSource, encodePatternDB, encodePatternListSource_toDB binders args]
  | .lambda none body => by
      simp [encodePatternSource, encodePatternDB, encodePatternSource_toDB binders body]
  | .lambda (some name) body => by
      simp [encodePatternSource, encodePatternDB, encodePatternSource_toDB binders body]
  | .multiLambda arity names body => by
      simp [encodePatternSource, encodePatternDB, encodeNatSource_toDB,
        encodePatternSource_toDB binders body]
  | .subst body repl => by
      simp [encodePatternSource, encodePatternDB, encodePatternSource_toDB binders body,
        encodePatternSource_toDB binders repl]
  | .collection ct elems none => by
      simp [encodePatternSource, encodePatternDB, encodePatternListSource_toDB binders elems]
  | .collection ct elems (some rest) => by
      simp [encodePatternSource, encodePatternDB, encodePatternListSource_toDB binders elems]
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

theorem encodePatternListSource_toDB (binders : List SourceVar) :
    ∀ ps : List Pattern, (encodePatternListSource ps).toDB binders = encodePatternListDB ps
  | [] => by simp [encodePatternListSource, encodePatternListDB]
  | p :: ps => by
      simp [encodePatternListSource, encodePatternListDB, encodePatternSource_toDB binders p,
        encodePatternListSource_toDB binders ps]
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

mutual
theorem encodePatternSource_inferType :
    ∀ p : Pattern, (encodePatternSource p).inferType = some patTy
  | .bvar _ => by simp [encodePatternSource]
  | .fvar _ => by simp [encodePatternSource]
  | .apply head args => by
      simp [encodePatternSource, encodePatternListSource_inferType args]
  | .lambda none body => by
      simp [encodePatternSource, encodePatternSource_inferType body]
  | .lambda (some name) body => by
      simp [encodePatternSource, encodePatternSource_inferType body]
  | .multiLambda arity names body => by
      simp [encodePatternSource, encodeNatSource_inferType, encodePatternSource_inferType body]
  | .subst body repl => by
      simp [encodePatternSource, encodePatternSource_inferType body,
        encodePatternSource_inferType repl]
  | .collection ct elems none => by
      simp [encodePatternSource, encodePatternListSource_inferType elems]
  | .collection ct elems (some rest) => by
      simp [encodePatternSource, encodePatternListSource_inferType elems]
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

theorem encodePatternListSource_inferType :
    ∀ ps : List Pattern, (encodePatternListSource ps).inferType = some patListTy
  | [] => by simp [encodePatternListSource]
  | p :: ps => by
      simp [encodePatternListSource, encodePatternSource_inferType p,
        encodePatternListSource_inferType ps]
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

theorem encodePatternDB_inferType (p : Pattern) :
    (encodePatternDB p).inferType [] = some patTy := by
  rw [← encodePatternSource_toDB [] p]
  simpa using (DBTerm.inferType_toDB [] (encodePatternSource p)).trans
    (encodePatternSource_inferType p)

theorem encodePatternListDB_inferType (ps : List Pattern) :
    (encodePatternListDB ps).inferType [] = some patListTy := by
  rw [← encodePatternListSource_toDB [] ps]
  simpa using (DBTerm.inferType_toDB [] (encodePatternListSource ps)).trans
    (encodePatternListSource_inferType ps)

/-- Checked encoded `Pattern` of type `patTy`. -/
def encodePatternChecked (p : Pattern) : CheckedSourceTerm :=
  ⟨encodePatternSource p, patTy, encodePatternSource_inferType p⟩

/-- Canonical encoded `Pattern` of type `patTy`. -/
def encodePattern (p : Pattern) : CanonicalTerm :=
  ⟨encodePatternDB p, patTy, encodePatternDB_inferType p⟩

@[simp] theorem encodePatternChecked_canonical (p : Pattern) :
    (encodePatternChecked p).canonical = encodePattern p := by
  apply CanonicalTerm.ext_term
  exact encodePatternSource_toDB [] p

/-- Checked encoded `List Pattern` of type `patListTy`. -/
def encodePatternListChecked (ps : List Pattern) : CheckedSourceTerm :=
  ⟨encodePatternListSource ps, patListTy, encodePatternListSource_inferType ps⟩

/-- Canonical encoded `List Pattern` of type `patListTy`. -/
def encodePatternList (ps : List Pattern) : CanonicalTerm :=
  ⟨encodePatternListDB ps, patListTy, encodePatternListDB_inferType ps⟩

@[simp] theorem encodePatternListChecked_canonical (ps : List Pattern) :
    (encodePatternListChecked ps).canonical = encodePatternList ps := by
  apply CanonicalTerm.ext_term
  exact encodePatternListSource_toDB [] ps

/-- Source encoding of `InferenceChecker.RuleInstance`. -/
def encodeRuleInstanceSource (ri : InferenceChecker.RuleInstance) : SourceTerm :=
  .app (.const (ruleInstConst ri.ruleId.value) (.function patListTy instTy))
    (encodePatternListSource ri.arguments)

/-- Canonical `DBTerm` encoding of `InferenceChecker.RuleInstance`. -/
def encodeRuleInstanceDB (ri : InferenceChecker.RuleInstance) : DBTerm :=
  .app (.const (ruleInstConst ri.ruleId.value) (.function patListTy instTy))
    (encodePatternListDB ri.arguments)

theorem encodeRuleInstanceSource_toDB (binders : List SourceVar)
    (ri : InferenceChecker.RuleInstance) :
    (encodeRuleInstanceSource ri).toDB binders = encodeRuleInstanceDB ri := by
  simp [encodeRuleInstanceSource, encodeRuleInstanceDB, encodePatternListSource_toDB]

theorem encodeRuleInstanceSource_inferType (ri : InferenceChecker.RuleInstance) :
    (encodeRuleInstanceSource ri).inferType = some instTy := by
  simp [encodeRuleInstanceSource, encodePatternListSource_inferType]

theorem encodeRuleInstanceDB_inferType (ri : InferenceChecker.RuleInstance) :
    (encodeRuleInstanceDB ri).inferType [] = some instTy := by
  rw [← encodeRuleInstanceSource_toDB [] ri]
  simpa using (DBTerm.inferType_toDB [] (encodeRuleInstanceSource ri)).trans
    (encodeRuleInstanceSource_inferType ri)

/-- Checked encoded `RuleInstance` of type `instTy`. -/
def encodeRuleInstanceChecked (ri : InferenceChecker.RuleInstance) : CheckedSourceTerm :=
  ⟨encodeRuleInstanceSource ri, instTy, encodeRuleInstanceSource_inferType ri⟩

/-- Canonical encoded `RuleInstance` of type `instTy`. -/
def encodeRuleInstance (ri : InferenceChecker.RuleInstance) : CanonicalTerm :=
  ⟨encodeRuleInstanceDB ri, instTy, encodeRuleInstanceDB_inferType ri⟩

@[simp] theorem encodeRuleInstanceChecked_canonical (ri : InferenceChecker.RuleInstance) :
    (encodeRuleInstanceChecked ri).canonical = encodeRuleInstance ri := by
  apply CanonicalTerm.ext_term
  exact encodeRuleInstanceSource_toDB [] ri

/-- Source encoding of a GSLT judgment `GSLT_Derives (encodePattern pat)`. -/
def encodeJudgmentSource (pat : Pattern) : SourceTerm :=
  .app (.const derivesConst (.function patTy Ty.bool)) (encodePatternSource pat)

/-- Canonical `DBTerm` encoding of a GSLT judgment. -/
def encodeJudgmentDB (pat : Pattern) : DBTerm :=
  .app (.const derivesConst (.function patTy Ty.bool)) (encodePatternDB pat)

theorem encodeJudgmentSource_toDB (binders : List SourceVar) (pat : Pattern) :
    (encodeJudgmentSource pat).toDB binders = encodeJudgmentDB pat := by
  simp [encodeJudgmentSource, encodeJudgmentDB, encodePatternSource_toDB]

theorem encodeJudgmentSource_inferType (pat : Pattern) :
    (encodeJudgmentSource pat).inferType = some Ty.bool := by
  simp [encodeJudgmentSource, encodePatternSource_inferType]

theorem encodeJudgmentDB_inferType (pat : Pattern) :
    (encodeJudgmentDB pat).inferType [] = some Ty.bool := by
  rw [← encodeJudgmentSource_toDB [] pat]
  simpa using (DBTerm.inferType_toDB [] (encodeJudgmentSource pat)).trans
    (encodeJudgmentSource_inferType pat)

/-- Checked encoded Boolean judgment `GSLT_Derives (encodePattern pat)`. -/
def encodeJudgmentChecked (pat : Pattern) : CheckedSourceTerm :=
  ⟨encodeJudgmentSource pat, Ty.bool, encodeJudgmentSource_inferType pat⟩

/-- Canonical encoded Boolean judgment `GSLT_Derives (encodePattern pat)`. -/
def encodeJudgment (pat : Pattern) : CanonicalTerm :=
  ⟨encodeJudgmentDB pat, Ty.bool, encodeJudgmentDB_inferType pat⟩

@[simp] theorem encodeJudgmentChecked_canonical (pat : Pattern) :
    (encodeJudgmentChecked pat).canonical = encodeJudgment pat := by
  apply CanonicalTerm.ext_term
  exact encodeJudgmentSource_toDB [] pat

/-- The hypothesis-free HOL Light sequent `⊢ GSLT_Derives (encodePattern pat)`. -/
def encodeSequent (pat : Pattern) : Sequent :=
  ⟨∅, encodeJudgment pat⟩

@[simp] theorem encodePattern_ty (p : Pattern) : (encodePattern p).ty = patTy := rfl
@[simp] theorem encodePatternList_ty (ps : List Pattern) : (encodePatternList ps).ty = patListTy := rfl
@[simp] theorem encodeRuleInstance_ty (ri : InferenceChecker.RuleInstance) :
    (encodeRuleInstance ri).ty = instTy := rfl
@[simp] theorem encodeJudgment_ty (pat : Pattern) : (encodeJudgment pat).ty = Ty.bool := rfl
theorem encodeJudgment_isBool (pat : Pattern) : (encodeJudgment pat).IsBool := rfl
theorem encodeSequent_isBool (pat : Pattern) : (encodeSequent pat).IsBool :=
  ⟨rfl, by simp [encodeSequent]⟩

/-! ### Computable left-inverse decoders and exact injectivity -/

/-- Decode a natural number from an encoded `DBTerm`. -/
def decodeNat? : DBTerm → Option Nat
  | .const (.mk ⟨"GSLT" :: "nat" :: rest, ""⟩ .undefined) ty =>
      if rest.all (· == "S") && Ty.same ty natTy then some rest.length else none
  | _ => none

theorem decodeNat?_encodeNatDB (n : Nat) : decodeNat? (encodeNatDB n) = some n := by
  have hall : (List.replicate n "S").all (· == "S") = true := by simp
  simp [encodeNatDB, natConst, gsltConst, decodeNat?, hall]

mutual
/-- Decode a `Pattern` from an encoded `DBTerm`. -/
def decodePattern? : DBTerm → Option Pattern
  | .const (.mk ⟨"GSLT" :: "bvar" :: rest, ""⟩ .undefined) ty =>
      if rest.all (· == "S") && Ty.same ty patTy then some (.bvar rest.length) else none
  | .const (.mk ⟨["GSLT", "fvar"], x⟩ .undefined) ty =>
      if Ty.same ty patTy then some (.fvar x) else none
  | .app (.const (.mk ⟨["GSLT", "apply"], head⟩ .undefined) ty) argsDB =>
      if Ty.same ty (.function patListTy patTy) then
        (decodePatternList? argsDB).map (.apply head)
      else none
  | .app (.const (.mk ⟨["GSLT", "lamNone"], ""⟩ .undefined) ty) bodyDB =>
      if Ty.same ty (.function patTy patTy) then
        (decodePattern? bodyDB).map (.lambda none)
      else none
  | .app (.const (.mk ⟨["GSLT", "lamSome"], name⟩ .undefined) ty) bodyDB =>
      if Ty.same ty (.function patTy patTy) then
        (decodePattern? bodyDB).map (.lambda (some name))
      else none
  | .app (.app (.const (.mk ⟨"GSLT" :: "multiLam" :: names, ""⟩ .undefined) ty) arDB) bodyDB =>
      if Ty.same ty (.function natTy (.function patTy patTy)) then do
        let ar ← decodeNat? arDB
        let body ← decodePattern? bodyDB
        pure (.multiLambda ar names body)
      else none
  | .app (.app (.const (.mk ⟨["GSLT", "subst"], ""⟩ .undefined) ty) bodyDB) replDB =>
      if Ty.same ty (.function patTy (.function patTy patTy)) then do
        let body ← decodePattern? bodyDB
        let repl ← decodePattern? replDB
        pure (.subst body repl)
      else none
  | .app (.const (.mk ⟨["GSLT", "collNone", ctStr], ""⟩ .undefined) ty) elemsDB =>
      if Ty.same ty (.function patListTy patTy) then do
        let ct ← decodeCollTypeTag? ctStr
        let elems ← decodePatternList? elemsDB
        pure (.collection ct elems none)
      else none
  | .app (.const (.mk ⟨["GSLT", "collSome", ctStr], rest⟩ .undefined) ty) elemsDB =>
      if Ty.same ty (.function patListTy patTy) then do
        let ct ← decodeCollTypeTag? ctStr
        let elems ← decodePatternList? elemsDB
        pure (.collection ct elems (some rest))
      else none
  | _ => none
termination_by t => sizeOf t

/-- Decode a `List Pattern` from an encoded `DBTerm`. -/
def decodePatternList? : DBTerm → Option (List Pattern)
  | .const (.mk ⟨["GSLT", "nil"], ""⟩ .undefined) ty =>
      if Ty.same ty patListTy then some [] else none
  | .app (.app (.const (.mk ⟨["GSLT", "cons"], ""⟩ .undefined) ty) headDB) tailDB =>
      if Ty.same ty (.function patTy (.function patListTy patListTy)) then do
        let h ← decodePattern? headDB
        let t ← decodePatternList? tailDB
        pure (h :: t)
      else none
  | _ => none
termination_by t => sizeOf t
end

mutual
theorem decodePattern?_encodePatternDB :
    ∀ p : Pattern, decodePattern? (encodePatternDB p) = some p
  | .bvar n => by
      have hall : (List.replicate n "S").all (· == "S") = true := by simp
      simp [encodePatternDB, bvarConst, gsltConst, decodePattern?, hall]
  | .fvar x => by
      simp [encodePatternDB, fvarConst, gsltConst, decodePattern?]
  | .apply head args => by
      simp [encodePatternDB, applyConst, gsltConst, decodePattern?,
        decodePatternList?_encodePatternListDB args]
  | .lambda none body => by
      simp [encodePatternDB, lamNoneConst, gsltConst, decodePattern?,
        decodePattern?_encodePatternDB body]
  | .lambda (some name) body => by
      simp [encodePatternDB, lamSomeConst, gsltConst, decodePattern?,
        decodePattern?_encodePatternDB body]
  | .multiLambda arity names body => by
      simp [encodePatternDB, multiLamConst, gsltConst, decodePattern?,
        decodeNat?_encodeNatDB arity, decodePattern?_encodePatternDB body]
  | .subst body repl => by
      simp [encodePatternDB, substConst, gsltConst, decodePattern?,
        decodePattern?_encodePatternDB body, decodePattern?_encodePatternDB repl]
  | .collection ct elems none => by
      simp [encodePatternDB, collNoneConst, gsltConst, decodePattern?,
        decodePatternList?_encodePatternListDB elems]
  | .collection ct elems (some rest) => by
      simp [encodePatternDB, collSomeConst, gsltConst, decodePattern?,
        decodePatternList?_encodePatternListDB elems]
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

theorem decodePatternList?_encodePatternListDB :
    ∀ ps : List Pattern, decodePatternList? (encodePatternListDB ps) = some ps
  | [] => by
      simp [encodePatternListDB, patNilConst, gsltConst, decodePatternList?]
  | p :: ps => by
      simp [encodePatternListDB, patConsConst, gsltConst, decodePatternList?,
        decodePattern?_encodePatternDB p, decodePatternList?_encodePatternListDB ps]
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

/-- Decode an `InferenceChecker.RuleInstance` from an encoded `DBTerm`. -/
def decodeRuleInstance? : DBTerm → Option InferenceChecker.RuleInstance
  | .app (.const (.mk ⟨["GSLT", "ruleInst"], id⟩ .undefined) ty) argsDB =>
      if Ty.same ty (.function patListTy instTy) then
        (decodePatternList? argsDB).map fun args => ⟨⟨id⟩, args⟩
      else none
  | _ => none

theorem decodeRuleInstance?_encodeRuleInstance (ri : InferenceChecker.RuleInstance) :
    decodeRuleInstance? (encodeRuleInstance ri).term = some ri := by
  rcases ri with ⟨⟨id⟩, args⟩
  simp [encodeRuleInstance, encodeRuleInstanceDB, ruleInstConst, gsltConst, decodeRuleInstance?,
    decodePatternList?_encodePatternListDB args]

/-- Decode a GSLT `Pattern` from an encoded judgment `GSLT_Derives (encodePattern pat)`. -/
def decodeJudgment? : DBTerm → Option Pattern
  | .app (.const (.mk ⟨["GSLT", "Derives"], ""⟩ .undefined) ty) patDB =>
      if Ty.same ty (.function patTy Ty.bool) then decodePattern? patDB else none
  | _ => none

theorem decodeJudgment?_encodeJudgment (pat : Pattern) :
    decodeJudgment? (encodeJudgment pat).term = some pat := by
  simp [encodeJudgment, encodeJudgmentDB, derivesConst, gsltConst, decodeJudgment?,
    decodePattern?_encodePatternDB pat]

/-- Pattern encoding is injective on all `Pattern`s (including binders and collections). -/
theorem encodePattern_injective : Function.Injective encodePattern := by
  intro p₁ p₂ h
  have hdec := congrArg (fun t : CanonicalTerm => decodePattern? t.term) h
  change decodePattern? (encodePatternDB p₁) = decodePattern? (encodePatternDB p₂) at hdec
  rw [decodePattern?_encodePatternDB, decodePattern?_encodePatternDB] at hdec
  exact Option.some.inj hdec

/-- Pattern-list encoding is injective. -/
theorem encodePatternList_injective : Function.Injective encodePatternList := by
  intro ps₁ ps₂ h
  have hdec := congrArg (fun t : CanonicalTerm => decodePatternList? t.term) h
  change decodePatternList? (encodePatternListDB ps₁) =
    decodePatternList? (encodePatternListDB ps₂) at hdec
  rw [decodePatternList?_encodePatternListDB, decodePatternList?_encodePatternListDB] at hdec
  exact Option.some.inj hdec

/-- Rule-instance encoding is injective. -/
theorem encodeRuleInstance_injective : Function.Injective encodeRuleInstance := by
  intro ri₁ ri₂ h
  have hdec := congrArg (fun t : CanonicalTerm => decodeRuleInstance? t.term) h
  rw [decodeRuleInstance?_encodeRuleInstance, decodeRuleInstance?_encodeRuleInstance] at hdec
  exact Option.some.inj hdec

/-- Judgment encoding `pat ↦ GSLT_Derives (encodePattern pat)` is injective. -/
theorem encodeJudgment_injective : Function.Injective encodeJudgment := by
  intro p₁ p₂ h
  have hdec := congrArg (fun t : CanonicalTerm => decodeJudgment? t.term) h
  rw [decodeJudgment?_encodeJudgment, decodeJudgment?_encodeJudgment] at hdec
  exact Option.some.inj hdec

/-- Sequent encoding `pat ↦ (∅ ⊢ GSLT_Derives (encodePattern pat))` is injective. -/
theorem encodeSequent_injective : Function.Injective encodeSequent := by
  intro p₁ p₂ h
  exact encodeJudgment_injective (congrArg Sequent.concl h)

/-- Binder structural mismatch: unlike HOL Light's alpha-canonical `.abs` (which
identifies `λx. x` and `λy. y`), `encodePattern` retains GSLT binder display
metadata as distinct deep terms in `patTy`. -/
theorem encodePattern_preserves_binder_metadata :
    encodePattern (.lambda none (.bvar 0)) ≠ encodePattern (.lambda (some "x") (.bvar 0)) := by
  intro h
  cases encodePattern_injective h

/-- `encodePattern` distinguishes multi-binders, explicit substitutions, and collections. -/
theorem encodePattern_preserves_scoped_forms :
    encodePattern (.multiLambda 2 ["x", "y"] (.bvar 0)) ≠
      encodePattern (.lambda (some "x") (.lambda (some "y") (.bvar 0))) ∧
    encodePattern (.subst (.bvar 0) (.fvar "a")) ≠ encodePattern (.fvar "a") ∧
    encodePattern (.collection .vec [] none) ≠ encodePattern (.collection .hashBag [] none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases encodePattern_injective h
  · cases encodePattern_injective h
  · cases encodePattern_injective h

/-! ## Section 2: Pure HOL Light implication, Horn axioms, and computable `gsltPolicy` -/

/-- Source variable `g : bool → bool`. -/
def gVar : SourceVar := ⟨.global "g", .function Ty.bool Ty.bool⟩

/-- Source variable `x : bool`. -/
def xVar : SourceVar := ⟨.global "x", Ty.bool⟩

/-- Source variable `a : bool`. -/
def aVar : SourceVar := ⟨.global "a", Ty.bool⟩

/-- Source variable `b : bool`. -/
def bVar : SourceVar := ⟨.global "b", Ty.bool⟩

/-- The type `(bool → bool) → bool`. -/
def boolEndoPredTy : Ty := .function (.function Ty.bool Ty.bool) Ty.bool

/-- Source Boolean identity `λp : bool. p`. -/
def idBoolSource : SourceTerm :=
  .abs (.global "p") Ty.bool (.var (.global "p") Ty.bool)

theorem idBoolSource_inferType : idBoolSource.inferType = some (.function Ty.bool Ty.bool) := by
  simp [idBoolSource]

theorem idBoolSource_toDB (binders : List SourceVar) :
    idBoolSource.toDB binders = PrimitiveSentences.identityBool := by
  simp [idBoolSource, PrimitiveSentences.identityBool, boundIndex, sourceVarSame]

/-- Checked Boolean identity `λp : bool. p`. -/
def idBoolChecked : CheckedSourceTerm :=
  ⟨idBoolSource, .function Ty.bool Ty.bool, idBoolSource_inferType⟩

/-- Source HOL Light truth `T := ((λp:bool. p) = (λp:bool. p))`. -/
def truthSource : SourceTerm :=
  eqSource (.function Ty.bool Ty.bool) idBoolSource idBoolSource

theorem truthSource_inferType : truthSource.inferType = some Ty.bool :=
  eqSource_inferType idBoolSource_inferType idBoolSource_inferType

theorem truthSource_toDB (binders : List SourceVar) :
    truthSource.toDB binders = PrimitiveSentences.truthDB := by
  simp [truthSource, eqSource_toDB, idBoolSource_toDB, PrimitiveSentences.truthDB]

/-- Checked HOL Light truth `T`. -/
def truthChecked : CheckedSourceTerm :=
  ⟨truthSource, Ty.bool, truthSource_inferType⟩

/-- Canonical HOL Light truth `T`. -/
def truthCanonical : CanonicalTerm := truthChecked.canonical

@[simp] theorem truthCanonical_term : truthCanonical.term = PrimitiveSentences.truthDB :=
  truthSource_toDB []

/-- Source constant-true unary function `λx : bool. T`. -/
def constTSource : SourceTerm :=
  .abs xVar.name xVar.ty truthSource

theorem constTSource_inferType : constTSource.inferType = some (.function Ty.bool Ty.bool) := by
  simp [constTSource, xVar, truthSource_inferType]

/-- Checked `constT := λx : bool. T`. -/
def constTChecked : CheckedSourceTerm :=
  ⟨constTSource, .function Ty.bool Ty.bool, constTSource_inferType⟩

/-- Canonical `constT := λx : bool. T`. -/
def constTCanonical : CanonicalTerm := constTChecked.canonical

/-- Source `λg : bool → bool. g T = T`. -/
def lhsImpFnSource : SourceTerm :=
  .abs gVar.name gVar.ty
    (eqSource Ty.bool (.app (.var gVar.name gVar.ty) truthSource) truthSource)

/-- Canonical `λg : bool → bool. g T = T`. -/
def lhsImpFnDB : DBTerm :=
  .abs (.function Ty.bool Ty.bool)
    (CanonicalTerm.equalityDB Ty.bool (.app (.bound 0) PrimitiveSentences.truthDB)
      PrimitiveSentences.truthDB)

theorem lhsImpFnSource_inferType : lhsImpFnSource.inferType = some boolEndoPredTy := by
  simp [lhsImpFnSource, gVar, boolEndoPredTy, eqSource, Ty.equality, truthSource_inferType]

theorem lhsImpFnSource_toDB (binders : List SourceVar) :
    lhsImpFnSource.toDB binders = lhsImpFnDB := by
  simp [lhsImpFnSource, lhsImpFnDB, eqSource_toDB, truthSource_toDB, gVar, boundIndex,
    sourceVarSame]

/-- Source `λg : bool → bool. g p = q`. -/
def rhsImpFnSource (p q : SourceTerm) : SourceTerm :=
  .abs gVar.name gVar.ty (eqSource Ty.bool (.app (.var gVar.name gVar.ty) p) q)

/-- Canonical `λg : bool → bool. g p = q` for closed Boolean terms `p`, `q`. -/
def rhsImpFnDB (p q : DBTerm) : DBTerm :=
  .abs (.function Ty.bool Ty.bool)
    (CanonicalTerm.equalityDB Ty.bool (.app (.bound 0) p) q)

theorem rhsImpFnSource_inferType {p q : SourceTerm}
    (hp : p.inferType = some Ty.bool) (hq : q.inferType = some Ty.bool) :
    (rhsImpFnSource p q).inferType = some boolEndoPredTy := by
  simp [rhsImpFnSource, gVar, boolEndoPredTy, eqSource, Ty.equality, hp, hq]

/-- Source pure HOL Light implication:
`imp(p, q) := (p = ((λg : bool → bool. g T = T) = (λg : bool → bool. g p = q)))`. -/
def impSource (p q : SourceTerm) : SourceTerm :=
  eqSource Ty.bool p (eqSource boolEndoPredTy lhsImpFnSource (rhsImpFnSource p q))

/-- Canonical `p = ((λg. g T = T) = (λg. g p = q))`. -/
def impDB' (p q : DBTerm) : DBTerm :=
  CanonicalTerm.equalityDB Ty.bool p
    (CanonicalTerm.equalityDB boolEndoPredTy lhsImpFnDB (rhsImpFnDB p q))

theorem impSource_inferType {p q : SourceTerm}
    (hp : p.inferType = some Ty.bool) (hq : q.inferType = some Ty.bool) :
    (impSource p q).inferType = some Ty.bool :=
  eqSource_inferType hp
    (eqSource_inferType lhsImpFnSource_inferType (rhsImpFnSource_inferType hp hq))

/-- Source encoding of a Horn clause `[p₁, ..., pₙ] ⊢ conclusion`. -/
def encodeHornSource : List Pattern → Pattern → SourceTerm
  | [], conclusion => encodeJudgmentSource conclusion
  | p :: ps, conclusion => impSource (encodeJudgmentSource p) (encodeHornSource ps conclusion)

/-- Canonical `DBTerm` encoding of a Horn clause `[p₁, ..., pₙ] ⊢ conclusion`. -/
def encodeHornDB : List Pattern → Pattern → DBTerm
  | [], conclusion => encodeJudgmentDB conclusion
  | p :: ps, conclusion => impDB' (encodeJudgmentDB p) (encodeHornDB ps conclusion)

theorem encodeHornSource_inferType :
    ∀ (ps : List Pattern) (c : Pattern), (encodeHornSource ps c).inferType = some Ty.bool
  | [], c => encodeJudgmentSource_inferType c
  | p :: ps, c =>
      impSource_inferType (encodeJudgmentSource_inferType p) (encodeHornSource_inferType ps c)

theorem encodeHornSource_toDB :
    ∀ (binders : List SourceVar) (ps : List Pattern) (c : Pattern),
      (encodeHornSource ps c).toDB binders = encodeHornDB ps c
  | binders, [], c => encodeJudgmentSource_toDB binders c
  | binders, p :: ps, c => by
      simp [encodeHornSource, encodeHornDB, impSource, impDB', eqSource_toDB,
        lhsImpFnSource_toDB, rhsImpFnSource, rhsImpFnDB, gVar, boundIndex, sourceVarSame,
        encodeJudgmentSource_toDB, encodeHornSource_toDB _ ps c]

theorem encodeHornDB_inferType (ps : List Pattern) (c : Pattern) :
    (encodeHornDB ps c).inferType [] = some Ty.bool := by
  rw [← encodeHornSource_toDB [] ps c]
  simpa using (DBTerm.inferType_toDB [] (encodeHornSource ps c)).trans
    (encodeHornSource_inferType ps c)

/-- Checked encoded Horn clause `encodeHorn ps c` of type `Ty.bool`. -/
def encodeHornChecked (premises : List Pattern) (conclusion : Pattern) : CheckedSourceTerm :=
  ⟨encodeHornSource premises conclusion, Ty.bool, encodeHornSource_inferType premises conclusion⟩

/-- Canonical encoded Horn clause `encodeHorn ps c` of type `Ty.bool`. -/
def encodeHorn (premises : List Pattern) (conclusion : Pattern) : CanonicalTerm :=
  ⟨encodeHornDB premises conclusion, Ty.bool, encodeHornDB_inferType premises conclusion⟩

@[simp] theorem encodeHornChecked_canonical (premises : List Pattern) (conclusion : Pattern) :
    (encodeHornChecked premises conclusion).canonical = encodeHorn premises conclusion := by
  apply CanonicalTerm.ext_term
  exact encodeHornSource_toDB [] premises conclusion

@[simp] theorem encodeHorn_ty (premises : List Pattern) (conclusion : Pattern) :
    (encodeHorn premises conclusion).ty = Ty.bool := rfl

@[simp] theorem encodeHorn_nil (conclusion : Pattern) :
    encodeHorn [] conclusion = encodeJudgment conclusion := rfl

theorem encodeHorn_cons_term (p : Pattern) (ps : List Pattern) (c : Pattern) :
    (encodeHorn (p :: ps) c).term = impDB' (encodeJudgment p).term (encodeHorn ps c).term := rfl

/-- Reflexive witness equation `encodeRuleInstance ri = encodeRuleInstance ri`. -/
def ruleTagChecked (ri : InferenceChecker.RuleInstance) : CheckedSourceTerm :=
  mkEqChecked (encodeRuleInstanceChecked ri) (encodeRuleInstanceChecked ri) rfl

/-- Canonical reflexive tag `encodeRuleInstance ri = encodeRuleInstance ri`. -/
def ruleTag (ri : InferenceChecker.RuleInstance) : CanonicalTerm :=
  CanonicalTerm.equalityOfSameType (encodeRuleInstance ri) (encodeRuleInstance ri) rfl

@[simp] theorem ruleTagChecked_canonical (ri : InferenceChecker.RuleInstance) :
    (ruleTagChecked ri).canonical = ruleTag ri := by
  apply CanonicalTerm.ext_term
  rw [ruleTagChecked, mkEqChecked_canonical_term, encodeRuleInstanceChecked_canonical]
  rfl

/-- Checked rule axiom `(encodeRuleInstance ri = encodeRuleInstance ri) = encodeHorn ps c`. -/
def encodeRuleAxiomChecked (ri : InferenceChecker.RuleInstance)
    (premises : List Pattern) (conclusion : Pattern) : CheckedSourceTerm :=
  mkEqChecked (ruleTagChecked ri) (encodeHornChecked premises conclusion) rfl

/-- Canonical rule axiom term. -/
def encodeRuleAxiomTerm (ri : InferenceChecker.RuleInstance)
    (premises : List Pattern) (conclusion : Pattern) : CanonicalTerm :=
  CanonicalTerm.equalityOfSameType (ruleTag ri) (encodeHorn premises conclusion) rfl

@[simp] theorem encodeRuleAxiomChecked_canonical (ri : InferenceChecker.RuleInstance)
    (premises : List Pattern) (conclusion : Pattern) :
    (encodeRuleAxiomChecked ri premises conclusion).canonical =
      encodeRuleAxiomTerm ri premises conclusion := by
  apply CanonicalTerm.ext_term
  have h1 := mkEqChecked_canonical_term (ruleTagChecked ri)
    (encodeHornChecked premises conclusion) rfl
  rw [ruleTagChecked_canonical, encodeHornChecked_canonical] at h1
  exact h1

/-- Hypothesis-free Boolean axiom sequent encoding one grounded GSLT rule application. -/
def encodeRuleAxiom (ri : InferenceChecker.RuleInstance)
    (premises : List Pattern) (conclusion : Pattern) : Sequent :=
  ⟨∅, encodeRuleAxiomTerm ri premises conclusion⟩

theorem encodeRuleAxiom_hyp (ri : InferenceChecker.RuleInstance)
    (premises : List Pattern) (conclusion : Pattern) :
    (encodeRuleAxiom ri premises conclusion).hyp = ∅ := rfl

theorem encodeRuleAxiom_isBool (ri : InferenceChecker.RuleInstance)
    (premises : List Pattern) (conclusion : Pattern) :
    (encodeRuleAxiom ri premises conclusion).IsBool :=
  ⟨rfl, by simp [encodeRuleAxiom]⟩

/-- The faithful HOL Light axiom policy for any `ValidatedCalculusLanguageDef`:
admits ONLY the hypothesis-free Horn-clause encodings of grounded rule applications
of `definition`. -/
def gsltPolicy (definition : ValidatedCalculusLanguageDef) : AxiomPolicy :=
  fun seq =>
    ∃ (ri : InferenceChecker.RuleInstance) (premises : List Pattern) (conclusion : Pattern),
      InferenceChecker.RuleApplication definition ri premises conclusion ∧
      seq = encodeRuleAxiom ri premises conclusion

/-- Executable tier-0 decision procedure for `gsltPolicy definition` (no search). -/
def gsltPolicyB (definition : ValidatedCalculusLanguageDef) (seq : Sequent) : Bool :=
  if decide (seq.hyp = ∅) then
    match seq.concl.destEquality? with
    | some (lhs, rhs) =>
        match lhs.destEquality? with
        | some (t1, t2) =>
            match decodeRuleInstance? t1.term with
            | some ri =>
                if t1.same (encodeRuleInstance ri) && t2.same (encodeRuleInstance ri) then
                  match InferenceChecker.instantiateRule? definition ri with
                  | some (premises, conclusion) => rhs.same (encodeHorn premises conclusion)
                  | none => false
                else false
            | none => false
        | none => false
    | none => false
  else false

theorem gsltPolicyB_eq_true_iff (definition : ValidatedCalculusLanguageDef) (seq : Sequent) :
    gsltPolicyB definition seq = true ↔ gsltPolicy definition seq := by
  constructor
  · intro h
    unfold gsltPolicyB at h
    split at h
    · rename_i hempty
      have hhyp : seq.hyp = ∅ := of_decide_eq_true hempty
      cases hconcl : seq.concl.destEquality? with
      | none => simp [hconcl] at h
      | some lr =>
          rcases lr with ⟨lhs, rhs⟩
          simp only [hconcl] at h
          cases hlhs : lhs.destEquality? with
          | none => simp [hlhs] at h
          | some tt =>
              rcases tt with ⟨t1, t2⟩
              simp only [hlhs] at h
              cases hdec : decodeRuleInstance? t1.term with
              | none => simp [hdec] at h
              | some ri =>
                  simp only [hdec] at h
                  split at h
                  · rename_i hsame
                    simp only [Bool.and_eq_true, CanonicalTerm.same_eq_true_iff] at hsame
                    obtain ⟨rfl, rfl⟩ := hsame
                    cases hinst : InferenceChecker.instantiateRule? definition ri with
                    | none => simp [hinst] at h
                    | some pc =>
                        rcases pc with ⟨premises, conclusion⟩
                        simp only [hinst, CanonicalTerm.same_eq_true_iff] at h
                        subst rhs
                        refine ⟨ri, premises, conclusion,
                          InferenceChecker.instantiateRule?_eq_some_iff_application.mp hinst, ?_⟩
                        apply Sequent.ext hhyp
                        have hconclView :=
                          (CanonicalTerm.destEquality?_eq_some_iff _ _ _).mp hconcl
                        have hlhsView :=
                          (CanonicalTerm.destEquality?_eq_some_iff _ _ _).mp hlhs
                        have hlhsEq : lhs = ruleTag ri := by
                          apply CanonicalTerm.ext_term
                          exact hlhsView.2
                        subst hlhsEq
                        apply CanonicalTerm.ext_term
                        exact hconclView.2
                  · simp at h
    · simp at h
  · rintro ⟨ri, premises, conclusion, happ, rfl⟩
    have hinst := InferenceChecker.instantiateRule?_eq_some_iff_application.mpr happ
    have hconcl : (encodeRuleAxiom ri premises conclusion).concl.destEquality? =
        some (ruleTag ri, encodeHorn premises conclusion) := by
      apply (CanonicalTerm.destEquality?_eq_some_iff _ _ _).mpr
      exact ⟨rfl, rfl⟩
    have hlhs : (ruleTag ri).destEquality? =
        some (encodeRuleInstance ri, encodeRuleInstance ri) := by
      apply (CanonicalTerm.destEquality?_eq_some_iff _ _ _).mpr
      exact ⟨rfl, rfl⟩
    simp only [gsltPolicyB, encodeRuleAxiom_hyp, decide_true, ↓reduceIte, hconcl, hlhs,
      decodeRuleInstance?_encodeRuleInstance, hinst, CanonicalTerm.same_eq_true_iff,
      Bool.and_self]

/-- Computable decidability of `gsltPolicy definition`. -/
instance instDecidablePredGsltPolicy (definition : ValidatedCalculusLanguageDef) :
    DecidablePred (gsltPolicy definition) := fun seq =>
  if h : gsltPolicyB definition seq = true then
    isTrue ((gsltPolicyB_eq_true_iff definition seq).mp h)
  else
    isFalse fun hp => h ((gsltPolicyB_eq_true_iff definition seq).mpr hp)

/-! ### Variable-free and type-variable-free invariance under OpenTheory substitution -/

/-- A type has no type variables. -/
inductive TyNoVars : Ty → Prop where
  | op (op : TypeOp) (args : List Ty) (hargs : ∀ a ∈ args, TyNoVars a) : TyNoVars (.op op args)

theorem TypeSubst.apply_eq_self_of_noVars (σ : TypeSubst) :
    ∀ {ty : Ty}, TyNoVars ty → σ.apply ty = ty
  | .op op args, .op _ _ hargs => by
      rw [TypeSubst.apply_op]
      congr 1
      exact (List.map_congr_left fun a ha =>
        TypeSubst.apply_eq_self_of_noVars σ (hargs a ha)).trans (List.map_id args)
termination_by ty => sizeOf ty

theorem tyNoVars_op_nil (op : TypeOp) : TyNoVars (.op op []) :=
  .op op [] (fun _ h => nomatch h)

theorem tyNoVars_bool : TyNoVars Ty.bool := tyNoVars_op_nil _
theorem tyNoVars_nat : TyNoVars natTy := tyNoVars_op_nil _
theorem tyNoVars_pat : TyNoVars patTy := tyNoVars_op_nil _
theorem tyNoVars_patList : TyNoVars patListTy := tyNoVars_op_nil _
theorem tyNoVars_inst : TyNoVars instTy := tyNoVars_op_nil _

theorem tyNoVars_function {d c : Ty} (hd : TyNoVars d) (hc : TyNoVars c) :
    TyNoVars (.function d c) :=
  .op TypeOp.function [d, c] fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption

theorem tyNoVars_equality {a : Ty} (ha : TyNoVars a) : TyNoVars (Ty.equality a) :=
  tyNoVars_function ha (tyNoVars_function ha tyNoVars_bool)

/-- A `DBTerm` has no free variables and no type variables anywhere in its annotations. -/
def DBTermGroundConst : DBTerm → Prop
  | .const _ ty => TyNoVars ty
  | .free _ => False
  | .bound _ => True
  | .app f a => DBTermGroundConst f ∧ DBTermGroundConst a
  | .abs dom body => TyNoVars dom ∧ DBTermGroundConst body

theorem DBTermGroundConst.applyDB_eq_self (σ : TermSubst) :
    ∀ {t : DBTerm}, DBTermGroundConst t → σ.applyDB t = t
  | .const c ty, h => by rw [TermSubst.applyDB_const, TypeSubst.apply_eq_self_of_noVars _ h]
  | .free _, h => False.elim h
  | .bound _, _ => by rw [TermSubst.applyDB_bound]
  | .app f a, h => by
      rw [TermSubst.applyDB_app, DBTermGroundConst.applyDB_eq_self σ h.1,
        DBTermGroundConst.applyDB_eq_self σ h.2]
  | .abs dom body, h => by
      rw [TermSubst.applyDB_abs, TypeSubst.apply_eq_self_of_noVars _ h.1,
        DBTermGroundConst.applyDB_eq_self σ h.2]

theorem DBTermGroundConst.not_freeOccurrence {v : SourceVar} :
    ∀ {t : DBTerm}, DBTermGroundConst t → ¬ DBTerm.FreeOccurrence v t
  | .const _ _, _, h => nomatch h
  | .free _, h, _ => False.elim h
  | .bound _, _, h => nomatch h
  | .app _ _, h, .appFunction hf => DBTermGroundConst.not_freeOccurrence h.1 hf
  | .app _ _, h, .appArgument ha => DBTermGroundConst.not_freeOccurrence h.2 ha
  | .abs _ _, h, .absBody hb => DBTermGroundConst.not_freeOccurrence h.2 hb

theorem dbTermGroundConst_equalityDB {ty : Ty} {l r : DBTerm}
    (hty : TyNoVars ty) (hl : DBTermGroundConst l) (hr : DBTermGroundConst r) :
    DBTermGroundConst (CanonicalTerm.equalityDB ty l r) :=
  ⟨⟨tyNoVars_equality hty, hl⟩, hr⟩

theorem dbTermGroundConst_truthDB : DBTermGroundConst PrimitiveSentences.truthDB :=
  dbTermGroundConst_equalityDB (tyNoVars_function tyNoVars_bool tyNoVars_bool)
    ⟨tyNoVars_bool, trivial⟩ ⟨tyNoVars_bool, trivial⟩

theorem dbTermGroundConst_lhsImpFnDB : DBTermGroundConst lhsImpFnDB :=
  ⟨tyNoVars_function tyNoVars_bool tyNoVars_bool,
    dbTermGroundConst_equalityDB tyNoVars_bool ⟨trivial, dbTermGroundConst_truthDB⟩
      dbTermGroundConst_truthDB⟩

theorem dbTermGroundConst_impDB' {p q : DBTerm}
    (hp : DBTermGroundConst p) (hq : DBTermGroundConst q) :
    DBTermGroundConst (impDB' p q) :=
  dbTermGroundConst_equalityDB tyNoVars_bool hp
    (dbTermGroundConst_equalityDB
      (tyNoVars_function (tyNoVars_function tyNoVars_bool tyNoVars_bool) tyNoVars_bool)
      dbTermGroundConst_lhsImpFnDB
      ⟨tyNoVars_function tyNoVars_bool tyNoVars_bool,
        dbTermGroundConst_equalityDB tyNoVars_bool ⟨trivial, hp⟩ hq⟩)

mutual
theorem dbTermGroundConst_encodePatternDB :
    ∀ p : Pattern, DBTermGroundConst (encodePatternDB p)
  | .bvar _ => by simp only [encodePatternDB, DBTermGroundConst]; exact tyNoVars_pat
  | .fvar _ => by simp only [encodePatternDB, DBTermGroundConst]; exact tyNoVars_pat
  | .apply _ args => by
      simp only [encodePatternDB, DBTermGroundConst]
      exact ⟨tyNoVars_function tyNoVars_patList tyNoVars_pat,
        dbTermGroundConst_encodePatternListDB args⟩
  | .lambda none body => by
      simp only [encodePatternDB, DBTermGroundConst]
      exact ⟨tyNoVars_function tyNoVars_pat tyNoVars_pat,
        dbTermGroundConst_encodePatternDB body⟩
  | .lambda (some _) body => by
      simp only [encodePatternDB, DBTermGroundConst]
      exact ⟨tyNoVars_function tyNoVars_pat tyNoVars_pat,
        dbTermGroundConst_encodePatternDB body⟩
  | .multiLambda _ _ body => by
      simp only [encodePatternDB, encodeNatDB, DBTermGroundConst]
      exact ⟨⟨tyNoVars_function tyNoVars_nat (tyNoVars_function tyNoVars_pat tyNoVars_pat),
        tyNoVars_nat⟩, dbTermGroundConst_encodePatternDB body⟩
  | .subst body repl => by
      simp only [encodePatternDB, DBTermGroundConst]
      exact ⟨⟨tyNoVars_function tyNoVars_pat (tyNoVars_function tyNoVars_pat tyNoVars_pat),
        dbTermGroundConst_encodePatternDB body⟩, dbTermGroundConst_encodePatternDB repl⟩
  | .collection _ elems none => by
      simp only [encodePatternDB, DBTermGroundConst]
      exact ⟨tyNoVars_function tyNoVars_patList tyNoVars_pat,
        dbTermGroundConst_encodePatternListDB elems⟩
  | .collection _ elems (some _) => by
      simp only [encodePatternDB, DBTermGroundConst]
      exact ⟨tyNoVars_function tyNoVars_patList tyNoVars_pat,
        dbTermGroundConst_encodePatternListDB elems⟩
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

theorem dbTermGroundConst_encodePatternListDB :
    ∀ ps : List Pattern, DBTermGroundConst (encodePatternListDB ps)
  | [] => by simp only [encodePatternListDB, DBTermGroundConst]; exact tyNoVars_patList
  | p :: ps => by
      simp only [encodePatternListDB, DBTermGroundConst]
      exact ⟨⟨tyNoVars_function tyNoVars_pat (tyNoVars_function tyNoVars_patList tyNoVars_patList),
        dbTermGroundConst_encodePatternDB p⟩, dbTermGroundConst_encodePatternListDB ps⟩
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

theorem dbTermGroundConst_encodeRuleInstanceDB (ri : InferenceChecker.RuleInstance) :
    DBTermGroundConst (encodeRuleInstanceDB ri) :=
  ⟨tyNoVars_function tyNoVars_patList tyNoVars_inst,
    dbTermGroundConst_encodePatternListDB ri.arguments⟩

theorem dbTermGroundConst_encodeJudgmentDB (pat : Pattern) :
    DBTermGroundConst (encodeJudgmentDB pat) :=
  ⟨tyNoVars_function tyNoVars_pat tyNoVars_bool, dbTermGroundConst_encodePatternDB pat⟩

theorem dbTermGroundConst_encodeHornDB :
    ∀ (ps : List Pattern) (c : Pattern), DBTermGroundConst (encodeHornDB ps c)
  | [], c => dbTermGroundConst_encodeJudgmentDB c
  | p :: ps, c =>
      dbTermGroundConst_impDB' (dbTermGroundConst_encodeJudgmentDB p)
        (dbTermGroundConst_encodeHornDB ps c)

theorem dbTermGroundConst_encodeRuleAxiom (ri : InferenceChecker.RuleInstance)
    (ps : List Pattern) (c : Pattern) :
    DBTermGroundConst (encodeRuleAxiom ri ps c).concl.term :=
  dbTermGroundConst_equalityDB tyNoVars_bool
    (dbTermGroundConst_equalityDB tyNoVars_inst
      (dbTermGroundConst_encodeRuleInstanceDB ri) (dbTermGroundConst_encodeRuleInstanceDB ri))
    (dbTermGroundConst_encodeHornDB ps c)

/-! ## Section 3: Standard extensional Henkin model and conservative reflection -/

/-- Carrier domain for every base type in the faithful GSLT Henkin model. -/
inductive ModelVal where
  | unit : ModelVal
  | nat : Nat → ModelVal
  | pat : Pattern → ModelVal
  | patList : List Pattern → ModelVal
  | inst : InferenceChecker.RuleInstance → ModelVal

/-- Uniform base-type carrier `ULift.{1} ModelVal` avoiding cross-base transports. -/
abbrev ModelCarrier : AtomicTy → Type 1 := fun _ => ULift.{1} ModelVal

/-- Default denotation at every HOL type over `ModelCarrier`. -/
def modelDefault : (τ : HOL.Ty AtomicTy) → HOL.Ty.denote.{0, 0} ModelCarrier τ
  | .prop => ULift.up True
  | .base _ => ULift.up .unit
  | .arr _ τ => fun _ => modelDefault τ

/-- Fast name-first interpretation of `"GSLT"` constants in `ModelCarrier`. -/
def gsltConstDenName (definition : ValidatedCalculusLanguageDef)
    (ns : List String) (comp : String) : (τ : HOL.Ty AtomicTy) →
    HOL.Ty.denote.{0, 0} ModelCarrier τ :=
  match ns with
  | "GSLT" :: "nat" :: rest => fun
      | .base _ => ULift.up (.nat rest.length)
      | τ => modelDefault τ
  | "GSLT" :: "bvar" :: rest => fun
      | .base _ => ULift.up (.pat (.bvar rest.length))
      | τ => modelDefault τ
  | ["GSLT", "fvar"] => fun
      | .base _ => ULift.up (.pat (.fvar comp))
      | τ => modelDefault τ
  | ["GSLT", "nil"] => fun
      | .base _ => ULift.up (.patList [])
      | τ => modelDefault τ
  | ["GSLT", "apply"] => fun
      | .arr (.base _) (.base _) =>
          fun xs => ULift.up (match xs.down with | .patList ps => .pat (.apply comp ps) | _ => .unit)
      | τ => modelDefault τ
  | ["GSLT", "lamNone"] => fun
      | .arr (.base _) (.base _) =>
          fun b => ULift.up (match b.down with | .pat p => .pat (.lambda none p) | _ => .unit)
      | τ => modelDefault τ
  | ["GSLT", "lamSome"] => fun
      | .arr (.base _) (.base _) =>
          fun b => ULift.up (match b.down with | .pat p => .pat (.lambda (some comp) p) | _ => .unit)
      | τ => modelDefault τ
  | ["GSLT", "collNone", ctStr] => fun
      | .arr (.base _) (.base _) =>
          fun xs => ULift.up (match decodeCollTypeTag? ctStr, xs.down with
            | some ct, .patList ps => .pat (.collection ct ps none)
            | _, _ => .unit)
      | τ => modelDefault τ
  | ["GSLT", "collSome", ctStr] => fun
      | .arr (.base _) (.base _) =>
          fun xs => ULift.up (match decodeCollTypeTag? ctStr, xs.down with
            | some ct, .patList ps => .pat (.collection ct ps (some comp))
            | _, _ => .unit)
      | τ => modelDefault τ
  | ["GSLT", "ruleInst"] => fun
      | .arr (.base _) (.base _) =>
          fun xs => ULift.up (match xs.down with | .patList ps => .inst ⟨⟨comp⟩, ps⟩ | _ => .unit)
      | τ => modelDefault τ
  | "GSLT" :: "multiLam" :: names => fun
      | .arr (.base _) (.arr (.base _) (.base _)) =>
          fun ar b => ULift.up (match ar.down, b.down with
            | .nat n, .pat p => .pat (.multiLambda n names p)
            | _, _ => .unit)
      | τ => modelDefault τ
  | ["GSLT", "subst"] => fun
      | .arr (.base _) (.arr (.base _) (.base _)) =>
          fun b r => ULift.up (match b.down, r.down with
            | .pat pb, .pat pr => .pat (.subst pb pr)
            | _, _ => .unit)
      | τ => modelDefault τ
  | ["GSLT", "cons"] => fun
      | .arr (.base _) (.arr (.base _) (.base _)) =>
          fun x xs => ULift.up (match x.down, xs.down with
            | .pat p, .patList ps => .patList (p :: ps)
            | _, _ => .unit)
      | τ => modelDefault τ
  | ["GSLT", "Derives"] => fun
      | .arr (.base _) .prop =>
          fun x => ULift.up (match x.down with
            | .pat p => (Systems.GSLTCalculus.signature definition).Provable p
            | _ => False)
      | τ => modelDefault τ
  | _ => fun τ => modelDefault τ

/-- Constant interpretation in `gsltHenkinModel definition`. -/
def gsltConstDen (definition : ValidatedCalculusLanguageDef) :
    {τ : HOL.Ty AtomicTy} → Symbol τ → HOL.Ty.denote.{0, 0} ModelCarrier τ
  | τ, .constant (.mk name .undefined) _ _ =>
      gsltConstDenName definition name.namespaceComponents name.component τ
  | τ, _ => modelDefault τ

/-- Standard extensional Henkin model of any validated GSLT calculus inside HOL Light. -/
def gsltHenkinModel (definition : ValidatedCalculusLanguageDef) :
    HOL.HenkinModel.{0, 0, 0} AtomicTy Symbol :=
  HOL.HenkinModel.standard ModelCarrier (gsltConstDen definition)

theorem gsltHenkinModel_fullDomains (definition : ValidatedCalculusLanguageDef) :
    (gsltHenkinModel definition).FullDomains :=
  HOL.HenkinModel.fullDomains_standard ModelCarrier (gsltConstDen definition)

theorem gsltHenkinModel_functionsRespectEqv (definition : ValidatedCalculusLanguageDef) :
    (gsltHenkinModel definition).FunctionsRespectEqv :=
  HOL.HenkinModel.functionsRespectEqv_of_fullDomains _
    (gsltHenkinModel_fullDomains definition)

/-! ### Exact translation and denotation of encoded patterns, judgments, and Horn clauses -/

/-- Closed HOL target formula for `lhsImpFnDB`. -/
def lhsImpFnF : HOL.ClosedTerm Symbol (.arr (.arr .prop .prop) .prop) :=
  .lam (.eq (.app (.var .vz) PrimitiveSentences.truthFormula) PrimitiveSentences.truthFormula)

/-- Closed HOL target formula for `rhsImpFnDB`. -/
def rhsImpFnF (φ ψ : HOL.ClosedFormula Symbol) :
    HOL.ClosedTerm Symbol (.arr (.arr .prop .prop) .prop) :=
  .lam (.eq (.app (.var .vz) (HOL.weaken φ)) (HOL.weaken ψ))

/-- Closed HOL target formula for `impDB'`. -/
def impFormula (φ ψ : HOL.ClosedFormula Symbol) : HOL.ClosedFormula Symbol :=
  .eq φ (.eq lhsImpFnF (rhsImpFnF φ ψ))

theorem lhsImpFnDB_translates :
    Translates [] lhsImpFnDB (.arr (.arr .prop .prop) .prop) lhsImpFnF :=
  .abs (by simp)
    (.equalityApp (equalityOperand?_equality _) Ty.toHOL_bool
      (.app rfl (.bound .vz) (PrimitiveSentences.truthDB_translates _))
      (PrimitiveSentences.truthDB_translates _))

theorem translates_weaken {term : DBTerm} {τ : HOL.Ty AtomicTy}
    {target : HOL.ClosedTerm Symbol τ} (h : Translates [] term τ target)
    (σ : HOL.Ty AtomicTy) :
    Translates [σ] term τ (HOL.weaken target) := by
  have hdepth : ∀ {Γ : HOL.Ctx AtomicTy} {t : DBTerm} {τ' : HOL.Ty AtomicTy}
      {target' : HOL.Term Symbol Γ τ'},
      Translates Γ t τ' target' →
      ∀ {depth : Nat} {Γ' : HOL.Ctx AtomicTy} (ρ : HOL.Rename AtomicTy Γ Γ'),
      t.LooseBelow depth →
      (∀ {α : HOL.Ty AtomicTy} (x : HOL.Var Γ α), deBruijnIndex x < depth →
        deBruijnIndex (ρ x) = deBruijnIndex x) →
      Translates Γ' t τ' (HOL.rename ρ target') := by
    intro Γ t τ' target' ht
    induction ht with
    | equality rec typed => intro _ _ _ _ _; exact .equality rec typed
    | constant unrec typed => intro _ _ _ _ _; exact .constant unrec typed
    | free typed => intro _ _ _ _ _; exact .free typed
    | bound x =>
        intro depth Γ' ρ hloose hρ
        rw [← hρ x hloose]
        exact .bound (ρ x)
    | equalityApp rec typed _ _ ihl ihr =>
        intro depth Γ' ρ hloose hρ
        exact .equalityApp rec typed (ihl ρ hloose.1.2 hρ) (ihr ρ hloose.2 hρ)
    | app notEq _ _ ihf iha =>
        intro depth Γ' ρ hloose hρ
        exact .app notEq (ihf ρ hloose.1 hρ) (iha ρ hloose.2 hρ)
    | abs typed _ ihb =>
        intro depth Γ' ρ hloose hρ
        refine .abs typed (ihb (depth := depth + 1) (HOL.Rename.lift ρ) hloose ?_)
        intro α x hx
        cases x with
        | vz => rfl
        | vs x =>
            simp only [HOL.Rename.lift, deBruijnIndex] at hx ⊢
            rw [hρ x (by omega)]
  have hloose : term.LooseBelow 0 := by
    obtain ⟨_, hcomp⟩ := h.exists_compositional
    exact hcomp.looseBelow
  exact hdepth h (depth := 0) HOL.Rename.weaken hloose (fun _ hx => absurd hx (Nat.not_lt_zero _))

theorem impDB'_translates {p q : DBTerm} {φ ψ : HOL.ClosedFormula Symbol}
    (hp : Translates [] p .prop φ) (hq : Translates [] q .prop ψ) :
    Translates [] (impDB' p q) .prop (impFormula φ ψ) :=
  .equalityApp (equalityOperand?_equality _) Ty.toHOL_bool hp
    (.equalityApp (equalityOperand?_equality _) (by simp [boolEndoPredTy])
      lhsImpFnDB_translates
      (.abs (by simp)
        (.equalityApp (equalityOperand?_equality _) Ty.toHOL_bool
          (.app rfl (.bound .vz) (translates_weaken hp _))
          (translates_weaken hq _))))

theorem valuation_empty_eq (M : HOL.HenkinModel.{0, 0, 0} AtomicTy Symbol)
    (ρ₁ ρ₂ : M.Valuation []) : @Eq (M.Valuation []) ρ₁ ρ₂ :=
  funext fun _ => funext fun v => nomatch v

theorem denote_empty_eq (M : HOL.HenkinModel.{0, 0, 0} AtomicTy Symbol)
    {τ : HOL.Ty AtomicTy} (t : HOL.ClosedTerm Symbol τ) (ρ₁ ρ₂ : M.Valuation []) :
    M.denote t ρ₁ = M.denote t ρ₂ :=
  congrArg (fun (ρ : M.Valuation []) => M.toPreModel.denote t @ρ) (valuation_empty_eq M ρ₁ ρ₂)

theorem models_of_denote_eq (M : HOL.HenkinModel.{0, 0, 0} AtomicTy Symbol)
    {φ ψ : HOL.ClosedFormula Symbol}
    (heq : ∀ ρ : M.Valuation [], M.denote φ ρ = M.denote ψ ρ)
    (hφ : M.models φ) : M.models ψ := by
  unfold HOL.HenkinModel.models HOL.PreModel.models at hφ ⊢
  exact (congrArg ULift.down (heq _)).mp hφ

/-- In any full-domain Henkin model, `impFormula φ ψ` denotes exact meta-implication. -/
theorem standard_models_impFormula
    (M : HOL.HenkinModel.{0, 0, 0} AtomicTy Symbol) (full : M.FullDomains)
    (φ ψ : HOL.ClosedFormula Symbol) :
    M.models (impFormula φ ψ) ↔ (M.models φ → M.models ψ) := by
  let ρ₀ : M.Valuation [] := fun v => nomatch v
  have hmod : ∀ χ : HOL.ClosedFormula Symbol, M.models χ ↔ (M.denote χ ρ₀).down := fun χ =>
    Iff.of_eq (congrArg ULift.down (denote_empty_eq M χ _ ρ₀))
  have htr : ∀ (f : HOL.Ty.denote M.Carrier (.arr .prop .prop)),
      M.denote PrimitiveSentences.truthFormula
        (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f) = ULift.up True := by
    intro f
    apply ULift.ext
    exact propext ⟨fun _ => trivial, fun _ x _ => Iff.rfl⟩
  have hinner :
      M.models (.eq lhsImpFnF (rhsImpFnF φ ψ)) ↔ (M.models φ ∧ M.models ψ) := by
    have hEqIff :
        M.models (.eq lhsImpFnF (rhsImpFnF φ ψ)) ↔
          ∀ f : HOL.Ty.denote M.Carrier (.arr .prop .prop),
            ((f (ULift.up True)).down ↔ True) ↔
              ((f (M.denote φ ρ₀)).down ↔ (M.denote ψ ρ₀).down) := by
      rw [hmod]
      constructor
      · intro h f
        have hf := h f (full _ f)
        have htf := htr f
        have hwf := HOL.Soundness.denote_weaken M (Γ := []) (σ := .arr .prop .prop) φ ρ₀ f
        have hwg := HOL.Soundness.denote_weaken M (Γ := []) (σ := .arr .prop .prop) ψ ρ₀ f
        change ((f (M.denote PrimitiveSentences.truthFormula
            (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f))).down ↔
            (M.denote PrimitiveSentences.truthFormula
            (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f)).down) ↔
            ((f (M.denote (HOL.weaken φ)
            (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f))).down ↔
            (M.denote (HOL.weaken ψ)
            (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f)).down) at hf
        rw [htf, hwf, hwg] at hf
        exact hf
      · intro h f _
        have htf := htr f
        have hwf := HOL.Soundness.denote_weaken M (Γ := []) (σ := .arr .prop .prop) φ ρ₀ f
        have hwg := HOL.Soundness.denote_weaken M (Γ := []) (σ := .arr .prop .prop) ψ ρ₀ f
        change ((f (M.denote PrimitiveSentences.truthFormula
            (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f))).down ↔
            (M.denote PrimitiveSentences.truthFormula
            (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f)).down) ↔
            ((f (M.denote (HOL.weaken φ)
            (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f))).down ↔
            (M.denote (HOL.weaken ψ)
            (M.extend (Γ := []) (σ := .arr .prop .prop) ρ₀ f)).down)
        rw [htf, hwf, hwg]
        exact h f
    rw [hEqIff, hmod φ, hmod ψ]
    constructor
    · intro h
      have hQ : (M.denote ψ ρ₀).down := ((h (fun _ => ULift.up True)).mp Iff.rfl).mp trivial
      have hP : (M.denote φ ρ₀).down := ((h (fun x => x)).mp Iff.rfl).mpr hQ
      exact ⟨hP, hQ⟩
    · rintro ⟨hP, hQ⟩ f
      have hPe : M.denote φ ρ₀ = ULift.up True :=
        ULift.ext (propext ⟨fun _ => trivial, fun _ => hP⟩)
      have hQe : M.denote ψ ρ₀ = ULift.up True :=
        ULift.ext (propext ⟨fun _ => trivial, fun _ => hQ⟩)
      rw [hPe, hQe]
  change (M.models φ ↔ M.models (.eq lhsImpFnF (rhsImpFnF φ ψ))) ↔ (M.models φ → M.models ψ)
  rw [hinner]
  exact ⟨fun h hp => (h.mp hp).2, fun h => ⟨fun hp => ⟨hp, h hp⟩, fun hpq => hpq.1⟩⟩

/-- Closed HOL target term for `encodeNat n`. -/
def encodeNatF (n : Nat) : HOL.ClosedTerm Symbol (.base natAtomicTy) :=
  .const (.constant (natConst n) natTy natTy_toHOL)

theorem encodeNat_translates (n : Nat) :
    Translates [] (encodeNatDB n) (.base natAtomicTy) (encodeNatF n) :=
  .constant (equalityOperand?_gsltConst _ _ _) natTy_toHOL

theorem gsltHenkinModel_denote_encodeNat (definition : ValidatedCalculusLanguageDef) (n : Nat)
    (ρ : (gsltHenkinModel definition).Valuation []) :
    (gsltHenkinModel definition).denote (encodeNatF n) ρ =
      ULift.up (ModelVal.nat n) := by
  change ULift.up (ModelVal.nat (List.replicate n "S").length) = ULift.up (ModelVal.nat n)
  rw [List.length_replicate]

mutual
/-- Closed HOL target term for `encodePattern p`. -/
def encodePatternF : Pattern → HOL.ClosedTerm Symbol (.base patAtomicTy)
  | .bvar n => .const (.constant (bvarConst n) patTy patTy_toHOL)
  | .fvar x => .const (.constant (fvarConst x) patTy patTy_toHOL)
  | .apply head args =>
      .app (.const (.constant (applyConst head) (.function patListTy patTy) (by simp)))
        (encodePatternListF args)
  | .lambda none body =>
      .app (.const (.constant lamNoneConst (.function patTy patTy) (by simp)))
        (encodePatternF body)
  | .lambda (some name) body =>
      .app (.const (.constant (lamSomeConst name) (.function patTy patTy) (by simp)))
        (encodePatternF body)
  | .multiLambda arity names body =>
      .app (.app (.const (.constant (multiLamConst names)
          (.function natTy (.function patTy patTy)) (by simp)))
        (encodeNatF arity)) (encodePatternF body)
  | .subst body repl =>
      .app (.app (.const (.constant substConst
          (.function patTy (.function patTy patTy)) (by simp)))
        (encodePatternF body)) (encodePatternF repl)
  | .collection ct elems none =>
      .app (.const (.constant (collNoneConst ct) (.function patListTy patTy) (by simp)))
        (encodePatternListF elems)
  | .collection ct elems (some rest) =>
      .app (.const (.constant (collSomeConst ct rest) (.function patListTy patTy) (by simp)))
        (encodePatternListF elems)
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

/-- Closed HOL target term for `encodePatternList ps`. -/
def encodePatternListF : List Pattern → HOL.ClosedTerm Symbol (.base patListAtomicTy)
  | [] => .const (.constant patNilConst patListTy patListTy_toHOL)
  | p :: ps =>
      .app (.app (.const (.constant patConsConst
          (.function patTy (.function patListTy patListTy)) (by simp)))
        (encodePatternF p)) (encodePatternListF ps)
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

mutual
theorem encodePatternDB_translates :
    ∀ p : Pattern, Translates [] (encodePatternDB p) (.base patAtomicTy) (encodePatternF p)
  | .bvar n => by
      rw [encodePatternDB, encodePatternF]
      exact .constant (equalityOperand?_gsltConst _ _ _) patTy_toHOL
  | .fvar x => by
      rw [encodePatternDB, encodePatternF]
      exact .constant (equalityOperand?_gsltConst _ _ _) patTy_toHOL
  | .apply head args => by
      rw [encodePatternDB, encodePatternF]
      exact .app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
        (encodePatternListDB_translates args)
  | .lambda none body => by
      rw [encodePatternDB, encodePatternF]
      exact .app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
        (encodePatternDB_translates body)
  | .lambda (some name) body => by
      rw [encodePatternDB, encodePatternF]
      exact .app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
        (encodePatternDB_translates body)
  | .multiLambda arity names body => by
      rw [encodePatternDB, encodePatternF]
      exact .app (equalityOperand?_gsltConst _ _ _)
        (.app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
          (encodeNat_translates arity))
        (encodePatternDB_translates body)
  | .subst body repl => by
      rw [encodePatternDB, encodePatternF]
      exact .app (equalityOperand?_gsltConst _ _ _)
        (.app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
          (encodePatternDB_translates body))
        (encodePatternDB_translates repl)
  | .collection ct elems none => by
      rw [encodePatternDB, encodePatternF]
      exact .app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
        (encodePatternListDB_translates elems)
  | .collection ct elems (some rest) => by
      rw [encodePatternDB, encodePatternF]
      exact .app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
        (encodePatternListDB_translates elems)
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

theorem encodePatternListDB_translates :
    ∀ ps : List Pattern,
      Translates [] (encodePatternListDB ps) (.base patListAtomicTy) (encodePatternListF ps)
  | [] => by
      rw [encodePatternListDB, encodePatternListF]
      exact .constant (equalityOperand?_gsltConst _ _ _) patListTy_toHOL
  | p :: ps => by
      rw [encodePatternListDB, encodePatternListF]
      exact .app (equalityOperand?_gsltConst _ _ _)
        (.app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
          (encodePatternDB_translates p))
        (encodePatternListDB_translates ps)
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

mutual
theorem gsltHenkinModel_denote_encodePattern (definition : ValidatedCalculusLanguageDef)
    (ρ : (gsltHenkinModel definition).Valuation []) :
    ∀ p : Pattern,
      (gsltHenkinModel definition).denote (encodePatternF p) ρ =
        ULift.up (ModelVal.pat p)
  | .bvar n => by
      rw [encodePatternF]
      change ULift.up (ModelVal.pat (.bvar (List.replicate n "S").length)) =
        ULift.up (ModelVal.pat (.bvar n))
      rw [List.length_replicate]
  | .fvar x => by
      rw [encodePatternF]
      rfl
  | .apply head args => by
      have ih := gsltHenkinModel_denote_encodePatternList definition ρ args
      rw [encodePatternF]
      change (gsltConstDenName definition ["GSLT", "apply"] head (.arr (.base patListAtomicTy) (.base patAtomicTy)))
        ((gsltHenkinModel definition).denote (encodePatternListF args) ρ) = _
      rw [ih]
      rfl
  | .lambda none body => by
      have ih := gsltHenkinModel_denote_encodePattern definition ρ body
      rw [encodePatternF]
      change (gsltConstDenName definition ["GSLT", "lamNone"] "" (.arr (.base patAtomicTy) (.base patAtomicTy)))
        ((gsltHenkinModel definition).denote (encodePatternF body) ρ) = _
      rw [ih]
      rfl
  | .lambda (some name) body => by
      have ih := gsltHenkinModel_denote_encodePattern definition ρ body
      rw [encodePatternF]
      change (gsltConstDenName definition ["GSLT", "lamSome"] name (.arr (.base patAtomicTy) (.base patAtomicTy)))
        ((gsltHenkinModel definition).denote (encodePatternF body) ρ) = _
      rw [ih]
      rfl
  | .multiLambda arity names body => by
      have ih := gsltHenkinModel_denote_encodePattern definition ρ body
      have hnat := gsltHenkinModel_denote_encodeNat definition arity ρ
      rw [encodePatternF]
      change (gsltConstDenName definition ("GSLT" :: "multiLam" :: names) ""
          (.arr (.base natAtomicTy) (.arr (.base patAtomicTy) (.base patAtomicTy))))
        ((gsltHenkinModel definition).denote (encodeNatF arity) ρ)
        ((gsltHenkinModel definition).denote (encodePatternF body) ρ) = _
      rw [hnat, ih]
      rfl
  | .subst body repl => by
      have ihb := gsltHenkinModel_denote_encodePattern definition ρ body
      have ihr := gsltHenkinModel_denote_encodePattern definition ρ repl
      rw [encodePatternF]
      change (gsltConstDenName definition ["GSLT", "subst"] ""
          (.arr (.base patAtomicTy) (.arr (.base patAtomicTy) (.base patAtomicTy))))
        ((gsltHenkinModel definition).denote (encodePatternF body) ρ)
        ((gsltHenkinModel definition).denote (encodePatternF repl) ρ) = _
      rw [ihb, ihr]
      rfl
  | .collection ct elems none => by
      have ih := gsltHenkinModel_denote_encodePatternList definition ρ elems
      rw [encodePatternF]
      change (gsltConstDenName definition ["GSLT", "collNone", collTypeTag ct] ""
          (.arr (.base patListAtomicTy) (.base patAtomicTy)))
        ((gsltHenkinModel definition).denote (encodePatternListF elems) ρ) = _
      rw [ih]
      simp [gsltConstDenName]
      rfl
  | .collection ct elems (some rest) => by
      have ih := gsltHenkinModel_denote_encodePatternList definition ρ elems
      rw [encodePatternF]
      change (gsltConstDenName definition ["GSLT", "collSome", collTypeTag ct] rest
          (.arr (.base patListAtomicTy) (.base patAtomicTy)))
        ((gsltHenkinModel definition).denote (encodePatternListF elems) ρ) = _
      rw [ih]
      simp [gsltConstDenName]
      rfl
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

theorem gsltHenkinModel_denote_encodePatternList (definition : ValidatedCalculusLanguageDef)
    (ρ : (gsltHenkinModel definition).Valuation []) :
    ∀ ps : List Pattern,
      (gsltHenkinModel definition).denote (encodePatternListF ps) ρ =
        ULift.up (ModelVal.patList ps)
  | [] => by
      rw [encodePatternListF]
      rfl
  | p :: ps => by
      have ihp := gsltHenkinModel_denote_encodePattern definition ρ p
      have ihps := gsltHenkinModel_denote_encodePatternList definition ρ ps
      rw [encodePatternListF]
      change (gsltConstDenName definition ["GSLT", "cons"] ""
          (.arr (.base patAtomicTy) (.arr (.base patListAtomicTy) (.base patListAtomicTy))))
        ((gsltHenkinModel definition).denote (encodePatternF p) ρ)
        ((gsltHenkinModel definition).denote (encodePatternListF ps) ρ) = _
      rw [ihp, ihps]
      rfl
termination_by ps => sizeOf ps
decreasing_by all_goals sizeOf_pattern_dec
end

/-- Closed HOL target term for `encodeRuleInstance ri`. -/
def encodeRuleInstanceF (ri : InferenceChecker.RuleInstance) :
    HOL.ClosedTerm Symbol (.base instAtomicTy) :=
  .app (.const (.constant (ruleInstConst ri.ruleId.value) (.function patListTy instTy) (by simp)))
    (encodePatternListF ri.arguments)

theorem encodeRuleInstance_translates (ri : InferenceChecker.RuleInstance) :
    Translates [] (encodeRuleInstance ri).term (.base instAtomicTy) (encodeRuleInstanceF ri) :=
  .app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
    (encodePatternListDB_translates ri.arguments)

/-- Closed HOL target formula for `encodeJudgment pat`. -/
def encodeJudgmentF (pat : Pattern) : HOL.ClosedFormula Symbol :=
  .app (.const (.constant derivesConst (.function patTy Ty.bool) (by simp)))
    (encodePatternF pat)

theorem encodeJudgment_translates (pat : Pattern) :
    Translates [] (encodeJudgment pat).term .prop (encodeJudgmentF pat) :=
  .app rfl (.constant (equalityOperand?_gsltConst _ _ _) (by simp))
    (encodePatternDB_translates pat)

/-- **Exact model readout of `GSLT_Derives`**: the standard Henkin model satisfies
`encodeJudgmentF pat` if and only if `pat` is provable in the GSLT signature. -/
theorem gsltHenkinModel_models_encodeJudgment (definition : ValidatedCalculusLanguageDef)
    (pat : Pattern) :
    (gsltHenkinModel definition).models (encodeJudgmentF pat) ↔
      (Systems.GSLTCalculus.signature definition).Provable pat := by
  have hp := gsltHenkinModel_denote_encodePattern definition (fun v => nomatch v) pat
  unfold HOL.HenkinModel.models HOL.PreModel.models
  have h1 : ((gsltHenkinModel definition).denote (encodeJudgmentF pat) (fun v => nomatch v)).down =
      (Systems.GSLTCalculus.signature definition).Provable pat := by
    change (gsltConstDenName definition ["GSLT", "Derives"] "" (.arr (.base patAtomicTy) .prop)
      ((gsltHenkinModel definition).denote (encodePatternF pat) (fun v => nomatch v))).down = _
    rw [hp]
    rfl
  exact Iff.of_eq ((congrArg ULift.down
    (denote_empty_eq (gsltHenkinModel definition) (encodeJudgmentF pat) _ _)).trans h1)

/-- Closed HOL target formula for `encodeHorn ps c`. -/
def encodeHornF : List Pattern → Pattern → HOL.ClosedFormula Symbol
  | [], c => encodeJudgmentF c
  | p :: ps, c => impFormula (encodeJudgmentF p) (encodeHornF ps c)

theorem encodeHorn_translates :
    ∀ (ps : List Pattern) (c : Pattern),
      Translates [] (encodeHorn ps c).term .prop (encodeHornF ps c)
  | [], c => encodeJudgment_translates c
  | p :: ps, c =>
      impDB'_translates (encodeJudgment_translates p) (encodeHorn_translates ps c)

theorem gsltHenkinModel_models_encodeHorn (definition : ValidatedCalculusLanguageDef) :
    ∀ (ps : List Pattern) (c : Pattern),
      (gsltHenkinModel definition).models (encodeHornF ps c) ↔
        ((∀ p ∈ ps, (Systems.GSLTCalculus.signature definition).Provable p) →
          (Systems.GSLTCalculus.signature definition).Provable c)
  | [], c => by
      simp [encodeHornF, gsltHenkinModel_models_encodeJudgment]
  | p :: ps, c => by
      rw [encodeHornF, standard_models_impFormula _ (gsltHenkinModel_fullDomains definition),
        gsltHenkinModel_models_encodeJudgment, gsltHenkinModel_models_encodeHorn definition ps c]
      constructor
      · intro h hall
        exact h (hall p List.mem_cons_self) fun q hq => hall q (List.mem_cons_of_mem _ hq)
      · intro h hp hps
        exact h fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hp) (hps q)

/-- Closed HOL target formula for `encodeRuleAxiom ri ps c`. -/
def encodeRuleAxiomF (ri : InferenceChecker.RuleInstance)
    (ps : List Pattern) (c : Pattern) : HOL.ClosedFormula Symbol :=
  .eq (.eq (encodeRuleInstanceF ri) (encodeRuleInstanceF ri)) (encodeHornF ps c)

theorem encodeRuleAxiom_translates (ri : InferenceChecker.RuleInstance)
    (ps : List Pattern) (c : Pattern) :
    Translates [] (encodeRuleAxiom ri ps c).concl.term .prop (encodeRuleAxiomF ri ps c) :=
  .equalityApp (equalityOperand?_equality _) Ty.toHOL_bool
    (.equalityApp (equalityOperand?_equality _) instTy_toHOL
      (encodeRuleInstance_translates ri) (encodeRuleInstance_translates ri))
    (encodeHorn_translates ps c)

/-- Every valid grounded rule application of `definition` holds in `gsltHenkinModel definition`. -/
theorem gsltHenkinModel_models_encodeRuleAxiom {definition : ValidatedCalculusLanguageDef}
    {ri : InferenceChecker.RuleInstance} {ps : List Pattern} {c : Pattern}
    (happ : InferenceChecker.RuleApplication definition ri ps c) :
    (gsltHenkinModel definition).models (encodeRuleAxiomF ri ps c) := by
  change ((gsltHenkinModel definition).models
      (.eq (encodeRuleInstanceF ri) (encodeRuleInstanceF ri)) ↔
      (gsltHenkinModel definition).models (encodeHornF ps c))
  have hrefl : (gsltHenkinModel definition).models
      (.eq (encodeRuleInstanceF ri) (encodeRuleInstanceF ri)) := rfl
  rw [gsltHenkinModel_models_encodeHorn]
  refine ⟨fun _ hps => ?_, fun _ => hrefl⟩
  exact JudgmentDerivation.Signature.Provable.rule (Systems.GSLTCalculus.signature definition)
    ⟨ri, ps, happ⟩ fun i => hps _ (List.getElem_mem i.isLt)

/-! ### Variable-free substitution-closed background theory and anti-leakage reflection -/

/-- The compositional background theory generated by `gsltPolicy definition` (optionally
augmented with any ground variable-free closed classical tautology set `extra`). -/
def gsltBackgroundWith (definition : ValidatedCalculusLanguageDef)
    (extra : Sequent → Prop) : HOL.ClosedTheorySet Symbol :=
  { ψ | ∃ seq : Sequent, (gsltPolicy definition seq ∨ extra seq) ∧
        seq.hyp = ∅ ∧ DBTermGroundConst seq.concl.term ∧
        TranslatesCompositionally [] seq.concl.term .prop ψ }

/-- Background theory for pure `gsltPolicy definition`. -/
abbrev gsltBackground (definition : ValidatedCalculusLanguageDef) : HOL.ClosedTheorySet Symbol :=
  gsltBackgroundWith definition (fun _ => False)

theorem gsltBackgroundWith_variableFreeSubstitutionClosed
    (definition : ValidatedCalculusLanguageDef) (extra : Sequent → Prop) :
    VariableFreeSubstitutionClosed (gsltBackgroundWith definition extra) where
  variableFree := by
    rintro ψ ⟨seq, _, _, hground, htrans⟩ sourceVar
    exact htrans.noConstOccurrence sourceVar hground.not_freeOccurrence
  substitutionClosed := by
    rintro substitution ψ ⟨seq, hpol, hhyp, hground, htrans⟩
    refine ⟨seq, hpol, hhyp, hground, ?_⟩
    have happ := htrans.applyDB substitution
    rw [hground.applyDB_eq_self substitution.raw] at happ
    exact happ

/-- **Conservative reflection for OpenTheory under any ground classical extension `extra`**:
if every axiom in `extra` is hypothesis-free, variable-free, type-variable-free, and valid
in `gsltHenkinModel definition`, then even the full OpenTheory primitive kernel derives
`encodeSequent pat` ONLY when the GSLT calculus derives `pat`. -/
theorem openTheory_reflects_gslt_with {definition : ValidatedCalculusLanguageDef}
    {extra : Sequent → Prop}
    (hextra_hyp : ∀ seq, extra seq → seq.hyp = ∅)
    (hextra_ground : ∀ seq, extra seq → DBTermGroundConst seq.concl.term)
    (hextra_models : ∀ seq, extra seq →
      ∃ φ, Translates [] seq.concl.term .prop φ ∧ (gsltHenkinModel definition).models φ)
    {th : Theorem} {pat : Pattern}
    (hder : Derives (PolicyPrimitiveRule (fun s => gsltPolicy definition s ∨ extra s)) th)
    (hseq : th.sequent = encodeSequent pat) :
    (Systems.GSLTCalculus.signature definition).Provable pat := by
  let Θ := gsltBackgroundWith definition extra
  have hbg : VariableFreeSubstitutionClosed Θ :=
    gsltBackgroundWith_variableFreeSubstitutionClosed definition extra
  have hpol : ∀ seq, (gsltPolicy definition seq ∨ extra seq) → TranslatedProvable Θ seq := by
    intro seq hmem
    rw [translatedProvable_iff_compositionallyProvable]
    rcases hmem with ⟨ri, ps, c, happ, rfl⟩ | he
    · obtain ⟨φc, hφc⟩ := (encodeRuleAxiom_translates ri ps c).exists_compositional
      refine ⟨φc, hφc, HOL.ClosedTheorySet.provable_of_mem (Or.inl ?_)⟩
      exact ⟨encodeRuleAxiom ri ps c, Or.inl ⟨ri, ps, c, happ, rfl⟩, rfl,
        dbTermGroundConst_encodeRuleAxiom ri ps c, hφc⟩
    · obtain ⟨φ, hφ, _⟩ := hextra_models seq he
      obtain ⟨φc, hφc⟩ := hφ.exists_compositional
      refine ⟨φc, hφc, HOL.ClosedTheorySet.provable_of_mem (Or.inl ?_)⟩
      exact ⟨seq, Or.inr he, hextra_hyp seq he, hextra_ground seq he, hφc⟩
  have hM : ∀ ψ ∈ Θ, (gsltHenkinModel definition).models ψ := by
    rintro ψ ⟨seq, hmem, _, _, hcomp⟩
    rcases hmem with ⟨ri, ps, c, happ, rfl⟩ | he
    · exact models_of_denote_eq (gsltHenkinModel definition)
        (fun ρ => (encodeRuleAxiom_translates ri ps c).denote_eq_compositional hcomp
          (gsltHenkinModel definition) (gsltHenkinModel_fullDomains definition) ρ)
        (gsltHenkinModel_models_encodeRuleAxiom happ)
    · obtain ⟨φ, hdir, hholds⟩ := hextra_models seq he
      exact models_of_denote_eq (gsltHenkinModel definition)
        (fun ρ => hdir.denote_eq_compositional hcomp
          (gsltHenkinModel definition) (gsltHenkinModel_fullDomains definition) ρ)
        hholds
  have haxioms : ∀ tagged ∈ th.axioms, TranslatedProvable Θ tagged := fun tagged hmem =>
    hpol tagged (derives_only_authorized_axioms _ hder tagged hmem)
  obtain ⟨φ, hφ, hholds⟩ := derives_models hbg hder haxioms
    (gsltHenkinModel definition) (gsltHenkinModel_functionsRespectEqv definition) hM
  rw [hseq] at hφ hholds
  have hφeq : φ = encodeJudgmentF pat := hφ.unique_eq (encodeJudgment_translates pat)
  subst hφeq
  refine (gsltHenkinModel_models_encodeJudgment definition pat).mp (hholds ?_)
  rintro ψ ⟨term, hterm, _⟩
  exact absurd hterm (Finset.notMem_empty _)

/-- **Conservative reflection for OpenTheory (`PolicyPrimitiveRule`)**. -/
theorem openTheory_reflects_gslt {definition : ValidatedCalculusLanguageDef}
    {th : Theorem} {pat : Pattern}
    (hder : Derives (PolicyPrimitiveRule (gsltPolicy definition)) th)
    (hseq : th.sequent = encodeSequent pat) :
    (Systems.GSLTCalculus.signature definition).Provable pat := by
  have hmono : Derives (PolicyPrimitiveRule (fun s => gsltPolicy definition s ∨ False)) th := by
    refine Derives.mono (fun ps out hrule => ?_) hder
    obtain ⟨req, hps, hallow, hstep⟩ := hrule
    refine ⟨req, hps, ?_, hstep⟩
    cases req with
    | core r =>
        cases r with
        | «axiom» _ => exact Or.inl hallow
        | assume _ => exact hallow
        | refl _ => exact hallow
        | app _ _ => exact ⟨fun s hs => Or.inl (hallow.1 s hs), fun s hs => Or.inl (hallow.2 s hs)⟩
        | deductAntisym _ _ =>
            exact ⟨fun s hs => Or.inl (hallow.1 s hs), fun s hs => Or.inl (hallow.2 s hs)⟩
        | eqMp _ _ =>
            exact ⟨fun s hs => Or.inl (hallow.1 s hs), fun s hs => Or.inl (hallow.2 s hs)⟩
    | binding r =>
        cases r with
        | abs _ _ => exact fun s hs => Or.inl (hallow s hs)
        | betaConv _ => exact hallow
    | subst _ _ => exact fun s hs => Or.inl (hallow s hs)
  exact openTheory_reflects_gslt_with (extra := fun _ => False)
    (fun _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h) hmono hseq

/-- **Conservative reflection for HOL Light (`HOLLight.Rule`)**:
even with all ten HOL Light primitive rules available, HOL Light derives
`⊢ GSLT_Derives (encodePattern pat)` ONLY when the GSLT calculus derives `pat`. -/
theorem holLight_reflects_gslt {definition : ValidatedCalculusLanguageDef}
    {th : Theorem} {pat : Pattern}
    (hder : Derives (Rule (gsltPolicy definition)) th)
    (hseq : th.sequent = encodeSequent pat) :
    (Systems.GSLTCalculus.signature definition).Provable pat :=
  openTheory_reflects_gslt (derives_shared (gsltPolicy definition) hder) hseq

/-! ### Classical excluded middle added to HOL Light does not leak into GSLT -/

/-- Classical excluded middle as a hypothesis-free HOL Light axiom sequent `⊢ ∀p. p ∨ ¬p`. -/
def excludedMiddleSequent : Sequent := ⟨∅, ExcludedMiddle.excludedMiddleTerm⟩

/-- `gsltPolicy definition` augmented with classical excluded middle `∀p. p ∨ ¬p`. -/
def gsltClassicalPolicy (definition : ValidatedCalculusLanguageDef) : AxiomPolicy :=
  fun s => gsltPolicy definition s ∨ s = excludedMiddleSequent

theorem dbTermGroundConst_excludedMiddleDB :
    DBTermGroundConst ExcludedMiddle.excludedMiddleDB := by
  have hboolFn : TyNoVars (.function Ty.bool Ty.bool) := tyNoVars_function tyNoVars_bool tyNoVars_bool
  have hboolBin : TyNoVars ExcludedMiddle.boolBinaryTy := tyNoVars_function tyNoVars_bool hboolFn
  have hboolBinPred : TyNoVars (.function ExcludedMiddle.boolBinaryTy Ty.bool) :=
    tyNoVars_function hboolBin tyNoVars_bool
  have hforall : DBTermGroundConst (ExcludedMiddle.forallDB Ty.bool) :=
    ⟨hboolFn, dbTermGroundConst_equalityDB hboolFn trivial ⟨tyNoVars_bool, dbTermGroundConst_truthDB⟩⟩
  have hand : DBTermGroundConst ExcludedMiddle.andDB :=
    ⟨tyNoVars_bool, tyNoVars_bool, dbTermGroundConst_equalityDB hboolBinPred
      ⟨hboolBin, ⟨trivial, trivial⟩, trivial⟩
      ⟨hboolBin, ⟨trivial, dbTermGroundConst_truthDB⟩, dbTermGroundConst_truthDB⟩⟩
  have himp : DBTermGroundConst ExcludedMiddle.impDB :=
    ⟨tyNoVars_bool, tyNoVars_bool, dbTermGroundConst_equalityDB tyNoVars_bool
      ⟨⟨hand, trivial⟩, trivial⟩ trivial⟩
  have hfalsity : DBTermGroundConst ExcludedMiddle.falsityDefinitionDB :=
    ⟨hforall, ⟨tyNoVars_bool, trivial⟩⟩
  have hnot : DBTermGroundConst ExcludedMiddle.notDB :=
    ⟨tyNoVars_bool, ⟨⟨himp, trivial⟩, hfalsity⟩⟩
  have hor : DBTermGroundConst ExcludedMiddle.orDB :=
    ⟨tyNoVars_bool, tyNoVars_bool, ⟨hforall, ⟨tyNoVars_bool,
      ⟨⟨himp, ⟨⟨himp, trivial⟩, trivial⟩⟩, ⟨⟨himp, ⟨⟨himp, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩
  exact ⟨hforall, ⟨tyNoVars_bool, ⟨⟨hor, trivial⟩, ⟨hnot, trivial⟩⟩⟩⟩

theorem standard_models_excludedMiddleDefinition
    (M : HOL.HenkinModel.{0, 0, 0} AtomicTy Symbol) (full : M.FullDomains) :
    M.models (ExcludedMiddle.excludedMiddleDefinition (Γ := [])) := by
  have hext : M.FunctionsRespectEqv := HOL.HenkinModel.functionsRespectEqv_of_fullDomains _ full
  have hprim : M.models (.all (.or (.var .vz) (.not (.var .vz))) : HOL.ClosedFormula Symbol) := by
    intro p _
    exact Classical.em p.down
  have hderiv : HOL.ExtDerivation Symbol
      [.all (.or (.var .vz) (.not (.var .vz)))]
      (ExcludedMiddle.excludedMiddleDefinition (Γ := [])) := by
    unfold ExcludedMiddle.excludedMiddleDefinition
    refine ExcludedMiddle.forall_iff.mpr (.allI ?_)
    have hbeta := ExcludedMiddle.beta_weaken_lam_var (Γ := [])
      (Δ := HOL.weakenHyps (σ := .prop)
        [(.all (.or (.var .vz) (.not (.var .vz))) : HOL.ClosedFormula Symbol)])
      (.app (.app ExcludedMiddle.orTerm (.var .vz)) (.app ExcludedMiddle.notTerm (.var .vz)))
    refine HOL.ExtDerivation.eqProp_mp_right hbeta ?_
    refine ExcludedMiddle.or_iff.mpr ?_
    have hinst := HOL.ExtDerivation.allE (.var .vz)
      (ExcludedMiddle.extDerivation_weaken (σ := .prop)
        (.hyp (Δ := [(.all (.or (.var .vz) (.not (.var .vz))) : HOL.ClosedFormula Symbol)])
          List.mem_cons_self))
    refine HOL.ExtDerivation.orE hinst (.orIL (.hyp List.mem_cons_self)) ?_
    exact .orIR (ExcludedMiddle.not_iff.mpr (.hyp List.mem_cons_self))
  exact HOL.Soundness.extDerivation_sound hderiv hext
    (fun v => nomatch v)
    (by
      intro ψ hψ
      simp only [List.mem_singleton] at hψ
      subst hψ
      exact hprim)

/-- **Anti-leakage even under full classical OpenTheory kernel**: adding classical excluded
middle `⊢ ∀p. p ∨ ¬p` to `gsltPolicy definition` STILL derives `encodeSequent pat` ONLY when
the GSLT calculus itself proves `pat`. -/
theorem classical_em_does_not_leak_openTheory {definition : ValidatedCalculusLanguageDef}
    {th : Theorem} {pat : Pattern}
    (hder : Derives (PolicyPrimitiveRule (gsltClassicalPolicy definition)) th)
    (hseq : th.sequent = encodeSequent pat) :
    (Systems.GSLTCalculus.signature definition).Provable pat := by
  refine openTheory_reflects_gslt_with (extra := fun s => s = excludedMiddleSequent) ?_ ?_ ?_
    hder hseq
  · intro seq heq; subst heq; rfl
  · intro seq heq; subst heq; exact dbTermGroundConst_excludedMiddleDB
  · intro seq heq
    subst heq
    exact ⟨ExcludedMiddle.excludedMiddleDefinition,
      ExcludedMiddle.excludedMiddleDB_translates [],
      standard_models_excludedMiddleDefinition (gsltHenkinModel definition)
        (gsltHenkinModel_fullDomains definition)⟩

/-- **Anti-leakage even under full classical HOL Light**: adding classical excluded middle
`⊢ ∀p. p ∨ ¬p` to `gsltPolicy definition` STILL derives `encodeSequent pat` ONLY when the
GSLT calculus itself proves `pat`. -/
theorem classical_em_does_not_leak {definition : ValidatedCalculusLanguageDef}
    {th : Theorem} {pat : Pattern}
    (hder : Derives (Rule (gsltClassicalPolicy definition)) th)
    (hseq : th.sequent = encodeSequent pat) :
    (Systems.GSLTCalculus.signature definition).Provable pat :=
  classical_em_does_not_leak_openTheory (derives_shared (gsltClassicalPolicy definition) hder) hseq

/-! ## Section 4: Primitive HOL Light modus ponens, `HOLLight.QDag` compilation, and shared DAG export -/

/-! ### Helper lemmas for one-step HOL Light replay and Q-DAG evaluation -/

abbrev HOLMemory := Mettapedia.Languages.HOLLight.QDag.Memory
abbrev HOLComponent (policy : AxiomPolicy) [DecidablePred policy] :=
  Mettapedia.Languages.HOLLight.QDag.Component policy
abbrev HOLYields (policy : AxiomPolicy) [DecidablePred policy] :=
  Mettapedia.Languages.HOLLight.QDag.Yields policy

theorem evaluate_qdagNode {policy : AxiomPolicy} [DecidablePred policy]
    {m : HOLMemory} {req : RuleRequest} {out : Theorem}
    {children : List (HOLComponent policy)} {premises : List Theorem}
    (hchildren : Tree.arguments (Authority.interpret (ruleWitness policy)) m.bank children =
      some premises)
    (hprem : req.premises = premises)
    (hsem : req.Semantics policy out) :
    Authority.evaluate (ruleWitness policy) m (.node () (req, out) children) = some (out, m) := by
  have hinst : (ruleWitness policy).isInstance req premises out = true :=
    (RuleRequest.isInstance_eq_true_iff policy req premises out).mpr ⟨hprem, hsem⟩
  rw [Authority.evaluate, Tree.postorder]
  have hmean : (Tree.node () (req, out) children : HOLComponent policy).meaning
      (Authority.interpret (ruleWitness policy)) m.bank = some out := by
    change (Tree.arguments (Authority.interpret (ruleWitness policy)) m.bank children).bind
        (Authority.interpret (ruleWitness policy) (req, out)) = some out
    rw [hchildren]
    simp [Authority.interpret, hinst]
  rw [hmean]
  rfl

theorem meaning_of_evaluate {policy : AxiomPolicy} [DecidablePred policy]
    {m : HOLMemory} {t : HOLComponent policy} {out : Theorem}
    (h : Authority.evaluate (ruleWitness policy) m t = some (out, m)) :
    t.meaning (Authority.interpret (ruleWitness policy)) m.bank = some out := by
  rw [Authority.evaluate, Tree.postorder] at h
  cases hm : t.meaning (Authority.interpret (ruleWitness policy)) m.bank with
  | none => simp [hm] at h
  | some a =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1]

theorem evaluate_of_meaning {policy : AxiomPolicy} [DecidablePred policy]
    {m : HOLMemory} {t : HOLComponent policy} {out : Theorem}
    (h : t.meaning (Authority.interpret (ruleWitness policy)) m.bank = some out) :
    Authority.evaluate (ruleWitness policy) m t = some (out, m) := by
  rw [Authority.evaluate, Tree.postorder, h]
  rfl

theorem qdagNode_meaning {policy : AxiomPolicy} [DecidablePred policy]
    {b : Unit → Bank Theorem} {req : RuleRequest} {out : Theorem}
    {children : List (HOLComponent policy)} {premises : List Theorem}
    (hchildren : Tree.arguments (Authority.interpret (ruleWitness policy)) b children =
      some premises)
    (hprem : req.premises = premises)
    (hsem : req.Semantics policy out) :
    (Tree.node () (req, out) children : HOLComponent policy).meaning
      (Authority.interpret (ruleWitness policy)) b = some out := by
  have hinst : (ruleWitness policy).isInstance req premises out = true :=
    (RuleRequest.isInstance_eq_true_iff policy req premises out).mpr ⟨hprem, hsem⟩
  change (Tree.arguments (Authority.interpret (ruleWitness policy)) b children).bind
      (Authority.interpret (ruleWitness policy) (req, out)) = some out
  rw [hchildren]
  simp [Authority.interpret, hinst]

theorem qdagInf_meaning {policy : AxiomPolicy} [DecidablePred policy]
    {b : Unit → Bank Theorem} {req : InferenceRequest} {out : Theorem}
    {children : List (HOLComponent policy)}
    (hchildren : Tree.arguments (Authority.interpret (ruleWitness policy)) b children =
      some req.premises)
    (hsem : req.Semantics out) :
    (Tree.node () (RuleRequest.inference req, out) children : HOLComponent policy).meaning
      (Authority.interpret (ruleWitness policy)) b = some out :=
  qdagNode_meaning (req := .inference req) hchildren rfl hsem

theorem qdagInf0_meaning {policy : AxiomPolicy} [DecidablePred policy]
    {b : Unit → Bank Theorem} {req : InferenceRequest} {out : Theorem}
    (hprem : req.premises = []) (hsem : req.Semantics out) :
    (Tree.node () (RuleRequest.inference req, out) [] : HOLComponent policy).meaning
      (Authority.interpret (ruleWitness policy)) b = some out :=
  qdagInf_meaning (children := []) (by rw [hprem]; rfl) hsem

theorem qdagInf1_meaning {policy : AxiomPolicy} [DecidablePred policy]
    {b : Unit → Bank Theorem} {req : InferenceRequest} {out th1 : Theorem}
    {c1 : HOLComponent policy}
    (h1 : c1.meaning (Authority.interpret (ruleWitness policy)) b = some th1)
    (hprem : req.premises = [th1]) (hsem : req.Semantics out) :
    (Tree.node () (RuleRequest.inference req, out) [c1] : HOLComponent policy).meaning
      (Authority.interpret (ruleWitness policy)) b = some out :=
  qdagInf_meaning (children := [c1]) (by rw [hprem]; simp [Tree.arguments, h1]) hsem

theorem qdagInf2_meaning {policy : AxiomPolicy} [DecidablePred policy]
    {b : Unit → Bank Theorem} {req : InferenceRequest} {out th1 th2 : Theorem}
    {c1 c2 : HOLComponent policy}
    (h1 : c1.meaning (Authority.interpret (ruleWitness policy)) b = some th1)
    (h2 : c2.meaning (Authority.interpret (ruleWitness policy)) b = some th2)
    (hprem : req.premises = [th1, th2]) (hsem : req.Semantics out) :
    (Tree.node () (RuleRequest.inference req, out) [c1, c2] : HOLComponent policy).meaning
      (Authority.interpret (ruleWitness policy)) b = some out :=
  qdagInf_meaning (children := [c1, c2]) (by rw [hprem]; simp [Tree.arguments, h1, h2]) hsem

private theorem array_getElem?_push_eq {α : Type} (a : Array α) (x : α) (n : Nat)
    (hn : a.size = n) : (a.push x)[n]? = some x := by
  rw [Array.getElem?_push, ite_eq_left hn.symm]

private theorem array_getElem?_push_lt {α : Type} (a : Array α) (x : α) (i : Nat)
    (hi : i < a.size) : (a.push x)[i]? = a[i]? := by
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hi)]

private theorem replayFrom_cons_eq {J O : Type} {rules : List J → J → Prop}
    (w : RuleWitness.{0, 0} rules) {c c1 c2 : Array J}
    {n : DerivationGraph.Node J w.W O} {ns : List (DerivationGraph.Node J w.W O)}
    (h1 : n.replay w c = some c1) (h2 : DerivationGraph.replayFrom w c1 ns = some c2) :
    DerivationGraph.replayFrom w c (n :: ns) = some c2 := by
  simp [DerivationGraph.replayFrom, h1, h2]

theorem receipt_replay_step {policy : AxiomPolicy} [DecidablePred policy]
    {cache : Array Theorem} {node : ProofExecution.Receipt}
    (hlookup : DerivationGraph.lookupPremises cache node.parents = some node.witness.premises)
    (hsem : node.witness.Semantics policy node.conclusion) :
    node.replay (ruleWitness policy) cache = some (cache.push node.conclusion) := by
  refine (DerivationGraph.Node.replay_eq_some_iff (ruleWitness policy) cache _ node).mpr ?_
  exact ⟨node.witness.premises, hlookup,
    (RuleRequest.isInstance_eq_true_iff policy _ _ _).mpr ⟨rfl, hsem⟩, rfl⟩

/-! ### Reusable primitive HOL Light inference step builders -/

/-- Canonical equality constant `(= : ty → ty → bool)`. -/
def eqConstCanonical (ty : Ty) : CanonicalTerm :=
  ⟨.const Const.equality (Ty.equality ty), Ty.equality ty, by simp⟩

/-- Canonical partially applied equality `(=) u : u.ty → bool`. -/
def eqAppLeftCanonical (u : CanonicalTerm) : CanonicalTerm :=
  ⟨.app (.const Const.equality (Ty.equality u.ty)) u.term, .function u.ty Ty.bool, by
    simp [Ty.equality, u.checked]⟩

/-- Symmetry target theorem `A ⊢ v = u` derived from `A ⊢ u = v`. -/
def symTheorem (th : Theorem) (u v : CanonicalTerm) (hty : u.ty = v.ty) : Theorem :=
  Theorem.unionResult
    (Theorem.unionResult
      (Theorem.unionResult (Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType
        (eqConstCanonical u.ty) (eqConstCanonical u.ty) rfl)) th
        (∅ ∪ th.sequent.hyp)
        (CanonicalTerm.equalityOfSameType (eqAppLeftCanonical u) (eqAppLeftCanonical v)
          (by simp [eqAppLeftCanonical, hty])))
      (Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType u u rfl))
      ((∅ ∪ th.sequent.hyp) ∪ ∅)
      (CanonicalTerm.equalityOfSameType
        (CanonicalTerm.equalityOfSameType u u rfl)
        (CanonicalTerm.equalityOfSameType v u hty.symm) rfl))
    (Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType u u rfl))
    (((∅ ∪ th.sequent.hyp) ∪ ∅) ∪ ∅)
    (CanonicalTerm.equalityOfSameType v u hty.symm)

theorem symTheorem_axioms (th : Theorem) (u v : CanonicalTerm) (hty : u.ty = v.ty) :
    (symTheorem th u v hty).axioms = th.axioms := by
  simp [symTheorem, Theorem.unionResult, Theorem.emptyResult]

theorem symTheorem_sequent (th : Theorem) (u v : CanonicalTerm) (hty : u.ty = v.ty) :
    (symTheorem th u v hty).sequent =
      ⟨th.sequent.hyp, CanonicalTerm.equalityOfSameType v u hty.symm⟩ := by
  apply Sequent.ext
  · simp [symTheorem, Theorem.unionResult, Theorem.emptyResult]
  · rfl

/-- Build the 5-step symmetry `Component` for `th : A ⊢ u = v`. -/
def symComponent {policy : AxiomPolicy} [DecidablePred policy]
    (th : Theorem) (u v : CanonicalTerm) (hty : u.ty = v.ty)
    (cTh : HOLComponent policy) : HOLComponent policy :=
  let eqC := eqConstCanonical u.ty
  let thReflEq := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType eqC eqC rfl)
  let cReflEq : HOLComponent policy :=
    .node () (.inference (.refl eqC), thReflEq) []
  let thEqUV := Theorem.unionResult thReflEq th (∅ ∪ th.sequent.hyp)
    (CanonicalTerm.equalityOfSameType (eqAppLeftCanonical u) (eqAppLeftCanonical v)
      (by simp [eqAppLeftCanonical, hty]))
  let cEqUV : HOLComponent policy :=
    .node () (.inference (.mkComb thReflEq th), thEqUV) [cReflEq, cTh]
  let thReflU := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType u u rfl)
  let cReflU : HOLComponent policy :=
    .node () (.inference (.refl u), thReflU) []
  let thEqEq := Theorem.unionResult thEqUV thReflU ((∅ ∪ th.sequent.hyp) ∪ ∅)
    (CanonicalTerm.equalityOfSameType
      (CanonicalTerm.equalityOfSameType u u rfl)
      (CanonicalTerm.equalityOfSameType v u hty.symm) rfl)
  let cEqEq : HOLComponent policy :=
    .node () (.inference (.mkComb thEqUV thReflU), thEqEq) [cEqUV, cReflU]
  .node () (.inference (.eqMp thEqEq thReflU), symTheorem th u v hty) [cEqEq, cReflU]

theorem symComponent_meaning {policy : AxiomPolicy} [DecidablePred policy]
    {b : Unit → Bank Theorem} {th : Theorem} {u v : CanonicalTerm} {hty : u.ty = v.ty}
    {cTh : HOLComponent policy}
    (hview : th.sequent.concl = CanonicalTerm.equalityOfSameType u v hty)
    (hTh : cTh.meaning (Authority.interpret (ruleWitness policy)) b = some th) :
    (symComponent th u v hty cTh).meaning (Authority.interpret (ruleWitness policy)) b =
      some (symTheorem th u v hty) := by
  let eqC := eqConstCanonical u.ty
  let thReflEq := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType eqC eqC rfl)
  let cReflEq : HOLComponent policy := .node () (.inference (.refl eqC), thReflEq) []
  let thEqUV := Theorem.unionResult thReflEq th (∅ ∪ th.sequent.hyp)
    (CanonicalTerm.equalityOfSameType (eqAppLeftCanonical u) (eqAppLeftCanonical v)
      (by simp [eqAppLeftCanonical, hty]))
  let cEqUV : HOLComponent policy := .node () (.inference (.mkComb thReflEq th), thEqUV) [cReflEq, cTh]
  let thReflU := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType u u rfl)
  let cReflU : HOLComponent policy := .node () (.inference (.refl u), thReflU) []
  let thEqEq := Theorem.unionResult thEqUV thReflU ((∅ ∪ th.sequent.hyp) ∪ ∅)
    (CanonicalTerm.equalityOfSameType
      (CanonicalTerm.equalityOfSameType u u rfl)
      (CanonicalTerm.equalityOfSameType v u hty.symm) rfl)
  let cEqEq : HOLComponent policy :=
    .node () (.inference (.mkComb thEqUV thReflU), thEqEq) [cEqUV, cReflU]
  have h1 : cReflEq.meaning (Authority.interpret (ruleWitness policy)) b = some thReflEq :=
    qdagInf0_meaning rfl ⟨_, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩
  have h2 : cEqUV.meaning (Authority.interpret (ruleWitness policy)) b = some thEqUV := by
    refine qdagInf2_meaning h1 hTh rfl ?_
    refine ⟨eqC, eqC, u, v, eqAppLeftCanonical u, eqAppLeftCanonical v, _,
      ⟨rfl, rfl⟩, ⟨hty, by rw [hview]; rfl⟩,
      ⟨u.ty, .function u.ty Ty.bool, Ty.destFunction?_function _ _, rfl, rfl⟩,
      ⟨u.ty, .function u.ty Ty.bool, Ty.destFunction?_function _ _, hty, by
        simp [eqAppLeftCanonical, eqC, eqConstCanonical, hty]⟩,
      CanonicalTerm.equalityOfSameType_semantics (eqAppLeftCanonical u) (eqAppLeftCanonical v)
        (by simp [eqAppLeftCanonical, hty]), ⟨rfl, rfl, rfl⟩⟩
  have h3 : cReflU.meaning (Authority.interpret (ruleWitness policy)) b = some thReflU :=
    qdagInf0_meaning rfl ⟨_, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩
  have h4 : cEqEq.meaning (Authority.interpret (ruleWitness policy)) b = some thEqEq := by
    refine qdagInf2_meaning h2 h3 rfl ?_
    refine ⟨eqAppLeftCanonical u, eqAppLeftCanonical v, u, u,
      CanonicalTerm.equalityOfSameType u u rfl, CanonicalTerm.equalityOfSameType v u hty.symm, _,
      ⟨by simp [eqAppLeftCanonical, hty], rfl⟩, ⟨rfl, rfl⟩,
      ⟨u.ty, Ty.bool, Ty.destFunction?_function _ _, rfl, rfl⟩,
      ⟨v.ty, Ty.bool, Ty.destFunction?_function _ _, hty.symm, rfl⟩,
      CanonicalTerm.equalityOfSameType_semantics
        (CanonicalTerm.equalityOfSameType u u rfl)
        (CanonicalTerm.equalityOfSameType v u hty.symm) rfl, ⟨rfl, rfl, rfl⟩⟩
  refine qdagInf2_meaning h4 h3 rfl ?_
  exact ⟨CanonicalTerm.equalityOfSameType u u rfl, CanonicalTerm.equalityOfSameType v u hty.symm,
    ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩⟩

/-- Emit 5 `ProofExecution.Receipt`s proving `symTheorem th u v hty` from `th` at `thIdx`
when the current cache size is `base`. Result is at index `base + 4`. -/
def symReceipts (origin : ProofExecution.Origin) (th : Theorem) (thIdx base : Nat)
    (u v : CanonicalTerm) (hty : u.ty = v.ty) : List ProofExecution.Receipt :=
  let eqC := eqConstCanonical u.ty
  let thReflEq := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType eqC eqC rfl)
  let thEqUV := Theorem.unionResult thReflEq th (∅ ∪ th.sequent.hyp)
    (CanonicalTerm.equalityOfSameType (eqAppLeftCanonical u) (eqAppLeftCanonical v)
      (by simp [eqAppLeftCanonical, hty]))
  let thReflU := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType u u rfl)
  let thEqEq := Theorem.unionResult thEqUV thReflU ((∅ ∪ th.sequent.hyp) ∪ ∅)
    (CanonicalTerm.equalityOfSameType
      (CanonicalTerm.equalityOfSameType u u rfl)
      (CanonicalTerm.equalityOfSameType v u hty.symm) rfl)
  [ ⟨thReflEq, .inference (.refl eqC), [], origin⟩
  , ⟨thEqUV, .inference (.mkComb thReflEq th), [base, thIdx], origin⟩
  , ⟨thReflU, .inference (.refl u), [], origin⟩
  , ⟨thEqEq, .inference (.mkComb thEqUV thReflU), [base + 1, base + 2], origin⟩
  , ⟨symTheorem th u v hty, .inference (.eqMp thEqEq thReflU), [base + 3, base + 2], origin⟩ ]

theorem symReceipts_replay {policy : AxiomPolicy} [DecidablePred policy]
    (origin : ProofExecution.Origin) (cache : Array Theorem)
    {th : Theorem} {thIdx : Nat} {u v : CanonicalTerm} {hty : u.ty = v.ty}
    (hfound : cache[thIdx]? = some th)
    (hview : th.sequent.concl = CanonicalTerm.equalityOfSameType u v hty) :
    ∃ next,
      DerivationGraph.replayFrom (ruleWitness policy) cache
        (symReceipts origin th thIdx cache.size u v hty) = some next ∧
      next.size = cache.size + 5 ∧
      next[cache.size + 4]? = some (symTheorem th u v hty) ∧
      ∀ i < cache.size, next[i]? = cache[i]? := by
  let eqC := eqConstCanonical u.ty
  let thReflEq := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType eqC eqC rfl)
  let thEqUV := Theorem.unionResult thReflEq th (∅ ∪ th.sequent.hyp)
    (CanonicalTerm.equalityOfSameType (eqAppLeftCanonical u) (eqAppLeftCanonical v)
      (by simp [eqAppLeftCanonical, hty]))
  let thReflU := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType u u rfl)
  let thEqEq := Theorem.unionResult thEqUV thReflU ((∅ ∪ th.sequent.hyp) ∪ ∅)
    (CanonicalTerm.equalityOfSameType
      (CanonicalTerm.equalityOfSameType u u rfl)
      (CanonicalTerm.equalityOfSameType v u hty.symm) rfl)
  let c1 := cache.push thReflEq
  let c2 := c1.push thEqUV
  let c3 := c2.push thReflU
  let c4 := c3.push thEqEq
  let c5 := c4.push (symTheorem th u v hty)
  have hlt : thIdx < cache.size := (Array.getElem?_eq_some_iff.mp hfound).1
  have hr1 : (⟨thReflEq, .inference (.refl eqC), [], origin⟩ : ProofExecution.Receipt).replay
      (ruleWitness policy) cache = some c1 :=
    receipt_replay_step rfl ⟨_, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩
  have h1_base : c1[cache.size]? = some thReflEq := by simp [c1]
  have h1_th : c1[thIdx]? = some th := by
    rw [show c1 = cache.push thReflEq from rfl, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hlt)]
    exact hfound
  have hr2 : (⟨thEqUV, .inference (.mkComb thReflEq th), [cache.size, thIdx], origin⟩ :
      ProofExecution.Receipt).replay (ruleWitness policy) c1 = some c2 := by
    refine receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, h1_base, h1_th, RuleRequest.premises,
        InferenceRequest.premises]) ?_
    exact ⟨eqC, eqC, u, v, eqAppLeftCanonical u, eqAppLeftCanonical v, _,
      ⟨rfl, rfl⟩, ⟨hty, by rw [hview]; rfl⟩,
      ⟨u.ty, .function u.ty Ty.bool, Ty.destFunction?_function _ _, rfl, rfl⟩,
      ⟨u.ty, .function u.ty Ty.bool, Ty.destFunction?_function _ _, hty, by
        simp [eqAppLeftCanonical, eqC, eqConstCanonical, hty]⟩,
      CanonicalTerm.equalityOfSameType_semantics (eqAppLeftCanonical u) (eqAppLeftCanonical v)
        (by simp [eqAppLeftCanonical, hty]), ⟨rfl, rfl, rfl⟩⟩
  have hr3 : (⟨thReflU, .inference (.refl u), [], origin⟩ : ProofExecution.Receipt).replay
      (ruleWitness policy) c2 = some c3 :=
    receipt_replay_step rfl ⟨_, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩
  have h3_1 : c3[cache.size + 1]? = some thEqUV := by
    have hs1 : c1.size = cache.size + 1 := by simp [c1]
    have hs2 : c2.size = cache.size + 2 := by simp [c2, hs1]
    rw [show c3 = c2.push thReflU from rfl, Array.getElem?_push,
      ite_eq_right (by omega : cache.size + 1 ≠ c2.size)]
    rw [show c2 = c1.push thEqUV from rfl, Array.getElem?_push, ite_eq_left hs1.symm]
  have h3_2 : c3[cache.size + 2]? = some thReflU := by
    have hs2 : c2.size = cache.size + 2 := by simp [c2, c1]
    rw [show c3 = c2.push thReflU from rfl, Array.getElem?_push, ite_eq_left hs2.symm]
  have hr4 : (⟨thEqEq, .inference (.mkComb thEqUV thReflU), [cache.size + 1, cache.size + 2],
      origin⟩ : ProofExecution.Receipt).replay (ruleWitness policy) c3 = some c4 := by
    refine receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, h3_1, h3_2, RuleRequest.premises,
        InferenceRequest.premises]) ?_
    exact ⟨eqAppLeftCanonical u, eqAppLeftCanonical v, u, u,
      CanonicalTerm.equalityOfSameType u u rfl, CanonicalTerm.equalityOfSameType v u hty.symm, _,
      ⟨by simp [eqAppLeftCanonical, hty], rfl⟩, ⟨rfl, rfl⟩,
      ⟨u.ty, Ty.bool, Ty.destFunction?_function _ _, rfl, rfl⟩,
      ⟨v.ty, Ty.bool, Ty.destFunction?_function _ _, hty.symm, rfl⟩,
      CanonicalTerm.equalityOfSameType_semantics
        (CanonicalTerm.equalityOfSameType u u rfl)
        (CanonicalTerm.equalityOfSameType v u hty.symm) rfl, ⟨rfl, rfl, rfl⟩⟩
  have h4_3 : c4[cache.size + 3]? = some thEqEq := by
    have hs3 : c3.size = cache.size + 3 := by simp [c3, c2, c1]
    rw [show c4 = c3.push thEqEq from rfl, Array.getElem?_push, ite_eq_left hs3.symm]
  have h4_2 : c4[cache.size + 2]? = some thReflU := by
    have hs3 : c3.size = cache.size + 3 := by simp [c3, c2, c1]
    rw [show c4 = c3.push thEqEq from rfl, Array.getElem?_push,
      ite_eq_right (by omega : cache.size + 2 ≠ c3.size)]
    exact h3_2
  have hr5 : (⟨symTheorem th u v hty, .inference (.eqMp thEqEq thReflU),
      [cache.size + 3, cache.size + 2], origin⟩ : ProofExecution.Receipt).replay
      (ruleWitness policy) c4 = some c5 := by
    refine receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, h4_3, h4_2, RuleRequest.premises,
        InferenceRequest.premises]) ?_
    exact ⟨CanonicalTerm.equalityOfSameType u u rfl, CanonicalTerm.equalityOfSameType v u hty.symm,
      ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩⟩
  refine ⟨c5, ?_, by simp [c5, c4, c3, c2, c1], ?_, ?_⟩
  · exact replayFrom_cons_eq (ruleWitness policy) hr1 <|
      replayFrom_cons_eq (ruleWitness policy) hr2 <|
      replayFrom_cons_eq (ruleWitness policy) hr3 <|
      replayFrom_cons_eq (ruleWitness policy) hr4 <|
      replayFrom_cons_eq (ruleWitness policy) hr5 rfl
  · have hs4 : c4.size = cache.size + 4 := by simp [c4, c3, c2, c1]
    rw [show c5 = c4.push _ from rfl, Array.getElem?_push, ite_eq_left hs4.symm]
  · intro i hi
    simp only [c5, c4, c3, c2, c1, Array.getElem?_push, Array.size_push]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### The constant zero-axiom HOL Light modus-ponens theorem `thMP` -/

/-- Canonical free Boolean variable `a : bool`. -/
def aCanonical : CanonicalTerm := ⟨.free aVar, Ty.bool, by simp [aVar]⟩
/-- Canonical free Boolean variable `b : bool`. -/
def bCanonical : CanonicalTerm := ⟨.free bVar, Ty.bool, by simp [bVar]⟩
/-- Canonical free variable `g : bool → bool`. -/
def gCanonical : CanonicalTerm := ⟨.free gVar, .function Ty.bool Ty.bool, by simp [gVar]⟩
/-- Canonical free variable `x : bool`. -/
def xCanonical : CanonicalTerm := ⟨.free xVar, Ty.bool, by simp [xVar]⟩

/-- Checked `lhsImpFn := λg:bool→bool. g T = T`. -/
def lhsImpFnChecked : CheckedSourceTerm :=
  ⟨lhsImpFnSource, boolEndoPredTy, lhsImpFnSource_inferType⟩

/-- Canonical `lhsImpFn := λg:bool→bool. g T = T`. -/
def lhsImpFnCanonical : CanonicalTerm := lhsImpFnChecked.canonical

@[simp] theorem lhsImpFnCanonical_term : lhsImpFnCanonical.term = lhsImpFnDB :=
  lhsImpFnSource_toDB []

/-- Checked `rhsImpFn(a, b) := λg:bool→bool. g a = b`. -/
def rhsImpFnABChecked : CheckedSourceTerm :=
  ⟨rhsImpFnSource (.var aVar.name aVar.ty) (.var bVar.name bVar.ty), boolEndoPredTy,
    rhsImpFnSource_inferType (by simp [aVar]) (by simp [bVar])⟩

/-- Canonical `rhsImpFn(a, b) := λg:bool→bool. g a = b`. -/
def rhsImpFnABCanonical : CanonicalTerm := rhsImpFnABChecked.canonical

theorem rhsImpFnABCanonical_term :
    rhsImpFnABCanonical.term = rhsImpFnDB (.free aVar) (.free bVar) := by
  simp [rhsImpFnABCanonical, rhsImpFnABChecked, CheckedSourceTerm.canonical, rhsImpFnSource,
    rhsImpFnDB, eqSource_toDB, gVar, aVar, bVar, boundIndex, sourceVarSame, Name.global]

/-- Checked `imp(a, b)`. -/
def impABChecked : CheckedSourceTerm :=
  ⟨impSource (.var aVar.name aVar.ty) (.var bVar.name bVar.ty), Ty.bool,
    impSource_inferType (by simp [aVar]) (by simp [bVar])⟩

/-- Canonical `imp(a, b)`. -/
def impABCanonical : CanonicalTerm := impABChecked.canonical

theorem impABCanonical_term : impABCanonical.term = impDB' (.free aVar) (.free bVar) := by
  simp [impABCanonical, impABChecked, CheckedSourceTerm.canonical, impSource, impDB',
    eqSource_toDB, lhsImpFnSource_toDB, rhsImpFnSource, rhsImpFnDB, gVar, aVar, bVar,
    boundIndex, sourceVarSame, Name.global]

/-- Helper for canonical application of `f : d → c` to `arg : d`. -/
def mkAppCanonical (f arg : CanonicalTerm) {d c : Ty}
    (hf : f.ty = .function d c) (ha : arg.ty = d) : CanonicalTerm :=
  ⟨.app f.term arg.term, c, by simp [DBTerm.inferType, f.checked, arg.checked, hf, ha]⟩

/-- Checked trivial beta redex `(λx:bool. T) x`. -/
def betaConstXChecked : CheckedSourceTerm :=
  ⟨.app constTSource (.var xVar.name xVar.ty), Ty.bool, by
    simp [constTSource_inferType, xVar]⟩

/-- Checked trivial beta redex `(λg. g T = T) g`. -/
def betaLhsGChecked : CheckedSourceTerm :=
  ⟨.app lhsImpFnSource (.var gVar.name gVar.ty), Ty.bool, by
    simp [lhsImpFnSource_inferType, boolEndoPredTy, gVar]⟩

/-- Checked trivial beta redex `(λg. g a = b) g`. -/
def betaRhsGChecked : CheckedSourceTerm :=
  ⟨.app (rhsImpFnSource (.var aVar.name aVar.ty) (.var bVar.name bVar.ty))
    (.var gVar.name gVar.ty), Ty.bool, by
    have h := rhsImpFnSource_inferType (p := .var aVar.name aVar.ty)
      (q := .var bVar.name bVar.ty) (by simp [aVar]) (by simp [bVar])
    simp [h, boolEndoPredTy, gVar]⟩

-- Named intermediate canonical terms for `thMP`:
/-- `constT x`. -/
def constTXCanonical : CanonicalTerm := mkAppCanonical constTCanonical xCanonical rfl rfl
/-- `constT T`. -/
def constTTCanonical : CanonicalTerm := mkAppCanonical constTCanonical truthCanonical rfl rfl
/-- `constT a`. -/
def constTACanonical : CanonicalTerm := mkAppCanonical constTCanonical aCanonical rfl rfl
/-- `lhsImpFn g`. -/
def lhsGCanonical : CanonicalTerm := mkAppCanonical lhsImpFnCanonical gCanonical rfl rfl
/-- `g T = T`. -/
def gTEqTCanonical : CanonicalTerm :=
  CanonicalTerm.equalityOfSameType (mkAppCanonical gCanonical truthCanonical rfl rfl)
    truthCanonical rfl
/-- `lhsImpFn constT`. -/
def lhsConstTCanonical : CanonicalTerm := mkAppCanonical lhsImpFnCanonical constTCanonical rfl rfl
/-- `constT T = T`. -/
def constTTEqTCanonical : CanonicalTerm :=
  CanonicalTerm.equalityOfSameType constTTCanonical truthCanonical rfl
/-- `rhsImpFn(a, b) g`. -/
def rhsGCanonical : CanonicalTerm := mkAppCanonical rhsImpFnABCanonical gCanonical rfl rfl
/-- `g a = b`. -/
def gAEqBCanonical : CanonicalTerm :=
  CanonicalTerm.equalityOfSameType (mkAppCanonical gCanonical aCanonical rfl rfl) bCanonical rfl
/-- `rhsImpFn(a, b) constT`. -/
def rhsConstTCanonical : CanonicalTerm :=
  mkAppCanonical rhsImpFnABCanonical constTCanonical rfl rfl
/-- `constT a = b`. -/
def constTAEqBCanonical : CanonicalTerm :=
  CanonicalTerm.equalityOfSameType constTACanonical bCanonical rfl

private theorem betaConstXChecked_canonical :
    betaConstXChecked.canonical = constTXCanonical := by
  apply CanonicalTerm.ext_term
  simp [betaConstXChecked, constTXCanonical, mkAppCanonical, constTCanonical, constTChecked,
    xCanonical, CheckedSourceTerm.canonical, boundIndex]

private theorem betaLhsGChecked_canonical :
    betaLhsGChecked.canonical = lhsGCanonical := by
  apply CanonicalTerm.ext_term
  simp [betaLhsGChecked, lhsGCanonical, mkAppCanonical, lhsImpFnCanonical, lhsImpFnChecked,
    gCanonical, CheckedSourceTerm.canonical, boundIndex]

private theorem betaRhsGChecked_canonical :
    betaRhsGChecked.canonical = rhsGCanonical := by
  apply CanonicalTerm.ext_term
  simp [betaRhsGChecked, rhsGCanonical, mkAppCanonical, rhsImpFnABCanonical, rhsImpFnABChecked,
    gCanonical, CheckedSourceTerm.canonical, boundIndex]

/-- Maplet `[T / x]`. -/
def mapletTForX : List SourceSubstitution.TermMaplet :=
  [(truthChecked, .var xVar.name xVar.ty)]
/-- Maplet `[constT / g]`. -/
def mapletConstTForG : List SourceSubstitution.TermMaplet :=
  [(constTChecked, .var gVar.name gVar.ty)]
/-- Maplet `[a / x]`. -/
def mapletAForX : List SourceSubstitution.TermMaplet :=
  [(CheckedSourceTerm.ofVariable aVar, .var xVar.name xVar.ty)]

-- Named intermediate theorems of `thMP` (all with `axioms = ∅`):
/-- `∅ ⊢ T`. -/
def thT : Theorem := Theorem.emptyResult ∅ truthCanonical
/-- `∅ ⊢ constT x = T`. -/
def thBetaConstX : Theorem :=
  Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType constTXCanonical truthCanonical rfl)
/-- `∅ ⊢ constT T = T`. -/
def thConstTT : Theorem := Theorem.emptyResult ∅ constTTEqTCanonical
/-- `∅ ⊢ lhsImpFn g = (g T = T)`. -/
def thBetaLhsG : Theorem :=
  Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType lhsGCanonical gTEqTCanonical rfl)
/-- `∅ ⊢ lhsImpFn constT = (constT T = T)`. -/
def thBetaLhsConstT : Theorem :=
  Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType lhsConstTCanonical constTTEqTCanonical rfl)
/-- `∅ ⊢ (constT T = T) = lhsImpFn constT`. -/
def thSymLhs : Theorem :=
  symTheorem thBetaLhsConstT lhsConstTCanonical constTTEqTCanonical rfl
/-- `∅ ⊢ lhsImpFn constT`. -/
def thLhsConstT : Theorem := Theorem.emptyResult ∅ lhsConstTCanonical
/-- `{imp(a, b)} ⊢ imp(a, b)`. -/
def thAssImp : Theorem := Theorem.emptyResult {impABCanonical} impABCanonical
/-- `{a} ⊢ a`. -/
def thAssA : Theorem := Theorem.emptyResult {aCanonical} aCanonical
/-- `{imp(a, b), a} ⊢ lhsImpFn = rhsImpFn(a, b)`. -/
def thPairEq : Theorem :=
  Theorem.emptyResult {impABCanonical, aCanonical}
    (CanonicalTerm.equalityOfSameType lhsImpFnCanonical rhsImpFnABCanonical rfl)
/-- `∅ ⊢ constT = constT`. -/
def thReflConstT : Theorem :=
  Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType constTCanonical constTCanonical rfl)
/-- `{imp(a, b), a} ⊢ lhsImpFn constT = rhsImpFn(a, b) constT`. -/
def thAppConstT : Theorem :=
  Theorem.emptyResult {impABCanonical, aCanonical}
    (CanonicalTerm.equalityOfSameType lhsConstTCanonical rhsConstTCanonical rfl)
/-- `{imp(a, b), a} ⊢ rhsImpFn(a, b) constT`. -/
def thRhsConstT : Theorem :=
  Theorem.emptyResult {impABCanonical, aCanonical} rhsConstTCanonical
/-- `∅ ⊢ rhsImpFn(a, b) g = (g a = b)`. -/
def thBetaRhsG : Theorem :=
  Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType rhsGCanonical gAEqBCanonical rfl)
/-- `∅ ⊢ rhsImpFn(a, b) constT = (constT a = b)`. -/
def thBetaRhsConstT : Theorem :=
  Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType rhsConstTCanonical constTAEqBCanonical rfl)
/-- `{imp(a, b), a} ⊢ constT a = b`. -/
def thConstTAEqB : Theorem :=
  Theorem.emptyResult {impABCanonical, aCanonical} constTAEqBCanonical
/-- `∅ ⊢ constT a = T`. -/
def thConstTA : Theorem :=
  Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType constTACanonical truthCanonical rfl)
/-- `∅ ⊢ T = constT a`. -/
def thSymConstTA : Theorem :=
  symTheorem thConstTA constTACanonical truthCanonical rfl
/-- `{imp(a, b), a} ⊢ T = b`. -/
def thTEqB : Theorem :=
  Theorem.emptyResult {impABCanonical, aCanonical}
    (CanonicalTerm.equalityOfSameType truthCanonical bCanonical rfl)
/-- **The zero-axiom schematic modus-ponens theorem `{imp(a, b), a} ⊢ b`**. -/
def thMP : Theorem :=
  Theorem.emptyResult {impABCanonical, aCanonical} bCanonical

/-! ### Exact step-semantics verification for the 20 logical steps of `thMP` -/

private theorem thT_sem :
    (InferenceRequest.refl idBoolChecked.canonical).Semantics thT :=
  ⟨truthCanonical, by
    refine ⟨rfl, ?_⟩
    simp [truthCanonical_term, PrimitiveSentences.truthDB, idBoolChecked,
      CheckedSourceTerm.canonical, idBoolSource_toDB],
    rfl, rfl, rfl⟩

private theorem thBetaConstX_sem :
    (InferenceRequest.beta betaConstXChecked).Semantics thBetaConstX := by
  refine ⟨⟨rfl, rfl⟩, truthCanonical,
    CanonicalTerm.equalityOfSameType constTXCanonical truthCanonical rfl, ?_,
    by rw [betaConstXChecked_canonical]
       exact CanonicalTerm.equalityOfSameType_semantics constTXCanonical truthCanonical rfl,
    rfl, rfl, rfl⟩
  refine ⟨Ty.bool, PrimitiveSentences.truthDB, xCanonical, ?_, ?_⟩
  · simp [betaConstXChecked, CheckedSourceTerm.canonical, constTSource, truthSource_toDB,
      xCanonical, xVar, boundIndex]
  · have htr : DBTerm.instantiateAt xCanonical.term 0 PrimitiveSentences.truthDB =
        PrimitiveSentences.truthDB :=
      DBTerm.instantiateAt_closed (ty := Ty.bool)
        (by simp [PrimitiveSentences.truthDB, PrimitiveSentences.identityBool,
          CanonicalTerm.equalityDB, Ty.equality]) _ _
    simp [truthCanonical_term, htr]

private theorem thConstTT_sem :
    (InferenceRequest.inst mapletTForX thBetaConstX).Semantics thConstTT := by
  have hadm : SourceSubstitution.TermMapletsAdmissible mapletTForX := by
    intro e he
    simp only [mapletTForX, List.mem_singleton] at he
    subst he
    rfl
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp
    ((SourceSubstitution.admitTermSubstitution_isSome_iff mapletTForX).mpr hadm)
  refine ⟨sub, hsub, rfl, ?_, ?_⟩
  · intro t; simp [thBetaConstX, thConstTT, Theorem.emptyResult]
  · have hraw : sub.raw = SourceSubstitution.termSubstitution mapletTForX :=
      SourceSubstitution.admittedTermSubstitution_raw hsub
    change constTTEqTCanonical.term = sub.raw.applyDB _
    rw [hraw]
    have htr : (SourceSubstitution.termSubstitution mapletTForX).applyDB
        PrimitiveSentences.truthDB = PrimitiveSentences.truthDB :=
      dbTermGroundConst_truthDB.applyDB_eq_self _
    have hconstT : (SourceSubstitution.termSubstitution mapletTForX).applyDB
        constTCanonical.term = constTCanonical.term := by
      have hterm : constTCanonical.term = .abs Ty.bool PrimitiveSentences.truthDB := by
        simp [constTCanonical, constTChecked, CheckedSourceTerm.canonical, constTSource,
          truthSource_toDB, xVar]
      rw [hterm]
      exact DBTermGroundConst.applyDB_eq_self _ ⟨tyNoVars_bool, dbTermGroundConst_truthDB⟩
    have hx : (SourceSubstitution.termSubstitution mapletTForX).applyDB (.free xVar) =
        PrimitiveSentences.truthDB := by
      have hlu : (SourceSubstitution.termSubstitution mapletTForX).lookup
          ((SourceSubstitution.termSubstitution mapletTForX).types.applyVar xVar) =
          some truthChecked := by
        simp [SourceSubstitution.termSubstitution, SourceSubstitution.termEntries,
          mapletTForX, TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar, xVar]
      rw [TermSubst.applyDB_free_of_lookup_some _ _ _ hlu]
      exact truthCanonical_term
    simp only [constTTEqTCanonical, constTTCanonical, constTXCanonical, mkAppCanonical,
      CanonicalTerm.equalityOfSameType, CanonicalTerm.equalityDB, thBetaConstX,
      Theorem.emptyResult, xCanonical, TermSubst.applyDB_app, TermSubst.applyDB_const,
      TypeSubst.apply_equality, TypeSubst.apply_bool, truthCanonical_term, htr, hconstT, hx]

private theorem thBetaLhsG_sem :
    (InferenceRequest.beta betaLhsGChecked).Semantics thBetaLhsG := by
  refine ⟨⟨rfl, rfl⟩, gTEqTCanonical,
    CanonicalTerm.equalityOfSameType lhsGCanonical gTEqTCanonical rfl, ?_,
    by rw [betaLhsGChecked_canonical]
       exact CanonicalTerm.equalityOfSameType_semantics lhsGCanonical gTEqTCanonical rfl,
    rfl, rfl, rfl⟩
  refine ⟨.function Ty.bool Ty.bool,
    CanonicalTerm.equalityDB Ty.bool (.app (.bound 0) PrimitiveSentences.truthDB)
      PrimitiveSentences.truthDB, gCanonical, ?_, ?_⟩
  · simp [betaLhsGChecked, CheckedSourceTerm.canonical, lhsImpFnSource_toDB, lhsImpFnDB,
      gCanonical, gVar, boundIndex]
  · have htr : DBTerm.instantiateAt gCanonical.term 0 PrimitiveSentences.truthDB =
        PrimitiveSentences.truthDB :=
      DBTerm.instantiateAt_closed (ty := Ty.bool)
        (by simp [PrimitiveSentences.truthDB, PrimitiveSentences.identityBool,
          CanonicalTerm.equalityDB, Ty.equality]) _ _
    simp [gTEqTCanonical, mkAppCanonical, CanonicalTerm.equalityOfSameType,
      CanonicalTerm.equalityDB, DBTerm.instantiateAt, truthCanonical_term, htr]

private theorem thBetaLhsConstT_sem :
    (InferenceRequest.inst mapletConstTForG thBetaLhsG).Semantics thBetaLhsConstT := by
  have hadm : SourceSubstitution.TermMapletsAdmissible mapletConstTForG := by
    intro e he
    simp only [mapletConstTForG, List.mem_singleton] at he
    subst he
    rfl
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp
    ((SourceSubstitution.admitTermSubstitution_isSome_iff mapletConstTForG).mpr hadm)
  refine ⟨sub, hsub, rfl, ?_, ?_⟩
  · intro t; simp [thBetaLhsG, thBetaLhsConstT, Theorem.emptyResult]
  · have hraw : sub.raw = SourceSubstitution.termSubstitution mapletConstTForG :=
      SourceSubstitution.admittedTermSubstitution_raw hsub
    change (CanonicalTerm.equalityOfSameType lhsConstTCanonical constTTEqTCanonical rfl).term =
      sub.raw.applyDB _
    rw [hraw]
    have htr := dbTermGroundConst_truthDB.applyDB_eq_self
      (SourceSubstitution.termSubstitution mapletConstTForG)
    have hlhs : (SourceSubstitution.termSubstitution mapletConstTForG).applyDB
        lhsImpFnCanonical.term = lhsImpFnCanonical.term := by
      rw [lhsImpFnCanonical_term]
      exact dbTermGroundConst_lhsImpFnDB.applyDB_eq_self _
    have hg : (SourceSubstitution.termSubstitution mapletConstTForG).applyDB (.free gVar) =
        constTCanonical.term := by
      have hlu : (SourceSubstitution.termSubstitution mapletConstTForG).lookup
          ((SourceSubstitution.termSubstitution mapletConstTForG).types.applyVar gVar) =
          some constTChecked := by
        simp [SourceSubstitution.termSubstitution, SourceSubstitution.termEntries,
          mapletConstTForG, TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar, gVar]
      rw [TermSubst.applyDB_free_of_lookup_some _ _ _ hlu]
      rfl
    simp only [lhsConstTCanonical, constTTEqTCanonical, constTTCanonical, lhsGCanonical,
      gTEqTCanonical, mkAppCanonical, CanonicalTerm.equalityOfSameType,
      CanonicalTerm.equalityDB, thBetaLhsG, Theorem.emptyResult, gCanonical,
      TermSubst.applyDB_app, TermSubst.applyDB_const, TypeSubst.apply_equality,
      TypeSubst.apply_bool, truthCanonical_term, htr, hlhs, hg]

private theorem thLhsConstT_sem :
    (InferenceRequest.eqMp thSymLhs thConstTT).Semantics thLhsConstT := by
  have hax : thSymLhs.axioms = ∅ :=
    symTheorem_axioms thBetaLhsConstT lhsConstTCanonical constTTEqTCanonical rfl
  have hseq : thSymLhs.sequent =
      ⟨∅, CanonicalTerm.equalityOfSameType constTTEqTCanonical lhsConstTCanonical rfl⟩ :=
    symTheorem_sequent thBetaLhsConstT lhsConstTCanonical constTTEqTCanonical rfl
  refine ⟨constTTEqTCanonical, lhsConstTCanonical, ?_, rfl, ?_⟩
  · rw [hseq]; exact ⟨rfl, rfl⟩
  · simp [HasParts, hax, hseq, thLhsConstT, thConstTT, Theorem.emptyResult]

private theorem thAssImp_sem :
    (InferenceRequest.assume impABCanonical).Semantics thAssImp :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem thAssA_sem :
    (InferenceRequest.assume aCanonical).Semantics thAssA :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem thPairEq_sem :
    (InferenceRequest.eqMp thAssImp thAssA).Semantics thPairEq := by
  refine ⟨aCanonical,
    CanonicalTerm.equalityOfSameType lhsImpFnCanonical rhsImpFnABCanonical rfl, ?_, rfl, ?_⟩
  · refine ⟨rfl, ?_⟩
    change impABCanonical.term = _
    rw [impABCanonical_term]
    simp only [impDB', CanonicalTerm.equalityOfSameType, aCanonical, lhsImpFnCanonical_term,
      rhsImpFnABCanonical_term]
    rfl
  · simp [HasParts, thPairEq, thAssImp, thAssA, Theorem.emptyResult]

private theorem thReflConstT_sem :
    (InferenceRequest.refl constTCanonical).Semantics thReflConstT :=
  ⟨_, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩

private theorem thAppConstT_sem :
    (InferenceRequest.mkComb thPairEq thReflConstT).Semantics thAppConstT := by
  refine ⟨lhsImpFnCanonical, rhsImpFnABCanonical, constTCanonical, constTCanonical,
    lhsConstTCanonical, rhsConstTCanonical, _,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨.function Ty.bool Ty.bool, Ty.bool, Ty.destFunction?_function _ _, rfl, rfl⟩,
    ⟨.function Ty.bool Ty.bool, Ty.bool, Ty.destFunction?_function _ _, rfl, rfl⟩,
    CanonicalTerm.equalityOfSameType_semantics lhsConstTCanonical rhsConstTCanonical rfl, ?_⟩
  simp [HasParts, thAppConstT, thPairEq, thReflConstT, Theorem.emptyResult]

private theorem thRhsConstT_sem :
    (InferenceRequest.eqMp thAppConstT thLhsConstT).Semantics thRhsConstT := by
  refine ⟨lhsConstTCanonical, rhsConstTCanonical, ⟨rfl, rfl⟩, rfl, ?_⟩
  simp [HasParts, thRhsConstT, thAppConstT, thLhsConstT, Theorem.emptyResult]

private theorem thBetaRhsG_sem :
    (InferenceRequest.beta betaRhsGChecked).Semantics thBetaRhsG := by
  refine ⟨⟨rfl, rfl⟩, gAEqBCanonical,
    CanonicalTerm.equalityOfSameType rhsGCanonical gAEqBCanonical rfl, ?_,
    by rw [betaRhsGChecked_canonical]
       exact CanonicalTerm.equalityOfSameType_semantics rhsGCanonical gAEqBCanonical rfl,
    rfl, rfl, rfl⟩
  refine ⟨.function Ty.bool Ty.bool,
    CanonicalTerm.equalityDB Ty.bool (.app (.bound 0) (.free aVar)) (.free bVar),
    gCanonical, ?_, ?_⟩
  · simp [betaRhsGChecked, CheckedSourceTerm.canonical, rhsImpFnSource, eqSource_toDB,
      gCanonical, gVar, aVar, bVar, boundIndex, sourceVarSame, Name.global]
  · simp [gAEqBCanonical, mkAppCanonical, CanonicalTerm.equalityOfSameType,
      CanonicalTerm.equalityDB, DBTerm.instantiateAt, aCanonical, bCanonical]

private theorem thBetaRhsConstT_sem :
    (InferenceRequest.inst mapletConstTForG thBetaRhsG).Semantics thBetaRhsConstT := by
  have hadm : SourceSubstitution.TermMapletsAdmissible mapletConstTForG := by
    intro e he
    simp only [mapletConstTForG, List.mem_singleton] at he
    subst he
    rfl
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp
    ((SourceSubstitution.admitTermSubstitution_isSome_iff mapletConstTForG).mpr hadm)
  refine ⟨sub, hsub, rfl, ?_, ?_⟩
  · intro t; simp [thBetaRhsG, thBetaRhsConstT, Theorem.emptyResult]
  · have hraw : sub.raw = SourceSubstitution.termSubstitution mapletConstTForG :=
      SourceSubstitution.admittedTermSubstitution_raw hsub
    change (CanonicalTerm.equalityOfSameType rhsConstTCanonical constTAEqBCanonical rfl).term =
      sub.raw.applyDB _
    rw [hraw]
    have hg : (SourceSubstitution.termSubstitution mapletConstTForG).applyDB (.free gVar) =
        constTCanonical.term := by
      have hlu : (SourceSubstitution.termSubstitution mapletConstTForG).lookup
          ((SourceSubstitution.termSubstitution mapletConstTForG).types.applyVar gVar) =
          some constTChecked := by
        simp [SourceSubstitution.termSubstitution, SourceSubstitution.termEntries,
          mapletConstTForG, TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar, gVar]
      rw [TermSubst.applyDB_free_of_lookup_some _ _ _ hlu]
      rfl
    have ha : (SourceSubstitution.termSubstitution mapletConstTForG).applyDB (.free aVar) =
        .free aVar := by
      have hlu : (SourceSubstitution.termSubstitution mapletConstTForG).lookup
          ((SourceSubstitution.termSubstitution mapletConstTForG).types.applyVar aVar) = none := by
        simp [SourceSubstitution.termSubstitution, SourceSubstitution.termEntries,
          mapletConstTForG, TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar, gVar, aVar,
          Name.global]
      simpa [SourceSubstitution.termSubstitution, TypeSubst.applyVar] using
        TermSubst.applyDB_free_of_lookup_none _ _ hlu
    have hb : (SourceSubstitution.termSubstitution mapletConstTForG).applyDB (.free bVar) =
        .free bVar := by
      have hlu : (SourceSubstitution.termSubstitution mapletConstTForG).lookup
          ((SourceSubstitution.termSubstitution mapletConstTForG).types.applyVar bVar) = none := by
        simp [SourceSubstitution.termSubstitution, SourceSubstitution.termEntries,
          mapletConstTForG, TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar, gVar, bVar,
          Name.global]
      simpa [SourceSubstitution.termSubstitution, TypeSubst.applyVar] using
        TermSubst.applyDB_free_of_lookup_none _ _ hlu
    have hrhs : (SourceSubstitution.termSubstitution mapletConstTForG).applyDB
        rhsImpFnABCanonical.term = rhsImpFnABCanonical.term := by
      rw [rhsImpFnABCanonical_term]
      simp [rhsImpFnDB, CanonicalTerm.equalityDB, ha, hb]
    simp only [rhsConstTCanonical, constTAEqBCanonical, constTACanonical, rhsGCanonical,
      gAEqBCanonical, mkAppCanonical, CanonicalTerm.equalityOfSameType,
      CanonicalTerm.equalityDB, thBetaRhsG, Theorem.emptyResult, gCanonical, aCanonical,
      bCanonical, TermSubst.applyDB_app, TermSubst.applyDB_const, TypeSubst.apply_equality,
      TypeSubst.apply_bool, hrhs, hg, ha, hb]

private theorem thConstTAEqB_sem :
    (InferenceRequest.eqMp thBetaRhsConstT thRhsConstT).Semantics thConstTAEqB := by
  refine ⟨rhsConstTCanonical, constTAEqBCanonical, ⟨rfl, rfl⟩, rfl, ?_⟩
  simp [HasParts, thConstTAEqB, thBetaRhsConstT, thRhsConstT, Theorem.emptyResult]

private theorem thConstTA_sem :
    (InferenceRequest.inst mapletAForX thBetaConstX).Semantics thConstTA := by
  have hadm : SourceSubstitution.TermMapletsAdmissible mapletAForX := by
    intro e he
    simp only [mapletAForX, List.mem_singleton] at he
    subst he
    rfl
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp
    ((SourceSubstitution.admitTermSubstitution_isSome_iff mapletAForX).mpr hadm)
  refine ⟨sub, hsub, rfl, ?_, ?_⟩
  · intro t; simp [thBetaConstX, thConstTA, Theorem.emptyResult]
  · have hraw : sub.raw = SourceSubstitution.termSubstitution mapletAForX :=
      SourceSubstitution.admittedTermSubstitution_raw hsub
    change (CanonicalTerm.equalityOfSameType constTACanonical truthCanonical rfl).term =
      sub.raw.applyDB _
    rw [hraw]
    have htr := dbTermGroundConst_truthDB.applyDB_eq_self
      (SourceSubstitution.termSubstitution mapletAForX)
    have hconstT : (SourceSubstitution.termSubstitution mapletAForX).applyDB
        constTCanonical.term = constTCanonical.term := by
      have hterm : constTCanonical.term = .abs Ty.bool PrimitiveSentences.truthDB := by
        simp [constTCanonical, constTChecked, CheckedSourceTerm.canonical, constTSource,
          truthSource_toDB, xVar]
      rw [hterm]
      exact DBTermGroundConst.applyDB_eq_self _ ⟨tyNoVars_bool, dbTermGroundConst_truthDB⟩
    have hx : (SourceSubstitution.termSubstitution mapletAForX).applyDB (.free xVar) =
        .free aVar := by
      have hlu : (SourceSubstitution.termSubstitution mapletAForX).lookup
          ((SourceSubstitution.termSubstitution mapletAForX).types.applyVar xVar) =
          some (CheckedSourceTerm.ofVariable aVar) := by
        simp [SourceSubstitution.termSubstitution, SourceSubstitution.termEntries,
          mapletAForX, TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar, xVar]
      rw [TermSubst.applyDB_free_of_lookup_some _ _ _ hlu]
      simp [CheckedSourceTerm.canonical, CheckedSourceTerm.ofVariable, boundIndex]
    simp only [constTACanonical, constTXCanonical, mkAppCanonical, CanonicalTerm.equalityOfSameType,
      CanonicalTerm.equalityDB, thBetaConstX, Theorem.emptyResult, xCanonical, aCanonical,
      TermSubst.applyDB_app, TermSubst.applyDB_const, TypeSubst.apply_equality,
      TypeSubst.apply_bool, truthCanonical_term, htr, hconstT, hx]

private theorem thTEqB_sem :
    (InferenceRequest.trans thSymConstTA thConstTAEqB).Semantics thTEqB := by
  have hax : thSymConstTA.axioms = ∅ :=
    symTheorem_axioms thConstTA constTACanonical truthCanonical rfl
  have hseq : thSymConstTA.sequent =
      ⟨∅, CanonicalTerm.equalityOfSameType truthCanonical constTACanonical rfl⟩ :=
    symTheorem_sequent thConstTA constTACanonical truthCanonical rfl
  refine ⟨truthCanonical, constTACanonical, constTACanonical, bCanonical,
    CanonicalTerm.equalityOfSameType truthCanonical bCanonical rfl, ?_, ⟨rfl, rfl⟩, rfl,
    CanonicalTerm.equalityOfSameType_semantics truthCanonical bCanonical rfl, ?_⟩
  · rw [hseq]; exact ⟨rfl, rfl⟩
  · simp [HasParts, hax, hseq, thTEqB, thConstTAEqB, Theorem.emptyResult]

private theorem thMP_sem :
    (InferenceRequest.eqMp thTEqB thT).Semantics thMP := by
  refine ⟨truthCanonical, bCanonical, ⟨rfl, rfl⟩, rfl, ?_⟩
  simp [HasParts, thMP, thTEqB, thT, Theorem.emptyResult]

/-! ### `thMP` as both a `HOLComponent` and a 28-node `ProofExecution.Receipt` DAG -/

def thMP_cT (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.refl idBoolChecked.canonical), thT) []

def thMP_cBetaConstX (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.beta betaConstXChecked), thBetaConstX) []

def thMP_cConstTT (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.inst mapletTForX thBetaConstX), thConstTT) [thMP_cBetaConstX policy]

def thMP_cBetaLhsG (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.beta betaLhsGChecked), thBetaLhsG) []

def thMP_cBetaLhsConstT (policy : AxiomPolicy) [DecidablePred policy] :
    HOLComponent policy :=
  .node () (.inference (.inst mapletConstTForG thBetaLhsG), thBetaLhsConstT)
    [thMP_cBetaLhsG policy]

def thMP_cSymLhs (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  symComponent thBetaLhsConstT lhsConstTCanonical constTTEqTCanonical rfl
    (thMP_cBetaLhsConstT policy)

def thMP_cLhsConstT (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.eqMp thSymLhs thConstTT), thLhsConstT)
    [thMP_cSymLhs policy, thMP_cConstTT policy]

def thMP_cAssImp (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.assume impABCanonical), thAssImp) []

def thMP_cAssA (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.assume aCanonical), thAssA) []

def thMP_cPairEq (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.eqMp thAssImp thAssA), thPairEq)
    [thMP_cAssImp policy, thMP_cAssA policy]

def thMP_cReflConstT (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.refl constTCanonical), thReflConstT) []

def thMP_cAppConstT (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.mkComb thPairEq thReflConstT), thAppConstT)
    [thMP_cPairEq policy, thMP_cReflConstT policy]

def thMP_cRhsConstT (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.eqMp thAppConstT thLhsConstT), thRhsConstT)
    [thMP_cAppConstT policy, thMP_cLhsConstT policy]

def thMP_cBetaRhsG (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.beta betaRhsGChecked), thBetaRhsG) []

def thMP_cBetaRhsConstT (policy : AxiomPolicy) [DecidablePred policy] :
    HOLComponent policy :=
  .node () (.inference (.inst mapletConstTForG thBetaRhsG), thBetaRhsConstT)
    [thMP_cBetaRhsG policy]

def thMP_cConstTAEqB (policy : AxiomPolicy) [DecidablePred policy] :
    HOLComponent policy :=
  .node () (.inference (.eqMp thBetaRhsConstT thRhsConstT), thConstTAEqB)
    [thMP_cBetaRhsConstT policy, thMP_cRhsConstT policy]

def thMP_cConstTA (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.inst mapletAForX thBetaConstX), thConstTA) [thMP_cBetaConstX policy]

def thMP_cSymConstTA (policy : AxiomPolicy) [DecidablePred policy] :
    HOLComponent policy :=
  symComponent thConstTA constTACanonical truthCanonical rfl (thMP_cConstTA policy)

def thMP_cTEqB (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.trans thSymConstTA thConstTAEqB), thTEqB)
    [thMP_cSymConstTA policy, thMP_cConstTAEqB policy]

/-- The zero-axiom `HOLComponent` proving `thMP : {imp(a, b), a} ⊢ b`. -/
def thMPComponent (policy : AxiomPolicy) [DecidablePred policy] : HOLComponent policy :=
  .node () (.inference (.eqMp thTEqB thT), thMP) [thMP_cTEqB policy, thMP_cT policy]

theorem thMPComponent_meaning (policy : AxiomPolicy) [DecidablePred policy]
    (b : Unit → Bank Theorem) :
    (thMPComponent policy).meaning (Authority.interpret (ruleWitness policy)) b = some thMP := by
  have hT : (thMP_cT policy).meaning (Authority.interpret (ruleWitness policy)) b = some thT :=
    qdagInf0_meaning rfl thT_sem
  have hBCX : (thMP_cBetaConstX policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thBetaConstX :=
    qdagInf0_meaning rfl thBetaConstX_sem
  have hCTT : (thMP_cConstTT policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thConstTT :=
    qdagInf1_meaning hBCX rfl thConstTT_sem
  have hBLG : (thMP_cBetaLhsG policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thBetaLhsG :=
    qdagInf0_meaning rfl thBetaLhsG_sem
  have hBLCT : (thMP_cBetaLhsConstT policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thBetaLhsConstT :=
    qdagInf1_meaning hBLG rfl thBetaLhsConstT_sem
  have hSL : (thMP_cSymLhs policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thSymLhs :=
    symComponent_meaning (policy := policy) (b := b)
      (u := lhsConstTCanonical) (v := constTTEqTCanonical) (hty := rfl) rfl hBLCT
  have hLCT : (thMP_cLhsConstT policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thLhsConstT :=
    qdagInf2_meaning hSL hCTT rfl thLhsConstT_sem
  have hAI : (thMP_cAssImp policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thAssImp :=
    qdagInf0_meaning rfl thAssImp_sem
  have hAA : (thMP_cAssA policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thAssA :=
    qdagInf0_meaning rfl thAssA_sem
  have hPE : (thMP_cPairEq policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thPairEq :=
    qdagInf2_meaning hAI hAA rfl thPairEq_sem
  have hRCT : (thMP_cReflConstT policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thReflConstT :=
    qdagInf0_meaning rfl thReflConstT_sem
  have hACT : (thMP_cAppConstT policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thAppConstT :=
    qdagInf2_meaning hPE hRCT rfl thAppConstT_sem
  have hRhsCT : (thMP_cRhsConstT policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thRhsConstT :=
    qdagInf2_meaning hACT hLCT rfl thRhsConstT_sem
  have hBRG : (thMP_cBetaRhsG policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thBetaRhsG :=
    qdagInf0_meaning rfl thBetaRhsG_sem
  have hBRCT : (thMP_cBetaRhsConstT policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thBetaRhsConstT :=
    qdagInf1_meaning hBRG rfl thBetaRhsConstT_sem
  have hCTAB : (thMP_cConstTAEqB policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thConstTAEqB :=
    qdagInf2_meaning hBRCT hRhsCT rfl thConstTAEqB_sem
  have hCTA : (thMP_cConstTA policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thConstTA :=
    qdagInf1_meaning hBCX rfl thConstTA_sem
  have hSCTA : (thMP_cSymConstTA policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thSymConstTA :=
    symComponent_meaning (policy := policy) (b := b)
      (u := constTACanonical) (v := truthCanonical) (hty := rfl) rfl hCTA
  have hTEqB : (thMP_cTEqB policy).meaning (Authority.interpret (ruleWitness policy)) b =
      some thTEqB :=
    qdagInf2_meaning hSCTA hCTAB rfl thTEqB_sem
  exact qdagInf2_meaning hTEqB hT rfl thMP_sem

/-- Fixed 28-node shared HOL Light proof-graph prelude proving `thMP` at index `27`
with zero axioms. -/
def thMPReceipts (origin : ProofExecution.Origin) : List ProofExecution.Receipt :=
  [ ⟨thT, .inference (.refl idBoolChecked.canonical), [], origin⟩               -- 0
  , ⟨thBetaConstX, .inference (.beta betaConstXChecked), [], origin⟩            -- 1
  , ⟨thConstTT, .inference (.inst mapletTForX thBetaConstX), [1], origin⟩       -- 2
  , ⟨thBetaLhsG, .inference (.beta betaLhsGChecked), [], origin⟩                -- 3
  , ⟨thBetaLhsConstT, .inference (.inst mapletConstTForG thBetaLhsG), [3], origin⟩ -- 4
  ] ++ symReceipts origin thBetaLhsConstT 4 5 lhsConstTCanonical constTTEqTCanonical rfl ++ -- 5..9
  [ ⟨thLhsConstT, .inference (.eqMp thSymLhs thConstTT), [9, 2], origin⟩        -- 10
  , ⟨thAssImp, .inference (.assume impABCanonical), [], origin⟩                 -- 11
  , ⟨thAssA, .inference (.assume aCanonical), [], origin⟩                       -- 12
  , ⟨thPairEq, .inference (.eqMp thAssImp thAssA), [11, 12], origin⟩            -- 13
  , ⟨thReflConstT, .inference (.refl constTCanonical), [], origin⟩              -- 14
  , ⟨thAppConstT, .inference (.mkComb thPairEq thReflConstT), [13, 14], origin⟩ -- 15
  , ⟨thRhsConstT, .inference (.eqMp thAppConstT thLhsConstT), [15, 10], origin⟩ -- 16
  , ⟨thBetaRhsG, .inference (.beta betaRhsGChecked), [], origin⟩                -- 17
  , ⟨thBetaRhsConstT, .inference (.inst mapletConstTForG thBetaRhsG), [17], origin⟩ -- 18
  , ⟨thConstTAEqB, .inference (.eqMp thBetaRhsConstT thRhsConstT), [18, 16], origin⟩ -- 19
  , ⟨thConstTA, .inference (.inst mapletAForX thBetaConstX), [1], origin⟩       -- 20
  ] ++ symReceipts origin thConstTA 20 21 constTACanonical truthCanonical rfl ++ -- 21..25
  [ ⟨thTEqB, .inference (.trans thSymConstTA thConstTAEqB), [25, 19], origin⟩   -- 26
  , ⟨thMP, .inference (.eqMp thTEqB thT), [26, 0], origin⟩                      -- 27
  ]

theorem thMPReceipts_length (origin : ProofExecution.Origin) :
    (thMPReceipts origin).length = 28 := by
  simp [thMPReceipts, symReceipts]

/-- The index of `thMP` inside `thMPReceipts`. -/
def thMPRootIdx : Nat := 27

theorem thMPReceipts_replay (policy : AxiomPolicy) [DecidablePred policy]
    (origin : ProofExecution.Origin) :
    ∃ cache,
      DerivationGraph.replay (ruleWitness policy) (thMPReceipts origin) = some cache ∧
      cache.size = 28 ∧
      cache[thMPRootIdx]? = some thMP := by
  have step0 := receipt_replay_step (policy := policy) (cache := #[])
    (node := ⟨thT, .inference (.refl idBoolChecked.canonical), [], origin⟩) rfl thT_sem
  let c0 : Array Theorem := #[thT]
  have step1 := receipt_replay_step (policy := policy) (cache := c0)
    (node := ⟨thBetaConstX, .inference (.beta betaConstXChecked), [], origin⟩) rfl thBetaConstX_sem
  let c1 := c0.push thBetaConstX
  have step2 := receipt_replay_step (policy := policy) (cache := c1)
    (node := ⟨thConstTT, .inference (.inst mapletTForX thBetaConstX), [1], origin⟩)
    (by simp [c1, c0, DerivationGraph.lookupPremises, RuleRequest.premises,
      InferenceRequest.premises]) thConstTT_sem
  let c2 := c1.push thConstTT
  have step3 := receipt_replay_step (policy := policy) (cache := c2)
    (node := ⟨thBetaLhsG, .inference (.beta betaLhsGChecked), [], origin⟩) rfl thBetaLhsG_sem
  let c3 := c2.push thBetaLhsG
  have step4 := receipt_replay_step (policy := policy) (cache := c3)
    (node := ⟨thBetaLhsConstT, .inference (.inst mapletConstTForG thBetaLhsG), [3], origin⟩)
    (by simp [c3, c2, c1, c0, DerivationGraph.lookupPremises, RuleRequest.premises,
      InferenceRequest.premises]) thBetaLhsConstT_sem
  let c4 := c3.push thBetaLhsConstT
  have hc4size : c4.size = 5 := by simp [c4, c3, c2, c1, c0]
  have hc4_0 : c4[0]? = some thT := by simp [c4, c3, c2, c1, c0]
  have hc4_1 : c4[1]? = some thBetaConstX := by simp [c4, c3, c2, c1, c0]
  have hc4_2 : c4[2]? = some thConstTT := by simp [c4, c3, c2, c1, c0]
  have hc4_4 : c4[4]? = some thBetaLhsConstT := by simp [c4, c3, c2, c1, c0]
  obtain ⟨c9, hsym1, hc9size, hc9_9, hc9_old⟩ :=
    symReceipts_replay (policy := policy) origin c4 hc4_4 rfl
  rw [hc4size] at hsym1 hc9size hc9_9
  have hc9_0 : c9[0]? = some thT := (hc9_old 0 (by omega)).trans hc4_0
  have hc9_1 : c9[1]? = some thBetaConstX := (hc9_old 1 (by omega)).trans hc4_1
  have hc9_2 : c9[2]? = some thConstTT := (hc9_old 2 (by omega)).trans hc4_2
  have step10 := receipt_replay_step (policy := policy) (cache := c9)
    (node := ⟨thLhsConstT, .inference (.eqMp thSymLhs thConstTT), [9, 2], origin⟩)
    (by simp [DerivationGraph.lookupPremises, hc9_9, hc9_2, thSymLhs, RuleRequest.premises,
      InferenceRequest.premises]) thLhsConstT_sem
  let c10 := c9.push thLhsConstT
  have hs10 : c10.size = 11 := by simp [c10, hc9size]
  have h10_10 : c10[10]? = some thLhsConstT := array_getElem?_push_eq c9 thLhsConstT 10 hc9size
  have h10_0 : c10[0]? = some thT := (array_getElem?_push_lt c9 thLhsConstT 0 (by omega)).trans hc9_0
  have h10_1 : c10[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c9 thLhsConstT 1 (by omega)).trans hc9_1
  have step11 := receipt_replay_step (policy := policy) (cache := c10)
    (node := ⟨thAssImp, .inference (.assume impABCanonical), [], origin⟩) rfl thAssImp_sem
  let c11 := c10.push thAssImp
  have hs11 : c11.size = 12 := by simp [c11, hs10]
  have h11_11 : c11[11]? = some thAssImp := array_getElem?_push_eq c10 thAssImp 11 hs10
  have h11_10 : c11[10]? = some thLhsConstT :=
    (array_getElem?_push_lt c10 thAssImp 10 (by omega)).trans h10_10
  have h11_0 : c11[0]? = some thT := (array_getElem?_push_lt c10 thAssImp 0 (by omega)).trans h10_0
  have h11_1 : c11[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c10 thAssImp 1 (by omega)).trans h10_1
  have step12 := receipt_replay_step (policy := policy) (cache := c11)
    (node := ⟨thAssA, .inference (.assume aCanonical), [], origin⟩) rfl thAssA_sem
  let c12 := c11.push thAssA
  have hs12 : c12.size = 13 := by simp [c12, hs11]
  have h12_12 : c12[12]? = some thAssA := array_getElem?_push_eq c11 thAssA 12 hs11
  have h12_11 : c12[11]? = some thAssImp :=
    (array_getElem?_push_lt c11 thAssA 11 (by omega)).trans h11_11
  have h12_10 : c12[10]? = some thLhsConstT :=
    (array_getElem?_push_lt c11 thAssA 10 (by omega)).trans h11_10
  have h12_0 : c12[0]? = some thT := (array_getElem?_push_lt c11 thAssA 0 (by omega)).trans h11_0
  have h12_1 : c12[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c11 thAssA 1 (by omega)).trans h11_1
  have step13 := receipt_replay_step (policy := policy) (cache := c12)
    (node := ⟨thPairEq, .inference (.eqMp thAssImp thAssA), [11, 12], origin⟩)
    (by simp [DerivationGraph.lookupPremises, h12_11, h12_12, RuleRequest.premises,
      InferenceRequest.premises]) thPairEq_sem
  let c13 := c12.push thPairEq
  have hs13 : c13.size = 14 := by simp [c13, hs12]
  have h13_13 : c13[13]? = some thPairEq := array_getElem?_push_eq c12 thPairEq 13 hs12
  have h13_10 : c13[10]? = some thLhsConstT :=
    (array_getElem?_push_lt c12 thPairEq 10 (by omega)).trans h12_10
  have h13_0 : c13[0]? = some thT := (array_getElem?_push_lt c12 thPairEq 0 (by omega)).trans h12_0
  have h13_1 : c13[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c12 thPairEq 1 (by omega)).trans h12_1
  have step14 := receipt_replay_step (policy := policy) (cache := c13)
    (node := ⟨thReflConstT, .inference (.refl constTCanonical), [], origin⟩) rfl thReflConstT_sem
  let c14 := c13.push thReflConstT
  have hs14 : c14.size = 15 := by simp [c14, hs13]
  have h14_14 : c14[14]? = some thReflConstT := array_getElem?_push_eq c13 thReflConstT 14 hs13
  have h14_13 : c14[13]? = some thPairEq :=
    (array_getElem?_push_lt c13 thReflConstT 13 (by omega)).trans h13_13
  have h14_10 : c14[10]? = some thLhsConstT :=
    (array_getElem?_push_lt c13 thReflConstT 10 (by omega)).trans h13_10
  have h14_0 : c14[0]? = some thT :=
    (array_getElem?_push_lt c13 thReflConstT 0 (by omega)).trans h13_0
  have h14_1 : c14[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c13 thReflConstT 1 (by omega)).trans h13_1
  have step15 := receipt_replay_step (policy := policy) (cache := c14)
    (node := ⟨thAppConstT, .inference (.mkComb thPairEq thReflConstT), [13, 14], origin⟩)
    (by simp [DerivationGraph.lookupPremises, h14_13, h14_14, RuleRequest.premises,
      InferenceRequest.premises]) thAppConstT_sem
  let c15 := c14.push thAppConstT
  have hs15 : c15.size = 16 := by simp [c15, hs14]
  have h15_15 : c15[15]? = some thAppConstT := array_getElem?_push_eq c14 thAppConstT 15 hs14
  have h15_10 : c15[10]? = some thLhsConstT :=
    (array_getElem?_push_lt c14 thAppConstT 10 (by omega)).trans h14_10
  have h15_0 : c15[0]? = some thT :=
    (array_getElem?_push_lt c14 thAppConstT 0 (by omega)).trans h14_0
  have h15_1 : c15[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c14 thAppConstT 1 (by omega)).trans h14_1
  have step16 := receipt_replay_step (policy := policy) (cache := c15)
    (node := ⟨thRhsConstT, .inference (.eqMp thAppConstT thLhsConstT), [15, 10], origin⟩)
    (by simp [DerivationGraph.lookupPremises, h15_15, h15_10, RuleRequest.premises,
      InferenceRequest.premises]) thRhsConstT_sem
  let c16 := c15.push thRhsConstT
  have hs16 : c16.size = 17 := by simp [c16, hs15]
  have h16_16 : c16[16]? = some thRhsConstT := array_getElem?_push_eq c15 thRhsConstT 16 hs15
  have h16_0 : c16[0]? = some thT :=
    (array_getElem?_push_lt c15 thRhsConstT 0 (by omega)).trans h15_0
  have h16_1 : c16[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c15 thRhsConstT 1 (by omega)).trans h15_1
  have step17 := receipt_replay_step (policy := policy) (cache := c16)
    (node := ⟨thBetaRhsG, .inference (.beta betaRhsGChecked), [], origin⟩) rfl thBetaRhsG_sem
  let c17 := c16.push thBetaRhsG
  have hs17 : c17.size = 18 := by simp [c17, hs16]
  have h17_17 : c17[17]? = some thBetaRhsG := array_getElem?_push_eq c16 thBetaRhsG 17 hs16
  have h17_16 : c17[16]? = some thRhsConstT :=
    (array_getElem?_push_lt c16 thBetaRhsG 16 (by omega)).trans h16_16
  have h17_0 : c17[0]? = some thT :=
    (array_getElem?_push_lt c16 thBetaRhsG 0 (by omega)).trans h16_0
  have h17_1 : c17[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c16 thBetaRhsG 1 (by omega)).trans h16_1
  have step18 := receipt_replay_step (policy := policy) (cache := c17)
    (node := ⟨thBetaRhsConstT, .inference (.inst mapletConstTForG thBetaRhsG), [17], origin⟩)
    (by simp [DerivationGraph.lookupPremises, h17_17, RuleRequest.premises,
      InferenceRequest.premises]) thBetaRhsConstT_sem
  let c18 := c17.push thBetaRhsConstT
  have hs18 : c18.size = 19 := by simp [c18, hs17]
  have h18_18 : c18[18]? = some thBetaRhsConstT :=
    array_getElem?_push_eq c17 thBetaRhsConstT 18 hs17
  have h18_16 : c18[16]? = some thRhsConstT :=
    (array_getElem?_push_lt c17 thBetaRhsConstT 16 (by omega)).trans h17_16
  have h18_0 : c18[0]? = some thT :=
    (array_getElem?_push_lt c17 thBetaRhsConstT 0 (by omega)).trans h17_0
  have h18_1 : c18[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c17 thBetaRhsConstT 1 (by omega)).trans h17_1
  have step19 := receipt_replay_step (policy := policy) (cache := c18)
    (node := ⟨thConstTAEqB, .inference (.eqMp thBetaRhsConstT thRhsConstT), [18, 16], origin⟩)
    (by simp [DerivationGraph.lookupPremises, h18_18, h18_16, RuleRequest.premises,
      InferenceRequest.premises]) thConstTAEqB_sem
  let c19 := c18.push thConstTAEqB
  have hs19 : c19.size = 20 := by simp [c19, hs18]
  have h19_19 : c19[19]? = some thConstTAEqB := array_getElem?_push_eq c18 thConstTAEqB 19 hs18
  have h19_0 : c19[0]? = some thT :=
    (array_getElem?_push_lt c18 thConstTAEqB 0 (by omega)).trans h18_0
  have h19_1 : c19[1]? = some thBetaConstX :=
    (array_getElem?_push_lt c18 thConstTAEqB 1 (by omega)).trans h18_1
  have step20 := receipt_replay_step (policy := policy) (cache := c19)
    (node := ⟨thConstTA, .inference (.inst mapletAForX thBetaConstX), [1], origin⟩)
    (by simp [DerivationGraph.lookupPremises, h19_1, RuleRequest.premises,
      InferenceRequest.premises]) thConstTA_sem
  let c20 := c19.push thConstTA
  have hc20size : c20.size = 21 := by simp [c20, hs19]
  have hc20_20 : c20[20]? = some thConstTA := array_getElem?_push_eq c19 thConstTA 20 hs19
  have hc20_19 : c20[19]? = some thConstTAEqB :=
    (array_getElem?_push_lt c19 thConstTA 19 (by omega)).trans h19_19
  have hc20_0 : c20[0]? = some thT :=
    (array_getElem?_push_lt c19 thConstTA 0 (by omega)).trans h19_0
  obtain ⟨c25, hsym2, hc25size, hc25_25, hc25_old⟩ :=
    symReceipts_replay (policy := policy) origin c20 hc20_20 rfl
  rw [hc20size] at hsym2 hc25size hc25_25
  have hc25_19 : c25[19]? = some thConstTAEqB := (hc25_old 19 (by omega)).trans hc20_19
  have hc25_0 : c25[0]? = some thT := (hc25_old 0 (by omega)).trans hc20_0
  have step26 := receipt_replay_step (policy := policy) (cache := c25)
    (node := ⟨thTEqB, .inference (.trans thSymConstTA thConstTAEqB), [25, 19], origin⟩)
    (by simp [DerivationGraph.lookupPremises, hc25_25, hc25_19, thSymConstTA, RuleRequest.premises,
      InferenceRequest.premises]) thTEqB_sem
  let c26 := c25.push thTEqB
  have hs26 : c26.size = 27 := by simp [c26, hc25size]
  have h26_26 : c26[26]? = some thTEqB := array_getElem?_push_eq c25 thTEqB 26 hc25size
  have h26_0 : c26[0]? = some thT :=
    (array_getElem?_push_lt c25 thTEqB 0 (by omega)).trans hc25_0
  have step27 := receipt_replay_step (policy := policy) (cache := c26)
    (node := ⟨thMP, .inference (.eqMp thTEqB thT), [26, 0], origin⟩)
    (by simp [DerivationGraph.lookupPremises, h26_26, h26_0, RuleRequest.premises,
      InferenceRequest.premises]) thMP_sem
  let c27 := c26.push thMP
  refine ⟨c27, ?_, by simp [c27, hs26], array_getElem?_push_eq c26 thMP 27 hs26⟩
  have hp0 : DerivationGraph.replayFrom (ruleWitness policy) #[]
      [ ⟨thT, .inference (.refl idBoolChecked.canonical), [], origin⟩
      , ⟨thBetaConstX, .inference (.beta betaConstXChecked), [], origin⟩
      , ⟨thConstTT, .inference (.inst mapletTForX thBetaConstX), [1], origin⟩
      , ⟨thBetaLhsG, .inference (.beta betaLhsGChecked), [], origin⟩
      , ⟨thBetaLhsConstT, .inference (.inst mapletConstTForG thBetaLhsG), [3], origin⟩ ] =
      some c4 :=
    replayFrom_cons_eq (ruleWitness policy) step0 <|
    replayFrom_cons_eq (ruleWitness policy) step1 <|
    replayFrom_cons_eq (ruleWitness policy) step2 <|
    replayFrom_cons_eq (ruleWitness policy) step3 <|
    replayFrom_cons_eq (ruleWitness policy) step4 rfl
  have hpMid : DerivationGraph.replayFrom (ruleWitness policy) c9
      [ ⟨thLhsConstT, .inference (.eqMp thSymLhs thConstTT), [9, 2], origin⟩
      , ⟨thAssImp, .inference (.assume impABCanonical), [], origin⟩
      , ⟨thAssA, .inference (.assume aCanonical), [], origin⟩
      , ⟨thPairEq, .inference (.eqMp thAssImp thAssA), [11, 12], origin⟩
      , ⟨thReflConstT, .inference (.refl constTCanonical), [], origin⟩
      , ⟨thAppConstT, .inference (.mkComb thPairEq thReflConstT), [13, 14], origin⟩
      , ⟨thRhsConstT, .inference (.eqMp thAppConstT thLhsConstT), [15, 10], origin⟩
      , ⟨thBetaRhsG, .inference (.beta betaRhsGChecked), [], origin⟩
      , ⟨thBetaRhsConstT, .inference (.inst mapletConstTForG thBetaRhsG), [17], origin⟩
      , ⟨thConstTAEqB, .inference (.eqMp thBetaRhsConstT thRhsConstT), [18, 16], origin⟩
      , ⟨thConstTA, .inference (.inst mapletAForX thBetaConstX), [1], origin⟩ ] =
      some c20 :=
    replayFrom_cons_eq (ruleWitness policy) step10 <|
    replayFrom_cons_eq (ruleWitness policy) step11 <|
    replayFrom_cons_eq (ruleWitness policy) step12 <|
    replayFrom_cons_eq (ruleWitness policy) step13 <|
    replayFrom_cons_eq (ruleWitness policy) step14 <|
    replayFrom_cons_eq (ruleWitness policy) step15 <|
    replayFrom_cons_eq (ruleWitness policy) step16 <|
    replayFrom_cons_eq (ruleWitness policy) step17 <|
    replayFrom_cons_eq (ruleWitness policy) step18 <|
    replayFrom_cons_eq (ruleWitness policy) step19 <|
    replayFrom_cons_eq (ruleWitness policy) step20 rfl
  have hpEnd : DerivationGraph.replayFrom (ruleWitness policy) c25
      [ ⟨thTEqB, .inference (.trans thSymConstTA thConstTAEqB), [25, 19], origin⟩
      , ⟨thMP, .inference (.eqMp thTEqB thT), [26, 0], origin⟩ ] = some c27 :=
    replayFrom_cons_eq (ruleWitness policy) step26 <|
    replayFrom_cons_eq (ruleWitness policy) step27 rfl
  unfold DerivationGraph.replay thMPReceipts
  exact DerivationGraph.replayFrom_append (ruleWitness policy)
    (DerivationGraph.replayFrom_append (ruleWitness policy)
      (DerivationGraph.replayFrom_append (ruleWitness policy)
        (DerivationGraph.replayFrom_append (ruleWitness policy) hp0 hsym1)
        hpMid)
      hsym2)
    hpEnd

/-! ### The 5-step Modus Ponens elimination gadget (`mpStep`) -/

/-- `p` is strictly smaller than `imp(p, q)` as a `DBTerm`, so `p ≠ imp(p, q)`. -/
theorem ne_impDB'_left (p q : DBTerm) : p ≠ impDB' p q := by
  intro h
  have hsz := congrArg sizeOf h
  simp only [impDB', CanonicalTerm.equalityDB, DBTerm.app.sizeOf_spec] at hsz
  omega

/-- Maplet list `[(p, a), (q, b)]` instantiating `thMP` for a premise `p` and Horn tail `q`. -/
def mpMaplets (p : Pattern) (ps : List Pattern) (c : Pattern) :
    List SourceSubstitution.TermMaplet :=
  [(encodeJudgmentChecked p, .var aVar.name aVar.ty),
   (encodeHornChecked ps c, .var bVar.name bVar.ty)]

/-- The 5 intermediate theorems of eliminating one premise `p` from `encodeHorn (p :: ps) c`. -/
def mpInstTheorem (p : Pattern) (ps : List Pattern) (c : Pattern) : Theorem :=
  Theorem.emptyResult {encodeHorn (p :: ps) c, encodeJudgment p} (encodeHorn ps c)

def mpDeduct1Theorem (thImp : Theorem) (p : Pattern) (ps : List Pattern) (c : Pattern) :
    Theorem :=
  Theorem.preserveAxiomsResult thImp {encodeJudgment p}
    (CanonicalTerm.equalityOfSameType (encodeHorn (p :: ps) c) (encodeHorn ps c) rfl)

def mpCut1Theorem (thImp : Theorem) (p : Pattern) (ps : List Pattern) (c : Pattern) :
    Theorem :=
  Theorem.preserveAxiomsResult thImp {encodeJudgment p} (encodeHorn ps c)

def mpDeduct2Theorem (thP thImp : Theorem) (p : Pattern) (ps : List Pattern) (c : Pattern) :
    Theorem :=
  Theorem.unionResult thP thImp ∅
    (CanonicalTerm.equalityOfSameType (encodeJudgment p) (encodeHorn ps c) rfl)

def mpResultTheorem (thP thImp : Theorem) (ps : List Pattern) (c : Pattern) : Theorem :=
  Theorem.unionResult thP thImp ∅ (encodeHorn ps c)

private theorem mpInst_sem (p : Pattern) (ps : List Pattern) (c : Pattern) :
    (InferenceRequest.inst (mpMaplets p ps c) thMP).Semantics (mpInstTheorem p ps c) := by
  have hadm : SourceSubstitution.TermMapletsAdmissible (mpMaplets p ps c) := by
    intro e he
    simp only [mpMaplets, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp
    ((SourceSubstitution.admitTermSubstitution_isSome_iff (mpMaplets p ps c)).mpr hadm)
  have hraw : sub.raw = SourceSubstitution.termSubstitution (mpMaplets p ps c) :=
    SourceSubstitution.admittedTermSubstitution_raw hsub
  have ha : sub.raw.applyDB (.free aVar) = (encodeJudgment p).term := by
    rw [hraw]
    have hlu : (SourceSubstitution.termSubstitution (mpMaplets p ps c)).lookup
        ((SourceSubstitution.termSubstitution (mpMaplets p ps c)).types.applyVar aVar) =
        some (encodeJudgmentChecked p) := by
      simp [SourceSubstitution.termSubstitution, SourceSubstitution.termEntries, mpMaplets,
        TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar, aVar]
    rw [TermSubst.applyDB_free_of_lookup_some _ _ _ hlu]
    exact congrArg CanonicalTerm.term (encodeJudgmentChecked_canonical p)
  have hb : sub.raw.applyDB (.free bVar) = (encodeHorn ps c).term := by
    rw [hraw]
    have hlu : (SourceSubstitution.termSubstitution (mpMaplets p ps c)).lookup
        ((SourceSubstitution.termSubstitution (mpMaplets p ps c)).types.applyVar bVar) =
        some (encodeHornChecked ps c) := by
      simp [SourceSubstitution.termSubstitution, SourceSubstitution.termEntries, mpMaplets,
        TermSubst.lookup, TermSubst.keySame, TypeSubst.applyVar, aVar, bVar, Name.global]
    rw [TermSubst.applyDB_free_of_lookup_some _ _ _ hlu]
    exact congrArg CanonicalTerm.term (encodeHornChecked_canonical ps c)
  have himp : sub.raw.applyDB impABCanonical.term = (encodeHorn (p :: ps) c).term := by
    rw [impABCanonical_term, encodeHorn_cons_term]
    have hlhs : sub.raw.applyDB lhsImpFnDB = lhsImpFnDB :=
      dbTermGroundConst_lhsImpFnDB.applyDB_eq_self sub.raw
    have htyEndo : sub.raw.types.apply boolEndoPredTy = boolEndoPredTy :=
      TypeSubst.apply_eq_self_of_noVars _
        (tyNoVars_function (tyNoVars_function tyNoVars_bool tyNoVars_bool) tyNoVars_bool)
    simp only [impDB', rhsImpFnDB, CanonicalTerm.equalityDB, TermSubst.applyDB_app,
      TermSubst.applyDB_const, TermSubst.applyDB_abs, TermSubst.applyDB_bound,
      TypeSubst.apply_equality, TypeSubst.apply_bool, TypeSubst.apply_function,
      htyEndo, hlhs, ha, hb]
  refine ⟨sub, hsub, rfl, ?_, hb.symm⟩
  intro t
  simp only [mpInstTheorem, thMP, Theorem.emptyResult, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨impABCanonical, Or.inl rfl, himp.symm⟩
    · exact ⟨aCanonical, Or.inr rfl, ha.symm⟩
  · rintro ⟨src, rfl | rfl, hterm⟩
    · left
      apply CanonicalTerm.ext_term
      exact hterm.trans himp
    · right
      apply CanonicalTerm.ext_term
      exact hterm.trans ha

private theorem mpDeduct1_sem {thImp : Theorem} {p : Pattern} {ps : List Pattern} {c : Pattern}
    (hseq : thImp.sequent = ⟨∅, encodeHorn (p :: ps) c⟩) :
    (InferenceRequest.deductAntisym thImp (mpInstTheorem p ps c)).Semantics
      (mpDeduct1Theorem thImp p ps c) := by
  have hne : encodeJudgment p ≠ encodeHorn (p :: ps) c := fun h =>
    ne_impDB'_left (encodeJudgment p).term (encodeHorn ps c).term (congrArg CanonicalTerm.term h)
  refine ⟨CanonicalTerm.equalityOfSameType (encodeHorn (p :: ps) c) (encodeHorn ps c) rfl, ?_, ?_⟩
  · rw [hseq]; exact CanonicalTerm.equalityOfSameType_semantics (encodeHorn (p :: ps) c) (encodeHorn ps c) rfl
  · refine ⟨by simp [mpDeduct1Theorem, mpInstTheorem, Theorem.preserveAxiomsResult,
        Theorem.emptyResult], ?_, rfl⟩
    rw [hseq]
    ext t
    simp only [mpDeduct1Theorem, mpInstTheorem, Theorem.preserveAxiomsResult,
      Theorem.emptyResult, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, and_false, false_or]
    constructor
    · intro ht; subst ht; exact ⟨hne, Or.inr rfl⟩
    · rintro ⟨hne', rfl | rfl⟩
      · exact False.elim (hne' rfl)
      · rfl

private theorem mpCut1_sem {thImp : Theorem} {p : Pattern} {ps : List Pattern} {c : Pattern}
    (hseq : thImp.sequent = ⟨∅, encodeHorn (p :: ps) c⟩) :
    (InferenceRequest.eqMp (mpDeduct1Theorem thImp p ps c) thImp).Semantics
      (mpCut1Theorem thImp p ps c) := by
  refine ⟨encodeHorn (p :: ps) c, encodeHorn ps c, ⟨rfl, rfl⟩, by rw [hseq], ?_⟩
  refine ⟨by simp [mpCut1Theorem, mpDeduct1Theorem, Theorem.preserveAxiomsResult], ?_, rfl⟩
  rw [hseq]
  simp [mpCut1Theorem, mpDeduct1Theorem, Theorem.preserveAxiomsResult]

private theorem mpDeduct2_sem {thP thImp : Theorem} {p : Pattern} {ps : List Pattern} {c : Pattern}
    (hseqP : thP.sequent = encodeSequent p) :
    (InferenceRequest.deductAntisym thP (mpCut1Theorem thImp p ps c)).Semantics
      (mpDeduct2Theorem thP thImp p ps c) := by
  refine ⟨CanonicalTerm.equalityOfSameType (encodeJudgment p) (encodeHorn ps c) rfl, ?_, ?_⟩
  · rw [hseqP]; exact CanonicalTerm.equalityOfSameType_semantics (encodeJudgment p) (encodeHorn ps c) rfl
  · refine ⟨rfl, ?_, rfl⟩
    rw [hseqP]
    ext t
    simp [mpDeduct2Theorem, mpCut1Theorem, encodeSequent, Theorem.unionResult,
      Theorem.preserveAxiomsResult]

private theorem mpResult_sem {thP thImp : Theorem} {p : Pattern} {ps : List Pattern} {c : Pattern}
    (hseqP : thP.sequent = encodeSequent p) :
    (InferenceRequest.eqMp (mpDeduct2Theorem thP thImp p ps c) thP).Semantics
      (mpResultTheorem thP thImp ps c) := by
  refine ⟨encodeJudgment p, encodeHorn ps c, ⟨rfl, rfl⟩, by rw [hseqP]; rfl, ?_⟩
  refine ⟨?_, ?_, rfl⟩
  · simp [mpResultTheorem, mpDeduct2Theorem, Theorem.unionResult]
  · rw [hseqP]
    simp [mpResultTheorem, mpDeduct2Theorem, encodeSequent, Theorem.unionResult]

/-- Build the 5-step `HOLComponent` eliminating premise `p` via `thMP`. -/
def mpStepComponent (policy : AxiomPolicy) [DecidablePred policy]
    (p : Pattern) (ps : List Pattern) (c : Pattern)
    (thP thImp : Theorem)
    (cP cImp : HOLComponent policy) : HOLComponent policy :=
  let s1 := mpInstTheorem p ps c
  let c1 : HOLComponent policy :=
    .node () (.inference (.inst (mpMaplets p ps c) thMP), s1) [thMPComponent policy]
  let s2 := mpDeduct1Theorem thImp p ps c
  let c2 : HOLComponent policy :=
    .node () (.inference (.deductAntisym thImp s1), s2) [cImp, c1]
  let s3 := mpCut1Theorem thImp p ps c
  let c3 : HOLComponent policy :=
    .node () (.inference (.eqMp s2 thImp), s3) [c2, cImp]
  let s4 := mpDeduct2Theorem thP thImp p ps c
  let c4 : HOLComponent policy :=
    .node () (.inference (.deductAntisym thP s3), s4) [cP, c3]
  .node () (.inference (.eqMp s4 thP), mpResultTheorem thP thImp ps c) [c4, cP]

theorem mpStepComponent_meaning (policy : AxiomPolicy) [DecidablePred policy]
    {b : Unit → Bank Theorem} {p : Pattern} {ps : List Pattern} {c : Pattern}
    {thP thImp : Theorem} {cP cImp : HOLComponent policy}
    (hseqP : thP.sequent = encodeSequent p)
    (hseqImp : thImp.sequent = ⟨∅, encodeHorn (p :: ps) c⟩)
    (hcP : cP.meaning (Authority.interpret (ruleWitness policy)) b = some thP)
    (hcImp : cImp.meaning (Authority.interpret (ruleWitness policy)) b = some thImp) :
    (mpStepComponent policy p ps c thP thImp cP cImp).meaning
      (Authority.interpret (ruleWitness policy)) b =
      some (mpResultTheorem thP thImp ps c) := by
  let s1 := mpInstTheorem p ps c
  let c1 : HOLComponent policy :=
    .node () (.inference (.inst (mpMaplets p ps c) thMP), s1) [thMPComponent policy]
  let s2 := mpDeduct1Theorem thImp p ps c
  let c2 : HOLComponent policy :=
    .node () (.inference (.deductAntisym thImp s1), s2) [cImp, c1]
  let s3 := mpCut1Theorem thImp p ps c
  let c3 : HOLComponent policy :=
    .node () (.inference (.eqMp s2 thImp), s3) [c2, cImp]
  let s4 := mpDeduct2Theorem thP thImp p ps c
  let c4 : HOLComponent policy :=
    .node () (.inference (.deductAntisym thP s3), s4) [cP, c3]
  have h1 : c1.meaning (Authority.interpret (ruleWitness policy)) b = some s1 :=
    qdagInf1_meaning (thMPComponent_meaning policy b) rfl (mpInst_sem p ps c)
  have h2 : c2.meaning (Authority.interpret (ruleWitness policy)) b = some s2 :=
    qdagInf2_meaning hcImp h1 rfl (mpDeduct1_sem hseqImp)
  have h3 : c3.meaning (Authority.interpret (ruleWitness policy)) b = some s3 :=
    qdagInf2_meaning h2 hcImp rfl (mpCut1_sem hseqImp)
  have h4 : c4.meaning (Authority.interpret (ruleWitness policy)) b = some s4 :=
    qdagInf2_meaning hcP h3 rfl (mpDeduct2_sem hseqP)
  exact qdagInf2_meaning h4 hcP rfl (mpResult_sem hseqP)

/-- Emit 5 `ProofExecution.Receipt`s eliminating premise `p` (at `pIdx`) from `thImp` (at `impIdx`),
referencing the shared `thMP` at `thMPRootIdx` when the current cache size is `base`.
The result lands at index `base + 4`. -/
def mpStepReceipts (origin : ProofExecution.Origin)
    (p : Pattern) (ps : List Pattern) (c : Pattern)
    (thP thImp : Theorem) (pIdx impIdx base : Nat) : List ProofExecution.Receipt :=
  let s1 := mpInstTheorem p ps c
  let s2 := mpDeduct1Theorem thImp p ps c
  let s3 := mpCut1Theorem thImp p ps c
  let s4 := mpDeduct2Theorem thP thImp p ps c
  [ ⟨s1, .inference (.inst (mpMaplets p ps c) thMP), [thMPRootIdx], origin⟩
  , ⟨s2, .inference (.deductAntisym thImp s1), [impIdx, base], origin⟩
  , ⟨s3, .inference (.eqMp s2 thImp), [base + 1, impIdx], origin⟩
  , ⟨s4, .inference (.deductAntisym thP s3), [pIdx, base + 2], origin⟩
  , ⟨mpResultTheorem thP thImp ps c, .inference (.eqMp s4 thP), [base + 3, pIdx], origin⟩ ]

theorem mpStepReceipts_length (origin : ProofExecution.Origin)
    (p : Pattern) (ps : List Pattern) (c : Pattern)
    (thP thImp : Theorem) (pIdx impIdx base : Nat) :
    (mpStepReceipts origin p ps c thP thImp pIdx impIdx base).length = 5 := rfl

theorem mpStepReceipts_replay {policy : AxiomPolicy} [DecidablePred policy]
    (origin : ProofExecution.Origin) (cache : Array Theorem)
    {p : Pattern} {ps : List Pattern} {c : Pattern}
    {thP thImp : Theorem} {pIdx impIdx : Nat}
    (hmp : cache[thMPRootIdx]? = some thMP)
    (hp : cache[pIdx]? = some thP)
    (himp : cache[impIdx]? = some thImp)
    (hseqP : thP.sequent = encodeSequent p)
    (hseqImp : thImp.sequent = ⟨∅, encodeHorn (p :: ps) c⟩) :
    ∃ next,
      next = ((((cache.push (mpInstTheorem p ps c)).push (mpDeduct1Theorem thImp p ps c)).push
        (mpCut1Theorem thImp p ps c)).push (mpDeduct2Theorem thP thImp p ps c)).push
        (mpResultTheorem thP thImp ps c) ∧
      DerivationGraph.replayFrom (ruleWitness policy) cache
        (mpStepReceipts origin p ps c thP thImp pIdx impIdx cache.size) = some next ∧
      next.size = cache.size + 5 ∧
      next[cache.size + 4]? = some (mpResultTheorem thP thImp ps c) ∧
      ∀ i < cache.size, next[i]? = cache[i]? := by
  let s1 := mpInstTheorem p ps c
  let s2 := mpDeduct1Theorem thImp p ps c
  let s3 := mpCut1Theorem thImp p ps c
  let s4 := mpDeduct2Theorem thP thImp p ps c
  let s5 := mpResultTheorem thP thImp ps c
  let c1 := cache.push s1
  let c2 := c1.push s2
  let c3 := c2.push s3
  let c4 := c3.push s4
  let c5 := c4.push s5
  have hpLt : pIdx < cache.size := (Array.getElem?_eq_some_iff.mp hp).1
  have himpLt : impIdx < cache.size := (Array.getElem?_eq_some_iff.mp himp).1
  have hr1 : (⟨s1, .inference (.inst (mpMaplets p ps c) thMP), [thMPRootIdx], origin⟩ :
      ProofExecution.Receipt).replay (ruleWitness policy) cache = some c1 :=
    receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, hmp, RuleRequest.premises,
        InferenceRequest.premises]) (mpInst_sem p ps c)
  have h1_imp : c1[impIdx]? = some thImp :=
    (array_getElem?_push_lt cache s1 impIdx himpLt).trans himp
  have h1_base : c1[cache.size]? = some s1 := array_getElem?_push_eq cache s1 cache.size rfl
  have hr2 : (⟨s2, .inference (.deductAntisym thImp s1), [impIdx, cache.size], origin⟩ :
      ProofExecution.Receipt).replay (ruleWitness policy) c1 = some c2 :=
    receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, h1_imp, h1_base, RuleRequest.premises,
        InferenceRequest.premises]) (mpDeduct1_sem hseqImp)
  have hs1 : c1.size = cache.size + 1 := by simp [c1]
  have h2_1 : c2[cache.size + 1]? = some s2 := array_getElem?_push_eq c1 s2 (cache.size + 1) hs1
  have h2_imp : c2[impIdx]? = some thImp :=
    (array_getElem?_push_lt c1 s2 impIdx (by omega)).trans h1_imp
  have hr3 : (⟨s3, .inference (.eqMp s2 thImp), [cache.size + 1, impIdx], origin⟩ :
      ProofExecution.Receipt).replay (ruleWitness policy) c2 = some c3 :=
    receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, h2_1, h2_imp, RuleRequest.premises,
        InferenceRequest.premises]) (mpCut1_sem hseqImp)
  have hs2 : c2.size = cache.size + 2 := by simp [c2, hs1]
  have h3_p : c3[pIdx]? = some thP := by
    simp only [c3, c2, c1, Array.getElem?_push, Array.size_push]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hp
  have h3_2 : c3[cache.size + 2]? = some s3 := array_getElem?_push_eq c2 s3 (cache.size + 2) hs2
  have hr4 : (⟨s4, .inference (.deductAntisym thP s3), [pIdx, cache.size + 2], origin⟩ :
      ProofExecution.Receipt).replay (ruleWitness policy) c3 = some c4 :=
    receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, h3_p, h3_2, RuleRequest.premises,
        InferenceRequest.premises]) (mpDeduct2_sem hseqP)
  have hs3 : c3.size = cache.size + 3 := by simp [c3, hs2]
  have h4_3 : c4[cache.size + 3]? = some s4 := array_getElem?_push_eq c3 s4 (cache.size + 3) hs3
  have h4_p : c4[pIdx]? = some thP :=
    (array_getElem?_push_lt c3 s4 pIdx (by omega)).trans h3_p
  have hr5 : (⟨s5, .inference (.eqMp s4 thP), [cache.size + 3, pIdx], origin⟩ :
      ProofExecution.Receipt).replay (ruleWitness policy) c4 = some c5 :=
    receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, h4_3, h4_p, RuleRequest.premises,
        InferenceRequest.premises]) (mpResult_sem hseqP)
  have hs4 : c4.size = cache.size + 4 := by simp [c4, hs3]
  refine ⟨c5, rfl, ?_, by simp [c5, hs4], array_getElem?_push_eq c4 s5 (cache.size + 4) hs4, ?_⟩
  · exact replayFrom_cons_eq (ruleWitness policy) hr1 <|
      replayFrom_cons_eq (ruleWitness policy) hr2 <|
      replayFrom_cons_eq (ruleWitness policy) hr3 <|
      replayFrom_cons_eq (ruleWitness policy) hr4 <|
      replayFrom_cons_eq (ruleWitness policy) hr5 rfl
  · intro i hi
    simp only [c5, c4, c3, c2, c1, Array.getElem?_push, Array.size_push]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### The 3-step Rule Unwrap gadget (`ruleUnwrap`) -/

/-- Reflexivity theorem `∅ ⊢ encodeRuleInstance ri = encodeRuleInstance ri`. -/
def ruleTagTheorem (ri : InferenceChecker.RuleInstance) : Theorem :=
  Theorem.emptyResult ∅ (ruleTag ri)

/-- Axiom theorem `{encodeRuleAxiom ri ps c} ⊢ (ruleTag ri = encodeHorn ps c)`. -/
def ruleAxiomTheorem (ri : InferenceChecker.RuleInstance)
    (premises : List Pattern) (conclusion : Pattern) : Theorem :=
  Theorem.axiomResult (encodeRuleAxiom ri premises conclusion)
    (encodeRuleAxiom_isBool ri premises conclusion)

/-- Unwrapped Horn theorem `{encodeRuleAxiom ri ps c} ⊢ encodeHorn ps c`. -/
def ruleHornTheorem (ri : InferenceChecker.RuleInstance)
    (premises : List Pattern) (conclusion : Pattern) : Theorem :=
  Theorem.preserveAxiomsResult (ruleAxiomTheorem ri premises conclusion) ∅
    (encodeHorn premises conclusion)

/-- Build the 3-step `HOLComponent` unwrapping one GSLT rule axiom into
`{encodeRuleAxiom ri ps c} ⊢ encodeHorn ps c`. -/
def ruleUnwrapComponent (definition : ValidatedCalculusLanguageDef)
    (ri : InferenceChecker.RuleInstance) (premises : List Pattern) (conclusion : Pattern) :
    HOLComponent (gsltPolicy definition) :=
  let cTag : HOLComponent (gsltPolicy definition) :=
    .node () (.inference (.refl (encodeRuleInstance ri)), ruleTagTheorem ri) []
  let cAx : HOLComponent (gsltPolicy definition) :=
    .node () (.axiom (encodeRuleAxiom ri premises conclusion),
      ruleAxiomTheorem ri premises conclusion) []
  .node () (.inference (.eqMp (ruleAxiomTheorem ri premises conclusion) (ruleTagTheorem ri)),
    ruleHornTheorem ri premises conclusion) [cAx, cTag]

theorem ruleUnwrapComponent_meaning {definition : ValidatedCalculusLanguageDef}
    {b : Unit → Bank Theorem} {ri : InferenceChecker.RuleInstance}
    {premises : List Pattern} {conclusion : Pattern}
    (happ : InferenceChecker.RuleApplication definition ri premises conclusion) :
    (ruleUnwrapComponent definition ri premises conclusion).meaning
      (Authority.interpret (ruleWitness (gsltPolicy definition))) b =
      some (ruleHornTheorem ri premises conclusion) := by
  have hTag := qdagInf_meaning (policy := gsltPolicy definition) (b := b) (children := []) rfl
    (show (InferenceRequest.refl (encodeRuleInstance ri)).Semantics (ruleTagTheorem ri) from
      ⟨ruleTag ri, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩)
  have hAx := qdagNode_meaning (policy := gsltPolicy definition) (b := b) (children := [])
    (req := .axiom (encodeRuleAxiom ri premises conclusion)) rfl rfl
    (show (RuleRequest.axiom (encodeRuleAxiom ri premises conclusion)).Semantics
        (gsltPolicy definition) (ruleAxiomTheorem ri premises conclusion) from
      ⟨rfl, ⟨ri, premises, conclusion, happ, rfl⟩,
        encodeRuleAxiom_isBool ri premises conclusion, rfl, rfl, rfl⟩)
  refine qdagInf_meaning (policy := gsltPolicy definition) (b := b) (children := [_, _])
    (by simp [Tree.arguments, hAx, hTag, InferenceRequest.premises]) ?_
  refine ⟨ruleTag ri, encodeHorn premises conclusion, ⟨rfl, rfl⟩, rfl, ?_⟩
  simp [HasParts, ruleHornTheorem, ruleAxiomTheorem, ruleTagTheorem,
    Theorem.preserveAxiomsResult, Theorem.axiomResult, Theorem.emptyResult, encodeRuleAxiom]

/-- Emit 3 `ProofExecution.Receipt`s unwrapping one GSLT rule axiom when cache size is `base`.
Result lands at index `base + 2`. -/
def ruleUnwrapReceipts (origin : ProofExecution.Origin)
    (ri : InferenceChecker.RuleInstance) (premises : List Pattern) (conclusion : Pattern)
    (base : Nat) : List ProofExecution.Receipt :=
  [ ⟨ruleTagTheorem ri, .inference (.refl (encodeRuleInstance ri)), [], origin⟩
  , ⟨ruleAxiomTheorem ri premises conclusion,
      .axiom (encodeRuleAxiom ri premises conclusion), [], origin⟩
  , ⟨ruleHornTheorem ri premises conclusion,
      .inference (.eqMp (ruleAxiomTheorem ri premises conclusion) (ruleTagTheorem ri)),
      [base + 1, base], origin⟩ ]

theorem ruleUnwrapReceipts_length (origin : ProofExecution.Origin)
    (ri : InferenceChecker.RuleInstance) (premises : List Pattern) (conclusion : Pattern)
    (base : Nat) :
    (ruleUnwrapReceipts origin ri premises conclusion base).length = 3 := rfl

theorem ruleUnwrapReceipts_replay {definition : ValidatedCalculusLanguageDef}
    (origin : ProofExecution.Origin) (cache : Array Theorem)
    {ri : InferenceChecker.RuleInstance} {premises : List Pattern} {conclusion : Pattern}
    (happ : InferenceChecker.RuleApplication definition ri premises conclusion) :
    ∃ next,
      next = ((cache.push (ruleTagTheorem ri)).push
        (ruleAxiomTheorem ri premises conclusion)).push
        (ruleHornTheorem ri premises conclusion) ∧
      DerivationGraph.replayFrom (ruleWitness (gsltPolicy definition)) cache
        (ruleUnwrapReceipts origin ri premises conclusion cache.size) = some next ∧
      next.size = cache.size + 3 ∧
      next[cache.size + 2]? = some (ruleHornTheorem ri premises conclusion) ∧
      ∀ i < cache.size, next[i]? = cache[i]? := by
  let c1 := cache.push (ruleTagTheorem ri)
  let c2 := c1.push (ruleAxiomTheorem ri premises conclusion)
  let c3 := c2.push (ruleHornTheorem ri premises conclusion)
  have hr1 : (⟨ruleTagTheorem ri, .inference (.refl (encodeRuleInstance ri)), [], origin⟩ :
      ProofExecution.Receipt).replay (ruleWitness (gsltPolicy definition)) cache = some c1 :=
    receipt_replay_step rfl
      ⟨ruleTag ri, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩
  have hr2 : (⟨ruleAxiomTheorem ri premises conclusion,
      .axiom (encodeRuleAxiom ri premises conclusion), [], origin⟩ :
      ProofExecution.Receipt).replay (ruleWitness (gsltPolicy definition)) c1 = some c2 :=
    receipt_replay_step rfl
      ⟨rfl, ⟨ri, premises, conclusion, happ, rfl⟩,
        encodeRuleAxiom_isBool ri premises conclusion, rfl, rfl, rfl⟩
  have hs1 : c1.size = cache.size + 1 := by simp [c1]
  have h2_1 : c2[cache.size + 1]? = some (ruleAxiomTheorem ri premises conclusion) :=
    array_getElem?_push_eq c1 _ (cache.size + 1) hs1
  have h2_0 : c2[cache.size]? = some (ruleTagTheorem ri) :=
    (array_getElem?_push_lt c1 _ cache.size (by omega)).trans
      (array_getElem?_push_eq cache _ cache.size rfl)
  have hr3 : (⟨ruleHornTheorem ri premises conclusion,
      .inference (.eqMp (ruleAxiomTheorem ri premises conclusion) (ruleTagTheorem ri)),
      [cache.size + 1, cache.size], origin⟩ : ProofExecution.Receipt).replay
      (ruleWitness (gsltPolicy definition)) c2 = some c3 := by
    refine receipt_replay_step
      (by simp [DerivationGraph.lookupPremises, h2_1, h2_0, RuleRequest.premises,
        InferenceRequest.premises]) ?_
    refine ⟨ruleTag ri, encodeHorn premises conclusion, ⟨rfl, rfl⟩, rfl, ?_⟩
    simp [HasParts, ruleHornTheorem, ruleAxiomTheorem, ruleTagTheorem,
      Theorem.preserveAxiomsResult, Theorem.axiomResult, Theorem.emptyResult, encodeRuleAxiom]
  have hs2 : c2.size = cache.size + 2 := by simp [c2, hs1]
  refine ⟨c3, rfl, ?_, by simp [c3, hs2], array_getElem?_push_eq c2 _ (cache.size + 2) hs2, ?_⟩
  · exact replayFrom_cons_eq (ruleWitness (gsltPolicy definition)) hr1 <|
      replayFrom_cons_eq (ruleWitness (gsltPolicy definition)) hr2 <|
      replayFrom_cons_eq (ruleWitness (gsltPolicy definition)) hr3 rfl
  · intro i hi
    simp only [c3, c2, c1, Array.getElem?_push, Array.size_push]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### Direct tree compilation of `InferenceChecker.Derivation` to `HOLComponent` -/

/-- Eliminate a list of already-compiled premise `(Theorem, Component)` pairs against a Horn
theorem `thImp : ∅ ⊢ encodeHorn ps c`, returning the final theorem and `Component`. -/
def foldMpComponent (definition : ValidatedCalculusLanguageDef) (c : Pattern) :
    (ps : List Pattern) →
    Theorem → HOLComponent (gsltPolicy definition) →
    List (Theorem × HOLComponent (gsltPolicy definition)) →
    Theorem × HOLComponent (gsltPolicy definition)
  | [], thImp, cImp, _ => (thImp, cImp)
  | p :: ps, thImp, cImp, (thP, cP) :: rest =>
      let nextTh := mpResultTheorem thP thImp ps c
      let nextC := mpStepComponent (gsltPolicy definition) p ps c thP thImp cP cImp
      foldMpComponent definition c ps nextTh nextC rest
  | _ :: _, thImp, cImp, [] => (thImp, cImp)

mutual
/-- Compile any `InferenceChecker.Derivation definition pat` directly into its paired
`(Theorem, HOLComponent (gsltPolicy definition))`. -/
def compileDerivationPair (definition : ValidatedCalculusLanguageDef) :
    {pat : Pattern} → InferenceChecker.Derivation definition pat →
    Theorem × HOLComponent (gsltPolicy definition)
  | pat, .byRule (premises := premises) ri _ children =>
      let compiledChildren := compileDerivationListPair definition children
      foldMpComponent definition pat premises
        (ruleHornTheorem ri premises pat)
        (ruleUnwrapComponent definition ri premises pat)
        compiledChildren

/-- Compile a `DerivationList` into paired `(Theorem, Component)` outputs. -/
def compileDerivationListPair (definition : ValidatedCalculusLanguageDef) :
    {premises : List Pattern} → InferenceChecker.DerivationList definition premises →
    List (Theorem × HOLComponent (gsltPolicy definition))
  | _, .nil => []
  | _, .cons head tail =>
      compileDerivationPair definition head :: compileDerivationListPair definition tail
end

theorem compileDerivationListPair_length (definition : ValidatedCalculusLanguageDef) :
    ∀ {premises : List Pattern} (ds : InferenceChecker.DerivationList definition premises),
      (compileDerivationListPair definition ds).length = premises.length
  | _, .nil => rfl
  | _, .cons _ tail => by
      simp [compileDerivationListPair, compileDerivationListPair_length definition tail]

/-- The exact HOL Light theorem produced by compiling `d`. -/
def compileDerivationTheorem (definition : ValidatedCalculusLanguageDef) {pat : Pattern}
    (d : InferenceChecker.Derivation definition pat) : Theorem :=
  (compileDerivationPair definition d).1

/-- The exact `HOLComponent (gsltPolicy definition)` produced by compiling `d`. -/
def compileDerivation (definition : ValidatedCalculusLanguageDef) {pat : Pattern}
    (d : InferenceChecker.Derivation definition pat) :
    HOLComponent (gsltPolicy definition) :=
  (compileDerivationPair definition d).2

private theorem foldMpComponent_spec (definition : ValidatedCalculusLanguageDef)
    (b : Unit → Bank Theorem) (c : Pattern) :
    ∀ (ps : List Pattern) (thImp : Theorem)
      (cImp : HOLComponent (gsltPolicy definition))
      (args : List (Theorem × HOLComponent (gsltPolicy definition))),
      thImp.sequent = ⟨∅, encodeHorn ps c⟩ →
      cImp.meaning (Authority.interpret (ruleWitness (gsltPolicy definition))) b = some thImp →
      (hlen : args.length = ps.length) →
      (∀ (i : Nat) (hi : i < ps.length),
        (args[i]'(by omega)).1.sequent = encodeSequent ps[i] ∧
        (args[i]'(by omega)).2.meaning
          (Authority.interpret (ruleWitness (gsltPolicy definition))) b =
          some (args[i]'(by omega)).1) →
      (foldMpComponent definition c ps thImp cImp args).1.sequent = encodeSequent c ∧
      (foldMpComponent definition c ps thImp cImp args).2.meaning
        (Authority.interpret (ruleWitness (gsltPolicy definition))) b =
        some (foldMpComponent definition c ps thImp cImp args).1
  | [], thImp, cImp, [], hseq, hcImp, _, _ => ⟨hseq, hcImp⟩
  | [], _, _, _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _, _, [], _, _, hlen, _ => by simp at hlen
  | p :: ps, thImp, cImp, (thP, cP) :: rest, hseq, hcImp, hlen, hargs => by
      have h0 := hargs 0 (Nat.zero_lt_succ _)
      have hnextMean := mpStepComponent_meaning (gsltPolicy definition)
        h0.1 hseq h0.2 hcImp
      have hnextSeq : (mpResultTheorem thP thImp ps c).sequent = ⟨∅, encodeHorn ps c⟩ := rfl
      refine foldMpComponent_spec definition b c ps _ _ rest hnextSeq hnextMean
        (by simpa using hlen) (fun i hi => ?_)
      have hi' := hargs (i + 1) (Nat.succ_lt_succ hi)
      exact hi'

mutual
theorem compileDerivationPair_spec (definition : ValidatedCalculusLanguageDef)
    (b : Unit → Bank Theorem) :
    ∀ {pat : Pattern} (d : InferenceChecker.Derivation definition pat),
      (compileDerivationPair definition d).1.sequent = encodeSequent pat ∧
      (compileDerivationPair definition d).2.meaning
        (Authority.interpret (ruleWitness (gsltPolicy definition))) b =
        some (compileDerivationPair definition d).1
  | pat, .byRule (premises := premises) ri happ children => by
      have hlen := compileDerivationListPair_length definition children
      have hargs := compileDerivationListPair_spec definition b children
      exact foldMpComponent_spec definition b pat premises
        (ruleHornTheorem ri premises pat) (ruleUnwrapComponent definition ri premises pat)
        (compileDerivationListPair definition children)
        rfl (ruleUnwrapComponent_meaning happ) hlen hargs

theorem compileDerivationListPair_spec (definition : ValidatedCalculusLanguageDef)
    (b : Unit → Bank Theorem) :
    ∀ {premises : List Pattern} (ds : InferenceChecker.DerivationList definition premises)
      (i : Nat) (hi : i < premises.length),
        ((compileDerivationListPair definition ds)[i]'(by
            rw [compileDerivationListPair_length]; exact hi)).1.sequent =
          encodeSequent premises[i] ∧
        ((compileDerivationListPair definition ds)[i]'(by
            rw [compileDerivationListPair_length]; exact hi)).2.meaning
          (Authority.interpret (ruleWitness (gsltPolicy definition))) b =
          some ((compileDerivationListPair definition ds)[i]'(by
            rw [compileDerivationListPair_length]; exact hi)).1
  | _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, .cons head _, 0, _ => compileDerivationPair_spec definition b head
  | _ :: _, .cons _ tail, j + 1, hi =>
      compileDerivationListPair_spec definition b tail j (Nat.lt_of_succ_lt_succ hi)
end

/-- The compiled theorem has exact sequent `⊢ GSLT_Derives (encodePattern pat)`. -/
theorem compileDerivationTheorem_sequent (definition : ValidatedCalculusLanguageDef)
    {pat : Pattern} (d : InferenceChecker.Derivation definition pat) :
    (compileDerivationTheorem definition d).sequent = encodeSequent pat :=
  (compileDerivationPair_spec definition Store.empty.bank d).1

/-- **Direct HOLR v2 Q-DAG evaluation**: `compileDerivation definition d` evaluates cleanly
on ANY initial HOLR v2 memory `m`, producing `compileDerivationTheorem definition d` and
leaving `m` unchanged. -/
theorem compileDerivation_evaluate (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) {pat : Pattern} (d : InferenceChecker.Derivation definition pat) :
    Authority.evaluate (ruleWitness (gsltPolicy definition)) m (compileDerivation definition d) =
      some (compileDerivationTheorem definition d, m) :=
  evaluate_of_meaning (compileDerivationPair_spec definition m.bank d).2

/-- Every provable GSLT pattern yields a matching theorem in `HOLLight.QDag`. -/
theorem gslt_provable_imp_qdag_yields (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) {pat : Pattern}
    (h : (Systems.GSLTCalculus.signature definition).Provable pat) :
    ∃ th, th.sequent = encodeSequent pat ∧
      HOLYields (gsltPolicy definition) m th := by
  obtain ⟨d⟩ := (Systems.GSLTCalculus.provable_iff definition pat).mp h
  exact ⟨compileDerivationTheorem definition d,
    compileDerivationTheorem_sequent definition d,
    compileDerivation definition d,
    compileDerivation_evaluate definition m d⟩

/-! ### Exact bidirectional equivalences across all four external TCB presentations -/

/-- **Exact conservative reflection for HOL Light's signature (`Systems.HOLLight`)**:
HOL Light derives `⊢ GSLT_Derives (encodePattern pat)` under `gsltPolicy definition`
IF AND ONLY IF the GSLT calculus derives `pat`. -/
theorem hol_provable_iff_gslt_provable (definition : ValidatedCalculusLanguageDef)
    (pat : Pattern) :
    (∃ th : Theorem, th.sequent = encodeSequent pat ∧
        (Systems.HOLLight.signature (gsltPolicy definition)).Provable th) ↔
      (Systems.GSLTCalculus.signature definition).Provable pat := by
  constructor
  · rintro ⟨th, hseq, hprov⟩
    exact holLight_reflects_gslt ((Systems.HOLLight.provable_iff _ th).mp hprov) hseq
  · intro hprov
    obtain ⟨th, hseq, hyields⟩ := gslt_provable_imp_qdag_yields definition Store.empty hprov
    have hlic : Authority.Licensed (Rule (gsltPolicy definition))
        (Store.empty : HOLMemory).bank := by
      intro _ i _ h
      simp [Store.empty, Bank.lookup] at h
    exact ⟨th, hseq, (Systems.HOLLight.provable_iff _ th).mpr
      ((Mettapedia.Languages.HOLLight.QDag.yields_iff (gsltPolicy definition) Store.empty hlic th).mp
        hyields)⟩

/-- **Exact conservative reflection for HOLR v2 Q-DAG (`HOLLight.QDag.Yields`)**:
for any licensed initial HOLR v2 bank `m`, HOLR v2 yields `⊢ GSLT_Derives (encodePattern pat)`
IF AND ONLY IF the GSLT calculus derives `pat`. -/
theorem qdag_yields_iff_gslt_provable (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory)
    (prior : Authority.Licensed (Rule (gsltPolicy definition)) m.bank) (pat : Pattern) :
    (∃ th : Theorem, th.sequent = encodeSequent pat ∧
        HOLYields (gsltPolicy definition) m th) ↔
      (Systems.GSLTCalculus.signature definition).Provable pat := by
  constructor
  · rintro ⟨th, hseq, hyields⟩
    exact holLight_reflects_gslt
      ((Mettapedia.Languages.HOLLight.QDag.yields_iff (gsltPolicy definition) m prior th).mp
        hyields) hseq
  · exact gslt_provable_imp_qdag_yields definition m

/-- **Exact conservative reflection for `HOLProofs` (`Obtained`)**. -/
theorem holProofs_obtained_iff_gslt_provable (definition : ValidatedCalculusLanguageDef)
    (pat : Pattern) :
    (∃ th : Theorem, th.sequent = encodeSequent pat ∧
        ProofLanguage.Obtained Systems.HOLProofs.host Systems.HOLProofs.definition
          Systems.HOLProofs.Value.states (Systems.HOLProofs.Axiom (gsltPolicy definition)) th) ↔
      (Systems.GSLTCalculus.signature definition).Provable pat := by
  constructor
  · rintro ⟨th, hseq, hobt⟩
    exact holLight_reflects_gslt ((Systems.HOLProofs.obtained_iff _ th).mp hobt) hseq
  · intro hprov
    obtain ⟨th, hseq, hhol⟩ := (hol_provable_iff_gslt_provable definition pat).mpr hprov
    exact ⟨th, hseq, (Systems.HOLProofs.obtained_iff _ th).mpr
      ((Systems.HOLLight.provable_iff _ th).mp hhol)⟩

/-- **Exact conservative reflection for OpenTheory (`PolicyPrimitiveRule`)**. -/
theorem openTheory_derives_iff_gslt_provable (definition : ValidatedCalculusLanguageDef)
    (pat : Pattern) :
    (∃ th : Theorem, th.sequent = encodeSequent pat ∧
        Derives (PolicyPrimitiveRule (gsltPolicy definition)) th) ↔
      (Systems.GSLTCalculus.signature definition).Provable pat := by
  constructor
  · rintro ⟨th, hseq, hder⟩
    exact openTheory_reflects_gslt hder hseq
  · intro hprov
    obtain ⟨th, hseq, hhol⟩ := (hol_provable_iff_gslt_provable definition pat).mpr hprov
    exact ⟨th, hseq, derives_shared _ ((Systems.HOLLight.provable_iff _ th).mp hhol)⟩

/-! ### Shared-DAG compilation of chronological GSLT proof graphs to HOLR v2 `Layout.Row` -/

/-- Exact finitary rule relation of a validated GSLT calculus: `premises` conclude `conclusion`
when some grounded `RuleInstance` (carrying rule occurrence, scoped arguments, and side
conditions) yields `(premises, conclusion)`. -/
def GSLTDagRule (definition : ValidatedCalculusLanguageDef)
    (premises : List Pattern) (conclusion : Pattern) : Prop :=
  ∃ ri : InferenceChecker.RuleInstance,
    InferenceChecker.RuleApplication definition ri premises conclusion

/-- Exact logical witness interface for chronological GSLT proof graphs:
the witness carries the rule occurrence and scoped arguments; ordered children (including
repetitions) are stored separately in `Node.parents`; nonstructural side conditions are
checked inside `instantiateRule?`; storage layout is strictly independent. -/
def gsltRuleWitness (definition : ValidatedCalculusLanguageDef) :
    RuleWitness (GSLTDagRule definition) where
  W := InferenceChecker.RuleInstance
  isInstance ri premises conclusion :=
    match InferenceChecker.instantiateRule? definition ri with
    | some (expectedPremises, expectedConclusion) =>
        decide (expectedPremises = premises ∧ expectedConclusion = conclusion)
    | none => false
  sound ri premises conclusion accepted := by
    cases hinst : InferenceChecker.instantiateRule? definition ri with
    | none => simp [hinst] at accepted
    | some pc =>
        rcases pc with ⟨ps, c⟩
        simp only [hinst, decide_eq_true_eq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        exact ⟨ri, InferenceChecker.instantiateRule?_eq_some_iff_application.mp hinst⟩
  complete premises conclusion hrule := by
    obtain ⟨ri, happ⟩ := hrule
    refine ⟨ri, ?_⟩
    rw [InferenceChecker.instantiateRule?_eq_some_iff_application.mpr happ]
    simp

/-- A chronological GSLT proof-graph node. -/
abbrev GSLTDagNode (O : Type) :=
  DerivationGraph.Node Pattern InferenceChecker.RuleInstance O

/-- Emit the `5 * ps.length` Modus Ponens receipts for one GSLT DAG node, reusing the
already-emitted HOL Light cache indices for its parents (preserving full DAG sharing!). -/
def emitMpChainReceipts (origin : ProofExecution.Origin) (c : Pattern) :
    (ps : List Pattern) → (parentHolIdxs : List Nat) →
    (hCache : Array Theorem) → (thImp : Theorem) → (impIdx : Nat) →
    Option (List ProofExecution.Receipt × Array Theorem × Nat)
  | [], [], hCache, _, impIdx => some ([], hCache, impIdx)
  | p :: ps, pIdx :: pIdxs, hCache, thImp, impIdx => do
      let thP ← hCache[pIdx]?
      let stepRs := mpStepReceipts origin p ps c thP thImp pIdx impIdx hCache.size
      let nextTh := mpResultTheorem thP thImp ps c
      let nextCache :=
        ((((hCache.push (mpInstTheorem p ps c)).push (mpDeduct1Theorem thImp p ps c)).push
          (mpCut1Theorem thImp p ps c)).push (mpDeduct2Theorem thP thImp p ps c)).push nextTh
      let nextIdx := hCache.size + 4
      let (restRs, finalCache, finalIdx) ←
        emitMpChainReceipts origin c ps pIdxs nextCache nextTh nextIdx
      some (stepRs ++ restRs, finalCache, finalIdx)
  | _, _, _, _, _ => none

theorem emitMpChainReceipts_spec {definition : ValidatedCalculusLanguageDef}
    (origin : ProofExecution.Origin) (c : Pattern) :
    ∀ (ps : List Pattern) (parentHolIdxs : List Nat)
      (hCache : Array Theorem) (thImp : Theorem) (impIdx : Nat)
      (hlen : ps.length = parentHolIdxs.length),
      hCache[thMPRootIdx]? = some thMP →
      hCache[impIdx]? = some thImp →
      thImp.sequent = ⟨∅, encodeHorn ps c⟩ →
      (∀ (i : Nat) (hi : i < ps.length),
        ∃ thP, hCache[parentHolIdxs[i]'(by omega)]? = some thP ∧
          thP.sequent = encodeSequent ps[i]) →
      ∃ rs finalCache finalIdx thOut,
        emitMpChainReceipts origin c ps parentHolIdxs hCache thImp impIdx =
          some (rs, finalCache, finalIdx) ∧
        rs.length = 5 * ps.length ∧
        DerivationGraph.replayFrom (ruleWitness (gsltPolicy definition)) hCache rs =
          some finalCache ∧
        finalCache.size = hCache.size + 5 * ps.length ∧
        finalCache[finalIdx]? = some thOut ∧
        thOut.sequent = encodeSequent c ∧
        ∀ i < hCache.size, finalCache[i]? = hCache[i]?
  | [], [], hCache, thImp, impIdx, _, _, himp, hseq, _ =>
      ⟨[], hCache, impIdx, thImp, rfl, rfl, rfl, by simp, himp, hseq, fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by simp at hlen
  | p :: ps, pIdx :: pIdxs, hCache, thImp, impIdx, hlen, hmp, himp, hseq, hparents => by
      have hlen' : ps.length = pIdxs.length := by simpa using hlen
      obtain ⟨thP, hpFound, hpSeq⟩ := hparents 0 (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at hpFound hpSeq
      obtain ⟨nextCache, hnextEq, hstepReplay, hnextSize, hnextOut, hnextOld⟩ :=
        mpStepReceipts_replay (policy := gsltPolicy definition) origin hCache
          hmp hpFound himp hpSeq hseq
      have hmpLt : thMPRootIdx < hCache.size := (Array.getElem?_eq_some_iff.mp hmp).1
      have hnextMP : nextCache[thMPRootIdx]? = some thMP :=
        (hnextOld thMPRootIdx hmpLt).trans hmp
      have hnextParents : ∀ (i : Nat) (hi : i < ps.length),
          ∃ thQ, nextCache[pIdxs[i]'(by omega)]? = some thQ ∧
            thQ.sequent = encodeSequent ps[i] := by
        intro i hi
        obtain ⟨thQ, hqFound, hqSeq⟩ := hparents (i + 1) (Nat.succ_lt_succ hi)
        dsimp only [List.getElem_cons_succ] at hqFound hqSeq
        have hqLt : pIdxs[i]'(by omega) < hCache.size :=
          (Array.getElem?_eq_some_iff.mp hqFound).1
        exact ⟨thQ, (hnextOld _ hqLt).trans hqFound, hqSeq⟩
      obtain ⟨restRs, finalCache, finalIdx, thOut, hrestEmit, hrestLen, hrestReplay,
        hrestSize, hfinalOut, hfinalSeq, hfinalOld⟩ :=
        emitMpChainReceipts_spec (definition := definition) origin c ps pIdxs nextCache
          (mpResultTheorem thP thImp ps c) (hCache.size + 4)
          hlen' hnextMP hnextOut rfl hnextParents
      refine ⟨mpStepReceipts origin p ps c thP thImp pIdx impIdx hCache.size ++ restRs,
        finalCache, finalIdx, thOut, ?_, ?_, ?_, ?_, hfinalOut, hfinalSeq, ?_⟩
      · simp only [emitMpChainReceipts, hpFound, Bind.bind, Option.bind_some, ← hnextEq, hrestEmit]
      · simp only [List.length_append, mpStepReceipts_length, hrestLen, List.length_cons]
        omega
      · exact DerivationGraph.replayFrom_append (ruleWitness (gsltPolicy definition))
          hstepReplay hrestReplay
      · rw [hrestSize, hnextSize, List.length_cons]
        omega
      · intro i hi
        exact (hfinalOld i (by omega)).trans (hnextOld i hi)

/-- Compile a suffix of chronological GSLT proof-graph nodes into shared HOL Light receipts,
maintaining `indexMap` (mapping each GSLT node index to its single HOL Light cache index). -/
def compileGSLTDagLoop {O : Type} (definition : ValidatedCalculusLanguageDef)
    (origin : ProofExecution.Origin) :
    List (GSLTDagNode O) → Array Theorem → Array Nat →
    Option (List ProofExecution.Receipt × Array Theorem × Array Nat)
  | [], hCache, indexMap => some ([], hCache, indexMap)
  | node :: rest, hCache, indexMap => do
      let parentHolIdxs ← DerivationGraph.lookupPremises indexMap node.parents
      let (premises, conclusion) ← InferenceChecker.instantiateRule? definition node.witness
      if decide (conclusion = node.conclusion ∧ premises.length = parentHolIdxs.length) then
        let unwrapRs := ruleUnwrapReceipts origin node.witness premises conclusion hCache.size
        let cAfterUnwrap :=
          ((hCache.push (ruleTagTheorem node.witness)).push
            (ruleAxiomTheorem node.witness premises conclusion)).push
            (ruleHornTheorem node.witness premises conclusion)
        let hornIdx := hCache.size + 2
        let (mpRs, cAfterNode, outIdx) ←
          emitMpChainReceipts origin conclusion premises parentHolIdxs cAfterUnwrap
            (ruleHornTheorem node.witness premises conclusion) hornIdx
        let (tailRs, finalCache, finalMap) ←
          compileGSLTDagLoop definition origin rest cAfterNode (indexMap.push outIdx)
        some (unwrapRs ++ mpRs ++ tailRs, finalCache, finalMap)
      else none

/-- Compile any chronological GSLT proof graph into a shared HOL Light `Receipt` graph
(prefixed once by the 28-node `thMPReceipts` prelude) together with the exact index map
from GSLT node positions to HOL Light cache positions. -/
def compileGSLTDag {O : Type} (definition : ValidatedCalculusLanguageDef)
    (origin : ProofExecution.Origin) (nodes : List (GSLTDagNode O)) :
    Option (List ProofExecution.Receipt × Array Nat) := do
  let prelude := thMPReceipts origin
  let hCache0 ← DerivationGraph.replay (ruleWitness (gsltPolicy definition)) prelude
  let (bodyRs, _, indexMap) ← compileGSLTDagLoop definition origin nodes hCache0 #[]
  some (prelude ++ bodyRs, indexMap)

private theorem compileGSLTDagLoop_spec {O : Type} (definition : ValidatedCalculusLanguageDef)
    (origin : ProofExecution.Origin) :
    ∀ (nodes : List (GSLTDagNode O)) (gCache : Array Pattern) (gFinal : Array Pattern)
      (hCache : Array Theorem) (indexMap : Array Nat),
      DerivationGraph.replayFrom (gsltRuleWitness definition) gCache nodes = some gFinal →
      indexMap.size = gCache.size →
      hCache[thMPRootIdx]? = some thMP →
      (∀ (i : Nat) (hi : i < gCache.size),
        ∃ holIdx th, indexMap[i]? = some holIdx ∧ hCache[holIdx]? = some th ∧
          th.sequent = encodeSequent gCache[i]) →
      ∃ rs hFinal finalMap,
        compileGSLTDagLoop definition origin nodes hCache indexMap = some (rs, hFinal, finalMap) ∧
        rs.length = (nodes.map fun n => 3 + 5 * n.parents.length).sum ∧
        DerivationGraph.replayFrom (ruleWitness (gsltPolicy definition)) hCache rs = some hFinal ∧
        finalMap.size = gFinal.size ∧
        ∀ (i : Nat) (hi : i < gFinal.size),
          ∃ holIdx th, finalMap[i]? = some holIdx ∧ hFinal[holIdx]? = some th ∧
            th.sequent = encodeSequent gFinal[i]
  | [], gCache, gFinal, hCache, indexMap, hrep, hmapSz, _, hinv => by
      have heq : gCache = gFinal := Option.some.inj hrep
      subst heq
      exact ⟨[], hCache, indexMap, rfl, rfl, rfl, hmapSz, hinv⟩
  | node :: rest, gCache, gFinal, hCache, indexMap, hrep, hmapSz, hmp, hinv => by
      simp only [DerivationGraph.replayFrom, Bind.bind, Option.bind_eq_some_iff] at hrep
      obtain ⟨gNext, hnodeRep, hrestRep⟩ := hrep
      obtain ⟨premises, hlookupG, hinstG, hgNextEq⟩ :=
        (DerivationGraph.Node.replay_eq_some_iff (gsltRuleWitness definition) gCache gNext node).mp
          hnodeRep
      have happ : InferenceChecker.RuleApplication definition node.witness premises node.conclusion := by
        simp only [gsltRuleWitness] at hinstG
        cases hinst : InferenceChecker.instantiateRule? definition node.witness with
        | none => simp [hinst] at hinstG
        | some pc =>
            rcases pc with ⟨ps', c'⟩
            simp only [hinst, decide_eq_true_eq] at hinstG
            obtain ⟨rfl, rfl⟩ := hinstG
            exact InferenceChecker.instantiateRule?_eq_some_iff_application.mp hinst
      have hinstSome := InferenceChecker.instantiateRule?_eq_some_iff_application.mpr happ
      have hpremLen : premises.length = node.parents.length :=
        DerivationGraph.lookupPremises_length gCache hlookupG
      -- Lookup corresponding HOL Light indices in `indexMap`:
      have hlookupMap :
          ∃ (parentHolIdxs : List Nat) (hparLen : parentHolIdxs.length = premises.length),
            DerivationGraph.lookupPremises indexMap node.parents = some parentHolIdxs ∧
            ∀ (i : Nat) (hi : i < premises.length),
              ∃ thP, hCache[parentHolIdxs[i]'(by omega)]? = some thP ∧
                thP.sequent = encodeSequent premises[i] := by
        have haux : ∀ (idxs : List Nat) (ps : List Pattern),
            DerivationGraph.lookupPremises gCache idxs = some ps →
            ∃ (hIdxs : List Nat) (hlen : hIdxs.length = ps.length),
              DerivationGraph.lookupPremises indexMap idxs = some hIdxs ∧
              ∀ (i : Nat) (hi : i < ps.length),
                ∃ thP, hCache[hIdxs[i]'(by omega)]? = some thP ∧
                  thP.sequent = encodeSequent ps[i] := by
          intro idxs
          induction idxs with
          | nil =>
              intro ps hlu
              have hps : ps = [] := (Option.some.inj hlu).symm
              subst hps
              exact ⟨[], rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
          | cons idx idxs ih =>
              intro ps hlu
              simp only [DerivationGraph.lookupPremises, Bind.bind, Option.bind_eq_some_iff] at hlu
              obtain ⟨p0, hp0, ps', hps', hpsEq⟩ := hlu
              have hpsCons : ps = p0 :: ps' := (Option.some.inj hpsEq).symm
              subst hpsCons
              have hlt : idx < gCache.size := (Array.getElem?_eq_some_iff.mp hp0).1
              obtain ⟨hIdx, th0, hmap0, hth0, hseq0⟩ := hinv idx hlt
              have hp0eq : gCache[idx] = p0 := by
                have := Array.getElem?_eq_getElem hlt
                exact Option.some.inj (this.symm.trans hp0)
              obtain ⟨hIdxs, hlenRest, hluRest, hinvRest⟩ := ih ps' hps'
              refine ⟨hIdx :: hIdxs, by simp [hlenRest],
                by simp [DerivationGraph.lookupPremises, hmap0, hluRest], fun i hi => ?_⟩
              cases i with
              | zero => exact ⟨th0, hth0, hp0eq ▸ hseq0⟩
              | succ j => exact hinvRest j (Nat.lt_of_succ_lt_succ hi)
        exact haux node.parents premises hlookupG
      obtain ⟨parentHolIdxs, hparLen, hluMap, hparInv⟩ := hlookupMap
      -- Step 1: Unwrap the rule axiom (3 receipts):
      obtain ⟨cUnwrap, hUnwrapEq, hUnwrapRep, hUnwrapSz, hUnwrapOut, hUnwrapOld⟩ :=
        ruleUnwrapReceipts_replay origin hCache happ
      have hmpLt : thMPRootIdx < hCache.size := (Array.getElem?_eq_some_iff.mp hmp).1
      have hUnwrapMP : cUnwrap[thMPRootIdx]? = some thMP :=
        (hUnwrapOld thMPRootIdx hmpLt).trans hmp
      have hUnwrapPar : ∀ (i : Nat) (hi : i < premises.length),
          ∃ thP, cUnwrap[parentHolIdxs[i]'(by omega)]? = some thP ∧
            thP.sequent = encodeSequent premises[i] := by
        intro i hi
        obtain ⟨thP, hfound, hseq⟩ := hparInv i hi
        have hlt : parentHolIdxs[i]'(by omega) < hCache.size :=
          (Array.getElem?_eq_some_iff.mp hfound).1
        exact ⟨thP, (hUnwrapOld _ hlt).trans hfound, hseq⟩
      -- Step 2: Emit the 5 * premises.length MP steps:
      obtain ⟨mpRs, cAfterNode, outIdx, thOut, hmpEmit, hmpLen, hmpRep, hmpSz,
        houtFound, houtSeq, hmpOld⟩ :=
        emitMpChainReceipts_spec (definition := definition) origin node.conclusion
          premises parentHolIdxs cUnwrap
          (ruleHornTheorem node.witness premises node.conclusion) (hCache.size + 2)
          hparLen.symm hUnwrapMP hUnwrapOut rfl hUnwrapPar
      have hAfterMP : cAfterNode[thMPRootIdx]? = some thMP :=
        (hmpOld thMPRootIdx (by omega)).trans hUnwrapMP
      subst hgNextEq
      have hAfterInv : ∀ (i : Nat) (hi : i < (gCache.push node.conclusion).size),
          ∃ holIdx th, (indexMap.push outIdx)[i]? = some holIdx ∧
            cAfterNode[holIdx]? = some th ∧
            th.sequent = encodeSequent (gCache.push node.conclusion)[i] := by
        intro i hi
        by_cases hlt : i < gCache.size
        · obtain ⟨holIdx, th, hmapI, hthI, hseqI⟩ := hinv i hlt
          have hholLt : holIdx < hCache.size := (Array.getElem?_eq_some_iff.mp hthI).1
          refine ⟨holIdx, th, ?_, ?_, ?_⟩
          · rw [Array.getElem?_push, ite_eq_right (by omega : i ≠ indexMap.size)]
            exact hmapI
          · exact (hmpOld holIdx (by omega)).trans ((hUnwrapOld holIdx hholLt).trans hthI)
          · rw [Array.getElem_push_lt hlt]
            exact hseqI
        · have heq : i = gCache.size := by simp at hi; omega
          subst heq
          refine ⟨outIdx, thOut, ?_, houtFound, ?_⟩
          · rw [Array.getElem?_push, ite_eq_left hmapSz.symm]
          · rw [Array.getElem_push_eq]
            exact houtSeq
      -- Step 3: Recurse on remaining nodes:
      obtain ⟨tailRs, hFinal, finalMap, htailEmit, htailLen, htailRep, htailMapSz, htailInv⟩ :=
        compileGSLTDagLoop_spec definition origin rest (gCache.push node.conclusion) gFinal cAfterNode
          (indexMap.push outIdx) hrestRep (by simp [hmapSz]) hAfterMP hAfterInv
      refine ⟨ruleUnwrapReceipts origin node.witness premises node.conclusion hCache.size ++
          mpRs ++ tailRs, hFinal, finalMap, ?_, ?_, ?_, htailMapSz, htailInv⟩
      · simp only [compileGSLTDagLoop, hluMap, hinstSome, Bind.bind, Option.bind_some,
          hparLen, and_self, decide_true, ↓reduceIte, ← hUnwrapEq, hmpEmit, htailEmit]
      · simp only [List.length_append, ruleUnwrapReceipts_length, hmpLen, htailLen,
          List.map_cons, List.sum_cons, hpremLen]
      · exact DerivationGraph.replayFrom_append (ruleWitness (gsltPolicy definition))
          (DerivationGraph.replayFrom_append (ruleWitness (gsltPolicy definition))
            hUnwrapRep hmpRep)
          htailRep

/-- **Shared-DAG compilation soundness, replay, and exact linear size equality**:
every replaying chronological GSLT proof graph compiles to a shared HOL Light proof graph
of exact length `28 + ∑ (3 + 5 * arity)` (zero tree duplication!), preserving every node's
encoded conclusion at its mapped cache address. -/
theorem compileGSLTDag_spec {O : Type} (definition : ValidatedCalculusLanguageDef)
    (origin : ProofExecution.Origin) (nodes : List (GSLTDagNode O))
    {gCache : Array Pattern}
    (hrep : DerivationGraph.replay (gsltRuleWitness definition) nodes = some gCache) :
    ∃ holNodes indexMap hCache,
      compileGSLTDag definition origin nodes = some (holNodes, indexMap) ∧
      holNodes.length = 28 + (nodes.map fun n => 3 + 5 * n.parents.length).sum ∧
      DerivationGraph.replay (ruleWitness (gsltPolicy definition)) holNodes = some hCache ∧
      indexMap.size = gCache.size ∧
      ∀ (i : Nat) (hi : i < gCache.size),
        ∃ holIdx th, indexMap[i]? = some holIdx ∧ hCache[holIdx]? = some th ∧
          th.sequent = encodeSequent gCache[i] := by
  obtain ⟨hCache0, hPreRep, _, hPreMP⟩ :=
    thMPReceipts_replay (gsltPolicy definition) origin
  obtain ⟨bodyRs, hFinal, finalMap, hloop, hbodyLen, hbodyRep, hmapSz, hinv⟩ :=
    compileGSLTDagLoop_spec definition origin nodes #[] gCache hCache0 #[]
      hrep rfl hPreMP (fun _ hi => absurd hi (Nat.not_lt_zero _))
  refine ⟨thMPReceipts origin ++ bodyRs, finalMap, hFinal, ?_, ?_, ?_, hmapSz, hinv⟩
  · simp [compileGSLTDag, hPreRep, hloop]
  · simp [List.length_append, thMPReceipts_length, hbodyLen]
  · exact DerivationGraph.replayFrom_append (ruleWitness (gsltPolicy definition))
      hPreRep hbodyRep

/-- Explicit linear upper bound on compiled HOL Light DAG size when every node has
arity at most `maxArity`. -/
theorem compileGSLTDag_size_le {O : Type} (definition : ValidatedCalculusLanguageDef)
    (origin : ProofExecution.Origin) (nodes : List (GSLTDagNode O))
    {gCache : Array Pattern} {maxArity : Nat}
    (hrep : DerivationGraph.replay (gsltRuleWitness definition) nodes = some gCache)
    (harity : ∀ n ∈ nodes, n.parents.length ≤ maxArity) :
    ∃ holNodes indexMap,
      compileGSLTDag definition origin nodes = some (holNodes, indexMap) ∧
      holNodes.length ≤ 28 + nodes.length * (3 + 5 * maxArity) := by
  obtain ⟨holNodes, indexMap, _, hcomp, hlen, -, -, -⟩ :=
    compileGSLTDag_spec definition origin nodes hrep
  refine ⟨holNodes, indexMap, hcomp, ?_⟩
  rw [hlen]
  have hsum : ∀ (ns : List (GSLTDagNode O)),
      (∀ n ∈ ns, n.parents.length ≤ maxArity) →
      (ns.map fun n => 3 + 5 * n.parents.length).sum ≤ ns.length * (3 + 5 * maxArity) := by
    intro ns
    induction ns with
    | nil => intro _; simp
    | cons n rest ih =>
        intro hbound
        have h1 : n.parents.length ≤ maxArity := hbound n List.mem_cons_self
        have h2 := ih (fun m hm => hbound m (List.mem_cons_of_mem _ hm))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  have := hsum nodes harity
  omega

/-- Every `Layout.Routes` layout has the exact same row count as its source proof graph. -/
theorem layout_routes_length {S J W O : Type} [DecidableEq S]
    {n k : Nat} {m : Store S (Fin n)} {z : Store S (Fin k)}
    {nodes : List (DerivationGraph.Node J W O)} {rows : List (Layout.Row S J W)}
    (layout : Layout.Routes m nodes rows z) :
    rows.length = nodes.length := by
  induction layout with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **Shared-DAG HOLR v2 `Layout.Row` compilation with last-use `KEEP`/`TAKE` bank placement**:
any chronological GSLT proof graph with root `root` compiles to a HOLR v2 `Layout.Placement`
whose `Layout.Row` count is strictly linear (`28 + ∑ (3 + 5 * arity)`) and whose execution
under `Layout.run` produces the exact encoded theorem at `p.slot`, with layout allocation
completely independent of the GSLT inference witnesses. -/
theorem compileGSLTDag_layout {O : Type} (definition : ValidatedCalculusLanguageDef)
    (origin : ProofExecution.Origin) (nodes : List (GSLTDagNode O)) (root : Nat)
    {gCache : Array Pattern} {pat : Pattern}
    (hrep : DerivationGraph.replay (gsltRuleWitness definition) nodes = some gCache)
    (hroot : gCache[root]? = some pat) :
    ∃ (holNodes : List ProofExecution.Receipt) (holRoot : Nat)
      (p : Layout.Placement (ruleWitness (gsltPolicy definition)) (fun _ => ()) holNodes holRoot)
      (th : Theorem) (m u : HOLMemory),
      p.rows.length = 28 + (nodes.map fun n => 3 + 5 * n.parents.length).sum ∧
      Layout.run (ruleWitness (gsltPolicy definition)) Store.empty p.rows = some m ∧
      m.read ((), .take p.slot) = some (th, u) ∧
      th.sequent = encodeSequent pat := by
  obtain ⟨holNodes, indexMap, hCache, _, hlen, hHolRep, hmapSz, hinv⟩ :=
    compileGSLTDag_spec definition origin nodes hrep
  have hrootLt : root < gCache.size := (Array.getElem?_eq_some_iff.mp hroot).1
  obtain ⟨holRoot, th, _, hHolFound, hseq⟩ := hinv root hrootLt
  have hpatEq : gCache[root] = pat :=
    Option.some.inj ((Array.getElem?_eq_getElem hrootLt).symm.trans hroot)
  rw [hpatEq] at hseq
  have hCacheSz : hCache.size = holNodes.length := by
    have hsz := DerivationGraph.replayFrom_size (ruleWitness (gsltPolicy definition)) hHolRep
    simp at hsz
    exact hsz
  have hHolRootLt : holRoot < holNodes.length :=
    hCacheSz ▸ (Array.getElem?_eq_some_iff.mp hHolFound).1
  have hEarlier : TierZero.CheckedProofSlice.Earlier 0 holNodes :=
    TierZero.CheckedProofSlice.earlier_replay (ruleWitness (gsltPolicy definition)) holNodes #[]
      hCache hHolRep
  obtain ⟨p⟩ := Layout.placement (ruleWitness (gsltPolicy definition)) (fun _ => ())
    holNodes holRoot hEarlier hHolRootLt
  obtain ⟨m, u, hrun, hread⟩ := (p.agrees (ruleWitness (gsltPolicy definition)) th).mpr
    ⟨hCache, hHolRep, hHolFound⟩
  exact ⟨holNodes, holRoot, p, th, m, u,
    (layout_routes_length p.route).trans hlen, hrun, hread, hseq⟩

/-! ## Section 5: `Criterion.through_authority_iff` and Data-Level `ReadBack`

Because `Theorem` carries axiom provenance (`Theorem.axioms`) in addition to its sequent, two
distinct GSLT derivations of one pattern yield theorems with the same sequent
`encodeSequent pat` and distinct `Theorem.axioms` sets. The sequent-level HOL Light signature
`holSequentSignature policy` abstracts away provenance while preserving exact sequent
provability (`holSequentSignature_provable_iff`).

Every GSLT inference compiles constructively into a derived sequent rule of
`holSequentSignature (gsltPolicy definition)` (`gsltToHOLSequent`), preserving premise positions
one-to-one and reflecting provability (`gsltToHOLSequent_reflects`). Instantiating
`DeBruijn.through_authority_iff` yields exact authority for outsourcing GSLT checking to:
1. HOL Light proof-graph checking (`holProofGraphSequentChecker`),
2. HOLR v2 `HOLLight.QDag` component checking (`holQDagSequentChecker`), and
3. HOLR v2 `Layout.Row` last-use bank execution (`holLayoutSequentChecker`).

On arbitrary HOL Light proofs, `DeBruijn.through` transfers provability without an unrestricted
read-back (an adversary can insert redundant `REFL`/`TRANS`/`EQ_MP` detours). On the structured
Horn-cut export fragment emitted by `compileDerivation`, a computable data-level extractor
`readBackRaw?` recovers the exact `InferenceChecker.RawProof` (`readBackRaw?_compileDerivation`),
giving a data-level `DeBruijn.ReadBack` (`structuredQDagReadBack`) satisfying
`readBackDerivation_compileDerivation : readBack ∘ compile = id`. -/

/-! ### Sequent-level HOL Light signature and standalone external TCB checkers -/

/-- A derived HOL Light sequent inference: `premises` conclude `conclusion` under `policy` when
every list of derivable HOL Light theorems matching `premises` extends to a derivable HOL Light
theorem concluding `conclusion`. -/
def HOLSequentRule (policy : AxiomPolicy) (premises : List Sequent) (conclusion : Sequent) :
    Prop :=
  ∀ ths : List Theorem, ths.map Theorem.sequent = premises →
    (∀ th ∈ ths, Derives (Rule policy) th) →
    ∃ th : Theorem, th.sequent = conclusion ∧ Derives (Rule policy) th

/-- The sequent-level HOL Light judgment signature (forgetting `Theorem.axioms` provenance while
retaining exact HOL Light provability). -/
abbrev holSequentSignature (policy : AxiomPolicy) : JudgmentDerivation.Signature.{0} :=
  (ofRules (HOLSequentRule policy)).signature

/-- **Exact sequent provability**: a sequent is provable in `holSequentSignature policy` if and
only if HOL Light derives some theorem with that sequent under `Rule policy`. -/
theorem holSequentSignature_provable_iff (policy : AxiomPolicy) (s : Sequent) :
    (holSequentSignature policy).Provable s ↔
      ∃ th : Theorem, th.sequent = s ∧ Derives (Rule policy) th := by
  rw [← derives_iff]
  constructor
  · intro h
    induction h with
    | node premises conclusion hrule _ ih =>
        have hlist : ∀ (ps : List Sequent),
            (∀ p ∈ ps, ∃ th : Theorem, th.sequent = p ∧ Derives (Rule policy) th) →
            ∃ ths : List Theorem, ths.map Theorem.sequent = ps ∧
              ∀ th ∈ ths, Derives (Rule policy) th := by
          intro ps
          induction ps with
          | nil => intro _; exact ⟨[], rfl, fun _ hm => nomatch hm⟩
          | cons p rest ihps =>
              intro hall
              obtain ⟨th0, hseq0, hder0⟩ := hall p List.mem_cons_self
              obtain ⟨ths, hmap, hders⟩ := ihps (fun q hq => hall q (List.mem_cons_of_mem _ hq))
              refine ⟨th0 :: ths, by simp [hseq0, hmap], fun th hmem => ?_⟩
              rcases List.mem_cons.mp hmem with rfl | htail
              · exact hder0
              · exact hders th htail
        obtain ⟨ths, hmap, hders⟩ := hlist premises ih
        exact hrule ths hmap hders
  · rintro ⟨th, hseq, hder⟩
    exact .node [] s (fun _ _ _ => ⟨th, hseq, hder⟩) (fun _ h => nomatch h)

private theorem replayFrom_preserves_prefix {J O : Type} {rules : List J → J → Prop}
    (w : RuleWitness.{0, 0} rules) :
    ∀ (cache result : Array J) (nodes : List (DerivationGraph.Node J w.W O)),
      DerivationGraph.replayFrom w cache nodes = some result →
      ∀ i < cache.size, result[i]? = cache[i]?
  | cache, result, [], hrep, i, hi => by
      have heq : cache = result := Option.some.inj hrep
      subst heq
      rfl
  | cache, result, n :: ns, hrep, i, hi => by
      simp only [DerivationGraph.replayFrom, Bind.bind, Option.bind_eq_some_iff] at hrep
      obtain ⟨c1, hn, hrest⟩ := hrep
      obtain ⟨_, _, _, rfl⟩ := (DerivationGraph.Node.replay_eq_some_iff w cache c1 n).mp hn
      have h1 := replayFrom_preserves_prefix w (cache.push n.conclusion) result ns hrest i
        (by simp; omega)
      exact h1.trans (array_getElem?_push_lt cache n.conclusion i hi)

private theorem replayFrom_getElem?_eq_node_conclusion {J O : Type} {rules : List J → J → Prop}
    (w : RuleWitness.{0, 0} rules) :
    ∀ (cache result : Array J) (nodes : List (DerivationGraph.Node J w.W O)),
      DerivationGraph.replayFrom w cache nodes = some result →
      ∀ (i : Nat) (hi : i < nodes.length),
        result[cache.size + i]? = some nodes[i].conclusion
  | _, _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | cache, result, n :: ns, hrep, i, hi => by
      simp only [DerivationGraph.replayFrom, Bind.bind, Option.bind_eq_some_iff] at hrep
      obtain ⟨c1, hn, hrest⟩ := hrep
      obtain ⟨_, _, _, rfl⟩ := (DerivationGraph.Node.replay_eq_some_iff w cache c1 n).mp hn
      cases i with
      | zero =>
          have hpres := replayFrom_preserves_prefix w (cache.push n.conclusion) result ns hrest
            cache.size (by simp)
          simpa using hpres.trans (array_getElem?_push_eq cache n.conclusion cache.size rfl)
      | succ j =>
          have hih := replayFrom_getElem?_eq_node_conclusion w (cache.push n.conclusion) result
            ns hrest j (Nat.lt_of_succ_lt_succ hi)
          have hidx : (cache.push n.conclusion).size + j = cache.size + (j + 1) := by
            simp; omega
          rw [← hidx]
          exact hih

/-- **External TCB Checker #1 (HOL Light proof-graph checker at the sequent level)**:
reads the claimed root receipt's conclusion, checks its sequent matches `s`, and replays the
proof graph with `ProofSystem.checker policy`. -/
def holProofGraphSequentChecker (policy : AxiomPolicy) [DecidablePred policy] :
    KernelAuthority.Checker Sequent ProofSystem.Certificate where
  check s cert :=
    match cert.1[cert.2]? with
    | some node =>
        decide (node.conclusion.sequent = s) &&
          (ProofSystem.checker policy).check node.conclusion cert
    | none => false

theorem holProofGraphSequentChecker_authority (policy : AxiomPolicy) [DecidablePred policy] :
    (holProofGraphSequentChecker policy).Authority (holSequentSignature policy).Provable where
  sound s cert accepted := by
    rw [holSequentSignature_provable_iff]
    simp only [holProofGraphSequentChecker] at accepted
    cases hnode : cert.1[cert.2]? with
    | none => simp [hnode] at accepted
    | some node =>
        simp only [hnode, Bool.and_eq_true, decide_eq_true_eq] at accepted
        exact ⟨node.conclusion, accepted.1,
          (ProofSystem.checker_authority policy).sound node.conclusion cert accepted.2⟩
  complete s provable := by
    obtain ⟨th, hseq, hder⟩ := (holSequentSignature_provable_iff policy s).mp provable
    obtain ⟨⟨nodes, root⟩, hchk⟩ := (ProofSystem.checker_authority policy).complete th hder
    obtain ⟨cache, hrep, hroot⟩ :=
      (ProofSystem.checker_check_iff policy th (nodes, root)).mp hchk
    have hsz : cache.size = nodes.length := by
      have h := DerivationGraph.replayFrom_size (ruleWitness policy) hrep
      simp at h
      exact h
    have hlt : root < nodes.length := hsz ▸ (Array.getElem?_eq_some_iff.mp hroot).1
    have hconcl := replayFrom_getElem?_eq_node_conclusion (ruleWitness policy) #[] cache nodes
      hrep root hlt
    simp only [Array.size_empty, Nat.zero_add] at hconcl
    have hthEq : nodes[root].conclusion = th := Option.some.inj (hconcl.symm.trans hroot)
    refine ⟨(nodes, root), ?_⟩
    simp only [holProofGraphSequentChecker, List.getElem?_eq_getElem hlt, hthEq, hseq,
      decide_true, Bool.true_and]
    exact hchk

/-- **External TCB Checker #2 (HOLR v2 `HOLLight.QDag` component checker at the sequent level)**:
evaluates a `HOLComponent policy` against a licensed initial bank `m` and checks the resulting
theorem's sequent matches `s`. -/
def holQDagSequentChecker (policy : AxiomPolicy) [DecidablePred policy] (m : HOLMemory) :
    KernelAuthority.Checker Sequent (HOLComponent policy) where
  check s comp :=
    match Authority.evaluate (ruleWitness policy) m comp with
    | some (th, _) => decide (th.sequent = s)
    | none => false

theorem holQDagSequentChecker_authority (policy : AxiomPolicy) [DecidablePred policy]
    (m : HOLMemory) (prior : Authority.Licensed (Rule policy) m.bank) :
    (holQDagSequentChecker policy m).Authority (holSequentSignature policy).Provable where
  sound s comp accepted := by
    rw [holSequentSignature_provable_iff]
    simp only [holQDagSequentChecker] at accepted
    cases heval : Authority.evaluate (ruleWitness policy) m comp with
    | none => simp [heval] at accepted
    | some pair =>
        rcases pair with ⟨th, m'⟩
        simp only [heval, decide_eq_true_eq] at accepted
        have hm' : m' = m := by
          rw [Authority.evaluate, Tree.postorder] at heval
          cases hm : comp.meaning (Authority.interpret (ruleWitness policy)) m.bank with
          | none => simp [hm] at heval
          | some a =>
              simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
              exact heval.2.symm
        subst m'
        exact ⟨th, accepted,
          (Mettapedia.Languages.HOLLight.QDag.yields_iff policy m prior th).mp ⟨comp, heval⟩⟩
  complete s provable := by
    obtain ⟨th, hseq, hder⟩ := (holSequentSignature_provable_iff policy s).mp provable
    obtain ⟨comp, heval⟩ :=
      (Mettapedia.Languages.HOLLight.QDag.yields_iff policy m prior th).mpr hder
    refine ⟨comp, ?_⟩
    simp [holQDagSequentChecker, heval, hseq]

/-! ### Standalone soundness of HOLR v2 `Layout.run` (no external routing certificate required) -/

/-- Store invariant: every live value on every stack and in every occupied bank slot satisfies
`P`. -/
def StoreLicensed {S J : Type} (P : J → Prop) (m : Store S J) : Prop :=
  (∀ s x, x ∈ m.stack s → P x) ∧ (∀ s i x, Bank.lookup (m.bank s) i = some x → P x)

private theorem storeLicensed_empty {S J : Type} (P : J → Prop) :
    StoreLicensed P (Store.empty : Store S J) := by
  refine ⟨(fun _ _ h => nomatch h), fun _ i _ h => ?_⟩
  simp [Store.empty, Bank.lookup] at h

private theorem storeLicensed_read {S J : Type} [DecidableEq S] {P : J → Prop}
    {m n : Store S J} {p : Port S} {a : J}
    (hlic : StoreLicensed P m) (hread : m.read p = some (a, n)) :
    P a ∧ StoreLicensed P n := by
  rcases p with ⟨s, acc⟩
  cases acc with
  | pop =>
      simp only [Store.read] at hread
      cases hst : m.stack s with
      | nil => simp [hst] at hread
      | cons hd tl =>
          simp only [hst, Option.some.injEq, Prod.mk.injEq] at hread
          obtain ⟨rfl, rfl⟩ := hread
          refine ⟨hlic.1 s hd (hst ▸ List.mem_cons_self), ?_, hlic.2⟩
          intro t x hx
          simp only [Store.setStack] at hx
          split at hx
          · next heq => subst heq; exact hlic.1 t x (hst ▸ List.mem_cons_of_mem _ hx)
          · exact hlic.1 t x hx
  | borrow =>
      simp only [Store.read] at hread
      cases hst : m.stack s with
      | nil => simp [hst] at hread
      | cons hd tl =>
          simp only [hst, List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hread
          obtain ⟨rfl, rfl⟩ := hread
          exact ⟨hlic.1 s hd (hst ▸ List.mem_cons_self), hlic⟩
  | keep i =>
      simp only [Store.read] at hread
      cases hlu : Bank.lookup (m.bank s) i with
      | none => simp [hlu] at hread
      | some v =>
          simp only [hlu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hread
          obtain ⟨rfl, rfl⟩ := hread
          exact ⟨hlic.2 s i v hlu, hlic⟩
  | take i =>
      simp only [Store.read] at hread
      cases hlu : Bank.lookup (m.bank s) i with
      | none => simp [hlu] at hread
      | some v =>
          simp only [hlu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hread
          obtain ⟨rfl, rfl⟩ := hread
          refine ⟨hlic.2 s i v hlu, hlic.1, ?_⟩
          intro t j x hx
          simp only [Store.setBank] at hx
          split at hx
          · next heq =>
              subst heq
              by_cases hij : i = j
              · subst hij; rw [Bank.released] at hx; simp at hx
              · rw [Bank.release_other _ hij] at hx; exact hlic.2 t j x hx
          · exact hlic.2 t j x hx

private theorem storeLicensed_fetch {S J : Type} [DecidableEq S] {P : J → Prop} :
    ∀ {m u : Store S J} {ps : List (Port S)} {xs : List J},
      StoreLicensed P m → m.fetch ps = some (xs, u) →
      (∀ x ∈ xs, P x) ∧ StoreLicensed P u
  | m, u, [], xs, hlic, hfetch => by
      simp only [Store.fetch, Option.some.injEq, Prod.mk.injEq] at hfetch
      obtain ⟨rfl, rfl⟩ := hfetch
      exact ⟨(fun _ h => nomatch h), hlic⟩
  | m, u, p :: ps, xs, hlic, hfetch => by
      simp only [Store.fetch, Bind.bind, Option.bind_eq_some_iff] at hfetch
      obtain ⟨⟨a, n⟩, hread, ⟨ys, u'⟩, hrest, heq⟩ := hfetch
      have hpair := Option.some.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨ha, hlicN⟩ := storeLicensed_read hlic hread
      obtain ⟨hys, hlicU⟩ := storeLicensed_fetch hlicN hrest
      refine ⟨fun x hx => ?_, hlicU⟩
      rcases List.mem_cons.mp hx with rfl | htail
      · exact ha
      · exact hys x htail

private theorem storeLicensed_write {S J : Type} [DecidableEq S] {P : J → Prop}
    {m : Store S J} {t : Target S} {a : J}
    (hlic : StoreLicensed P m) (ha : P a) : StoreLicensed P (m.write t a) := by
  rcases t with ⟨s, place⟩
  cases place with
  | push =>
      refine ⟨fun u x hx => ?_, hlic.2⟩
      simp only [Store.write, Store.setStack] at hx
      split at hx
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact ha
        · exact hlic.1 _ x htail
      · exact hlic.1 u x hx
  | save =>
      refine ⟨hlic.1, fun u i x hx => ?_⟩
      simp only [Store.write, Store.setBank] at hx
      split at hx
      · by_cases hi : Bank.firstFree (m.bank s) = i
        · subst hi; rw [Bank.saved] at hx; exact Option.some.inj hx ▸ ha
        · rw [Bank.untouched a (m.bank s) i hi] at hx; exact hlic.2 s i x hx
      · exact hlic.2 u i x hx
  | discard => exact hlic

/-- **Standalone soundness of HOLR v2 `Layout.run`**: every live value in the final store of a
successful `Layout.run` from `Store.empty` is derivable under `rules`, independent of how stack
and bank slots were allocated or reused. -/
theorem layout_run_sound {S J : Type} [DecidableEq S] {rules : List J → J → Prop}
    (w : RuleWitness.{0, 0} rules) :
    ∀ (m m' : Store S J) (rows : List (Layout.Row S J w.W)),
      StoreLicensed (Derives rules) m →
      Layout.run w m rows = some m' →
      StoreLicensed (Derives rules) m'
  | m, m', [], hlic, hrun => by
      have heq : m = m' := Option.some.inj hrun
      subst heq
      exact hlic
  | m, m', r :: rs, hlic, hrun => by
      simp only [Layout.run, Bind.bind, Option.bind_eq_some_iff] at hrun
      obtain ⟨⟨xs, u⟩, hfetch, hstep⟩ := hrun
      obtain ⟨hxs, hlicU⟩ := storeLicensed_fetch hlic hfetch
      split at hstep
      · next hinst =>
          have hclaim : Derives rules r.claim :=
            .node xs r.claim (w.sound r.op xs r.claim hinst) hxs
          exact layout_run_sound w (u.write r.out r.claim) m' rs
            (storeLicensed_write hlicU hclaim) hstep
      · simp at hstep

/-- **External TCB Checker #3 (HOLR v2 `Layout.Row` bytecode checker at the sequent level)**:
executes an untrusted list of `Layout.Row` instructions from `Store.empty`, reads the designated
bank slot via `TAKE`, and checks its sequent equals `s`. -/
def holLayoutSequentChecker (policy : AxiomPolicy) [DecidablePred policy] :
    KernelAuthority.Checker Sequent (List (Layout.Row Unit Theorem RuleRequest) × Nat) where
  check s prog :=
    match Layout.run (ruleWitness policy) Store.empty prog.1 with
    | some m =>
        match m.read ((), .take prog.2) with
        | some (th, _) => decide (th.sequent = s)
        | none => false
    | none => false

theorem holLayoutSequentChecker_authority (policy : AxiomPolicy) [DecidablePred policy] :
    (holLayoutSequentChecker policy).Authority (holSequentSignature policy).Provable where
  sound s prog accepted := by
    rw [holSequentSignature_provable_iff]
    simp only [holLayoutSequentChecker] at accepted
    cases hrun : Layout.run (ruleWitness policy) Store.empty prog.1 with
    | none => simp [hrun] at accepted
    | some m =>
        simp only [hrun] at accepted
        cases hread : m.read ((), .take prog.2) with
        | none => simp [hread] at accepted
        | some pair =>
            rcases pair with ⟨th, u⟩
            simp only [hread, decide_eq_true_eq] at accepted
            have hlic := layout_run_sound (ruleWitness policy) Store.empty m prog.1
              (storeLicensed_empty _) hrun
            exact ⟨th, accepted, (storeLicensed_read hlic hread).1⟩
  complete s provable := by
    obtain ⟨th, hseq, hder⟩ := (holSequentSignature_provable_iff policy s).mp provable
    obtain ⟨⟨nodes, root⟩, hchk⟩ := (ProofSystem.checker_authority policy).complete th hder
    obtain ⟨_, _, p, _, m, u, hrun, hread⟩ :=
      (Mettapedia.Languages.HOLLight.QDag.checked_slice_iff policy nodes root th).mp hchk
    refine ⟨(p.rows, p.slot), ?_⟩
    simp [holLayoutSequentChecker, hrun, hread, hseq]

/-! ### Constructive `SignatureMap` and `Criterion.through_authority_iff` -/

private theorem holDerives_of_mpChain {definition : ValidatedCalculusLanguageDef}
    (c : Pattern) :
    ∀ (ps : List Pattern) (thImp : Theorem) (ths : List Theorem),
      thImp.sequent = ⟨∅, encodeHorn ps c⟩ →
      Derives (Rule (gsltPolicy definition)) thImp →
      ths.map Theorem.sequent = ps.map encodeSequent →
      (∀ th ∈ ths, Derives (Rule (gsltPolicy definition)) th) →
      ∃ thOut : Theorem, thOut.sequent = encodeSequent c ∧
        Derives (Rule (gsltPolicy definition)) thOut
  | [], thImp, [], hseq, hder, _, _ => ⟨thImp, hseq, hder⟩
  | [], _, _ :: _, _, _, hmap, _ => by simp at hmap
  | _ :: _, _, [], _, _, hmap, _ => by simp at hmap
  | p :: ps, thImp, thP :: rest, hseq, hderImp, hmap, hders => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hderP : Derives (Rule (gsltPolicy definition)) thP := hders thP List.mem_cons_self
      have hlic : Authority.Licensed (Rule (gsltPolicy definition))
          (Store.empty : HOLMemory).bank := fun _ _ _ h => by simp [Store.empty, Bank.lookup] at h
      obtain ⟨cP, hcP⟩ :=
        (Mettapedia.Languages.HOLLight.QDag.yields_iff (gsltPolicy definition) Store.empty hlic
          thP).mpr hderP
      obtain ⟨cImp, hcImp⟩ :=
        (Mettapedia.Languages.HOLLight.QDag.yields_iff (gsltPolicy definition) Store.empty hlic
          thImp).mpr hderImp
      have hstep := mpStepComponent_meaning (gsltPolicy definition) hmap.1 hseq
        (meaning_of_evaluate hcP) (meaning_of_evaluate hcImp)
      have hnextDer : Derives (Rule (gsltPolicy definition)) (mpResultTheorem thP thImp ps c) :=
        (Mettapedia.Languages.HOLLight.QDag.yields_iff (gsltPolicy definition) Store.empty hlic
          _).mp ⟨_, evaluate_of_meaning hstep⟩
      exact holDerives_of_mpChain c ps (mpResultTheorem thP thImp ps c) rest rfl hnextDer hmap.2
        (fun th hmem => hders th (List.mem_cons_of_mem _ hmem))

theorem gsltInference_holSequentRule (definition : ValidatedCalculusLanguageDef)
    {pat : Pattern} (inf : Systems.GSLTCalculus.Inference definition pat) :
    HOLSequentRule (gsltPolicy definition) (inf.premises.map encodeSequent) (encodeSequent pat) := by
  intro ths hmap hders
  have hlic : Authority.Licensed (Rule (gsltPolicy definition))
      (Store.empty : HOLMemory).bank := fun _ _ _ h => by simp [Store.empty, Bank.lookup] at h
  have hhornDer : Derives (Rule (gsltPolicy definition))
      (ruleHornTheorem inf.ruleInstance inf.premises pat) :=
    (Mettapedia.Languages.HOLLight.QDag.yields_iff (gsltPolicy definition) Store.empty hlic _).mp
      ⟨ruleUnwrapComponent definition inf.ruleInstance inf.premises pat,
        evaluate_of_meaning (ruleUnwrapComponent_meaning inf.application)⟩
  exact holDerives_of_mpChain pat inf.premises
    (ruleHornTheorem inf.ruleInstance inf.premises pat) ths rfl hhornDer hmap hders

/-- **Faithful translation from any validated GSLT calculus signature into the HOL Light sequent
signature**: every GSLT inference maps to its derived HOL Light Horn-cut macro, preserving premise
positions bijectively. -/
def gsltToHOLSequent (definition : ValidatedCalculusLanguageDef) :
    JudgmentDerivation.SignatureMap
      (Systems.GSLTCalculus.signature definition)
      (holSequentSignature (gsltPolicy definition)) where
  judgment := encodeSequent
  rule {pat} inf :=
    ⟨⟨(inf.premises.map encodeSequent, encodeSequent pat),
        gsltInference_holSequentRule definition inf⟩, rfl⟩
  position inf p := ⟨p.down.val, by
    have hlt := p.down.isLt
    simp only [ofRules, List.length_map] at hlt
    exact hlt⟩
  hypothesis inf p := by
    rcases p with ⟨⟨i, hi⟩⟩
    have hlt : i < inf.premises.length := by
      simp only [ofRules, List.length_map] at hi
      exact hi
    change encodeSequent inf.premises[i] =
      (inf.premises.map encodeSequent)[i]'(by simpa using hlt)
    exact (List.getElem_map encodeSequent).symm

/-- **Conservative reflection for `gsltToHOLSequent`**: the encoding reflects provability without
classical HOL leakage. -/
theorem gsltToHOLSequent_reflects (definition : ValidatedCalculusLanguageDef) :
    (gsltToHOLSequent definition).Reflects := by
  intro pat hprov
  obtain ⟨th, hseq, hder⟩ :=
    (holSequentSignature_provable_iff (gsltPolicy definition) (encodeSequent pat)).mp hprov
  exact holLight_reflects_gslt hder hseq

/-- **Outsourcing GSLT certification through HOL Light proof graphs (`Criterion.through`)**:
exact authority holds via `DeBruijn.through_authority_iff` and `gsltToHOLSequent_reflects`. -/
theorem gsltThroughProofGraph_authority (definition : ValidatedCalculusLanguageDef) :
    (DeBruijn.through (holProofGraphSequentChecker (gsltPolicy definition))
      (gsltToHOLSequent definition)).Authority
      (Systems.GSLTCalculus.signature definition).Provable :=
  (DeBruijn.through_authority_iff
    (holProofGraphSequentChecker_authority (gsltPolicy definition))
    (gsltToHOLSequent definition)).mpr (gsltToHOLSequent_reflects definition)

/-- **Outsourcing GSLT certification through HOLR v2 `HOLLight.QDag` (`Criterion.through`)**:
for any licensed initial HOLR v2 bank `m`, exact authority holds via
`DeBruijn.through_authority_iff`. -/
theorem gsltThroughQDag_authority (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) (prior : Authority.Licensed (Rule (gsltPolicy definition)) m.bank) :
    (DeBruijn.through (holQDagSequentChecker (gsltPolicy definition) m)
      (gsltToHOLSequent definition)).Authority
      (Systems.GSLTCalculus.signature definition).Provable :=
  (DeBruijn.through_authority_iff
    (holQDagSequentChecker_authority (gsltPolicy definition) m prior)
    (gsltToHOLSequent definition)).mpr (gsltToHOLSequent_reflects definition)

/-- **Outsourcing GSLT certification through HOLR v2 `Layout.Row` bytecode (`Criterion.through`)**:
exact authority holds via `DeBruijn.through_authority_iff`. -/
theorem gsltThroughLayout_authority (definition : ValidatedCalculusLanguageDef) :
    (DeBruijn.through (holLayoutSequentChecker (gsltPolicy definition))
      (gsltToHOLSequent definition)).Authority
      (Systems.GSLTCalculus.signature definition).Provable :=
  (DeBruijn.through_authority_iff
    (holLayoutSequentChecker_authority (gsltPolicy definition))
    (gsltToHOLSequent definition)).mpr (gsltToHOLSequent_reflects definition)

/-- Soundness instantiation of `DeBruijn.through_sound` for HOLR v2 `HOLLight.QDag`. -/
theorem gsltThroughQDag_sound (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) (prior : Authority.Licensed (Rule (gsltPolicy definition)) m.bank) :
    (DeBruijn.through (holQDagSequentChecker (gsltPolicy definition) m)
      (gsltToHOLSequent definition)).Sound
      (Systems.GSLTCalculus.signature definition).Provable :=
  DeBruijn.through_sound
    (holQDagSequentChecker_authority (gsltPolicy definition) m prior).sound
    (gsltToHOLSequent_reflects definition)

/-! ### Data-Level `ReadBack` on the Structured Horn-Cut Export Fragment -/

/-- Computable structural extractor peeling right-nested `mpStepComponent` chains down to their
`ruleUnwrapComponent` leaf and decoding the embedded `RuleInstance` tag, accumulating child
`InferenceChecker.RawProof`s in exact original premise order. -/
def readBackRawAux? {policy : AxiomPolicy} [DecidablePred policy] :
    HOLComponent policy → List InferenceChecker.RawProof → Option InferenceChecker.RawProof
  | .node () (.inference (.eqMp _ _), _)
      [ .node () (.axiom _, _) []
      , .node () (.inference (.refl tagTerm), _) [] ], acc =>
      (decodeRuleInstance? tagTerm.term).map fun ri => .node ri acc
  | .node () (.inference (.eqMp _ _), _)
      [ .node () (.inference (.deductAntisym _ _), _)
          [ _
          , .node () (.inference (.eqMp _ _), _)
              [ .node () (.inference (.deductAntisym _ _), _) [cImp, _]
              , _ ] ]
      , cP ], acc => do
      let childRaw ← readBackRawAux? cP []
      readBackRawAux? cImp (childRaw :: acc)
  | _, _ => none

/-- Extract a GSLT `InferenceChecker.RawProof` from a structured Horn-cut `HOLComponent`. -/
def readBackRaw? {policy : AxiomPolicy} [DecidablePred policy]
    (comp : HOLComponent policy) : Option InferenceChecker.RawProof :=
  readBackRawAux? comp []

private theorem readBackRawAux?_foldMpComponent (definition : ValidatedCalculusLanguageDef)
    (c : Pattern) :
    ∀ (ps : List Pattern) (thImp : Theorem) (cImp : HOLComponent (gsltPolicy definition))
      (args : List (Theorem × HOLComponent (gsltPolicy definition)))
      (raws acc : List InferenceChecker.RawProof)
      (hlenA : args.length = ps.length) (hlenR : raws.length = ps.length),
      (∀ (i : Nat) (hi : i < ps.length),
        readBackRawAux? (args[i]'(by omega)).2 [] = some (raws[i]'(by omega))) →
      readBackRawAux? (foldMpComponent definition c ps thImp cImp args).2 acc =
        readBackRawAux? cImp (raws ++ acc)
  | [], thImp, cImp, [], [], acc, _, _, _ => rfl
  | [], _, _, _ :: _, _, _, hlenA, _, _ => by simp at hlenA
  | [], _, _, _, _ :: _, _, _, hlenR, _ => by simp at hlenR
  | _ :: _, _, _, [], _, _, hlenA, _, _ => by simp at hlenA
  | _ :: _, _, _, _, [], _, _, hlenR, _ => by simp at hlenR
  | p :: ps, thImp, cImp, (thP, cP) :: rest, raw :: rawRest, acc, hlenA, hlenR, hargs => by
      have h0 := hargs 0 (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at h0
      have hih := readBackRawAux?_foldMpComponent definition c ps
        (mpResultTheorem thP thImp ps c)
        (mpStepComponent (gsltPolicy definition) p ps c thP thImp cP cImp)
        rest rawRest acc (by simpa using hlenA) (by simpa using hlenR)
        (fun i hi => hargs (i + 1) (Nat.succ_lt_succ hi))
      rw [foldMpComponent, hih]
      simp only [mpStepComponent, readBackRawAux?, h0, Bind.bind, Option.bind_some,
        List.cons_append]

private theorem derivationList_erase_length (definition : ValidatedCalculusLanguageDef) :
    ∀ {premises : List Pattern} (ds : InferenceChecker.DerivationList definition premises),
      ds.erase.length = premises.length
  | _, .nil => rfl
  | _, .cons _ tail => by
      simp [InferenceChecker.DerivationList.erase, derivationList_erase_length definition tail]

mutual
/-- **Exact syntactic round-trip (`readBackRaw? ∘ compileDerivation = some ∘ erase`)**:
decoding the compiled `HOLComponent` recovers the exact `RawProof` erasure of `d`. -/
theorem readBackRaw?_compileDerivation (definition : ValidatedCalculusLanguageDef) :
    ∀ {pat : Pattern} (d : InferenceChecker.Derivation definition pat),
      readBackRaw? (compileDerivation definition d) = some d.erase
  | pat, .byRule (premises := premises) ri _ children => by
      unfold readBackRaw? compileDerivation compileDerivationPair
      have hfold := readBackRawAux?_foldMpComponent definition pat premises
        (ruleHornTheorem ri premises pat)
        (ruleUnwrapComponent definition ri premises pat)
        (compileDerivationListPair definition children)
        children.erase []
        (compileDerivationListPair_length definition children)
        (derivationList_erase_length definition children)
        (readBackRaw?_compileDerivationList definition children)
      rw [hfold, List.append_nil]
      simp [ruleUnwrapComponent, readBackRawAux?, decodeRuleInstance?_encodeRuleInstance,
        InferenceChecker.Derivation.erase]

private theorem readBackRaw?_compileDerivationList (definition : ValidatedCalculusLanguageDef) :
    ∀ {premises : List Pattern} (ds : InferenceChecker.DerivationList definition premises)
      (i : Nat) (hi : i < premises.length),
      readBackRawAux?
          ((compileDerivationListPair definition ds)[i]'(by
            rw [compileDerivationListPair_length]; exact hi)).2 [] =
        some (ds.erase[i]'(by rw [derivationList_erase_length]; exact hi))
  | _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, .cons head _, 0, _ => readBackRaw?_compileDerivation definition head
  | _ :: _, .cons _ tail, j + 1, hi =>
      readBackRaw?_compileDerivationList definition tail j (Nat.lt_of_succ_lt_succ hi)
end

/-- **Structured Horn-cut HOLR v2 Q-DAG checker**: checks BOTH that HOLR v2 `Authority.evaluate`
accepts `comp` for `encodeSequent pat` AND that `comp` lies in the structured Horn-cut export
fragment whose decoded `RawProof` is accepted for `pat`. -/
def structuredQDagChecker (definition : ValidatedCalculusLanguageDef) (m : HOLMemory) :
    KernelAuthority.Checker Pattern (HOLComponent (gsltPolicy definition)) where
  check pat comp :=
    (holQDagSequentChecker (gsltPolicy definition) m).check (encodeSequent pat) comp &&
      match readBackRaw? comp with
      | some raw => InferenceChecker.checkRaw definition pat raw
      | none => false

/-- Every compiled GSLT derivation is accepted by `structuredQDagChecker` on ANY initial bank. -/
theorem structuredQDagChecker_compileDerivation (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) {pat : Pattern} (d : InferenceChecker.Derivation definition pat) :
    (structuredQDagChecker definition m).check pat (compileDerivation definition d) = true := by
  simp only [structuredQDagChecker, holQDagSequentChecker, compileDerivation_evaluate,
    compileDerivationTheorem_sequent, decide_true, Bool.true_and,
    readBackRaw?_compileDerivation]
  exact InferenceChecker.checkRaw_erase d

/-- **Data-level read-back of a structured HOLR v2 `HOLComponent` into an exact GSLT
`InferenceChecker.Derivation`**. -/
noncomputable def readBackDerivation (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) {pat : Pattern} (comp : HOLComponent (gsltPolicy definition))
    (accepted : (structuredQDagChecker definition m).check pat comp = true) :
    InferenceChecker.Derivation definition pat :=
  match hraw : readBackRaw? comp with
  | some raw =>
      have hchk : (Systems.GSLTCalculus.checker definition).check pat raw = true := by
        simp only [structuredQDagChecker, hraw, Bool.and_eq_true] at accepted
        exact accepted.2
      Systems.GSLTCalculus.ofSignature definition
        ((Systems.GSLTCalculus.readBack definition).read pat raw hchk)
  | none => by
      simp [structuredQDagChecker, hraw] at accepted

/-- **Exact derivation-level round-trip (`readBackDerivation ∘ compileDerivation = id`)**:
compiling any GSLT derivation `d` to a HOLR v2 `HOLComponent` and reading it back recovers the
exact same `InferenceChecker.Derivation` `d`. -/
theorem readBackDerivation_compileDerivation (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) {pat : Pattern} (d : InferenceChecker.Derivation definition pat) :
    readBackDerivation definition m (compileDerivation definition d)
      (structuredQDagChecker_compileDerivation definition m d) = d := by
  have hraw := readBackRaw?_compileDerivation definition d
  have hchk : (Systems.GSLTCalculus.checker definition).check pat d.erase = true :=
    InferenceChecker.checkRaw_erase d
  have hread : readBackDerivation definition m (compileDerivation definition d)
      (structuredQDagChecker_compileDerivation definition m d) =
      Systems.GSLTCalculus.ofSignature definition
        ((Systems.GSLTCalculus.readBack definition).read pat d.erase hchk) := by
    unfold readBackDerivation
    split
    · next raw heq =>
        have hEq : raw = d.erase := Option.some.inj (heq.symm.trans hraw)
        subst hEq
        rfl
    · next hnone => rw [hraw] at hnone; cases hnone
  rw [hread]
  have heqSig :
      (Systems.GSLTCalculus.readBack definition).read pat d.erase hchk =
        Systems.GSLTCalculus.toSignature definition d := by
    have hbij := Systems.GSLTCalculus.certificate_bijective definition pat
    apply hbij.1
    change (⟨(Systems.GSLTCalculus.ofSignature definition
        ((Systems.GSLTCalculus.readBack definition).read pat d.erase hchk)).erase, _⟩ :
        InferenceChecker.CheckedProof definition pat) =
      ⟨(Systems.GSLTCalculus.ofSignature definition
        (Systems.GSLTCalculus.toSignature definition d)).erase, _⟩
    have hleft := (Equiv.ofBijective _ hbij).apply_symm_apply ⟨d.erase, hchk⟩
    exact hleft.trans (Subtype.ext (congrArg InferenceChecker.Derivation.erase
      (Systems.GSLTCalculus.ofSignature_toSignature definition d).symm))
  rw [heqSig]
  exact Systems.GSLTCalculus.ofSignature_toSignature definition d

/-- **Data-level `DeBruijn.ReadBack` on the structured Horn-cut HOLR v2 export fragment**:
every accepted structured HOLR v2 component reads back as a `Signature` derivation of `pat`,
and every derivation is read back from its own compiled `HOLComponent`. -/
noncomputable def structuredQDagReadBack (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) :
    DeBruijn.ReadBack (Systems.GSLTCalculus.signature definition)
      (structuredQDagChecker definition m) where
  read pat comp accepted :=
    Systems.GSLTCalculus.toSignature definition
      (readBackDerivation definition m comp accepted)
  onto {pat} dSig := by
    let d := Systems.GSLTCalculus.ofSignature definition dSig
    refine ⟨compileDerivation definition d,
      structuredQDagChecker_compileDerivation definition m d, ?_⟩
    rw [readBackDerivation_compileDerivation]
    exact Systems.GSLTCalculus.toSignature_ofSignature definition dSig

/-- Exact authority of `structuredQDagChecker` via `DeBruijn.ReadBack.authority`. -/
theorem structuredQDagChecker_authority (definition : ValidatedCalculusLanguageDef)
    (m : HOLMemory) :
    (structuredQDagChecker definition m).Authority
      (Systems.GSLTCalculus.signature definition).Provable :=
  (structuredQDagReadBack definition m).authority

/-! ## Section 6: Positive, Negative, Anti-Leakage, Shallow-vs-Deep, and Mismatch Controls -/

namespace Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.InferenceExtension
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.Logic.TierZero.Certification.Systems.GSLTCalculus.Controls

private theorem emptyBank_licensed (policy : AxiomPolicy) :
    Authority.Licensed (Rule policy) (Store.empty : HOLMemory).bank := by
  intro _ _ _ h
  simp [Store.empty, Bank.lookup] at h

/-! ### Positive Controls: concrete export of `path` (A→B→C) and shared-DAG `loop` (A→A→A) -/

def edgeABInst : RuleInstance :=
  { ruleId := InferenceChecker.ruleId "edge", arguments := [theoryData, aData, bData] }

def edgeBCInst : RuleInstance :=
  { ruleId := InferenceChecker.ruleId "edge", arguments := [theoryData, bData, cData] }

def edgeAAInst : RuleInstance :=
  { ruleId := InferenceChecker.ruleId "edge", arguments := [theoryData, aData, aData] }

def edgeACInst : RuleInstance :=
  { ruleId := InferenceChecker.ruleId "edge", arguments := [theoryData, aData, cData] }

def stepABCInst : RuleInstance :=
  { ruleId := InferenceChecker.ruleId "step", arguments := [theoryData, aData, bData, cData] }

def stepAAAInst : RuleInstance :=
  { ruleId := InferenceChecker.ruleId "step", arguments := [theoryData, aData, aData, aData] }

def stepAACInst : RuleInstance :=
  { ruleId := InferenceChecker.ruleId "step", arguments := [theoryData, aData, aData, cData] }

theorem edgeABApp :
    RuleApplication corpus edgeABInst [] (judgmentEdge theoryData aData bData) :=
  instantiateRule?_eq_some_iff_application.mp (by
    simp [edgeABInst, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt, instantiateSchema?,
      instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?,
      judgmentEdge, theoryData, aData, bData, InferenceChecker.ruleId, Pattern.isGroundAt,
      Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList])

theorem edgeBCApp :
    RuleApplication corpus edgeBCInst [] (judgmentEdge theoryData bData cData) :=
  instantiateRule?_eq_some_iff_application.mp (by
    simp [edgeBCInst, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt, instantiateSchema?,
      instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?,
      judgmentEdge, theoryData, bData, cData, InferenceChecker.ruleId, Pattern.isGroundAt,
      Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList])

theorem edgeAAApp :
    RuleApplication corpus edgeAAInst [] (judgmentEdge theoryData aData aData) :=
  instantiateRule?_eq_some_iff_application.mp (by
    simp [edgeAAInst, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt, instantiateSchema?,
      instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?,
      judgmentEdge, theoryData, aData, InferenceChecker.ruleId, Pattern.isGroundAt,
      Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList])

theorem edgeACApp :
    RuleApplication corpus edgeACInst [] (judgmentEdge theoryData aData cData) :=
  instantiateRule?_eq_some_iff_application.mp (by
    simp [edgeACInst, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt, instantiateSchema?,
      instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?,
      judgmentEdge, theoryData, aData, cData, InferenceChecker.ruleId, Pattern.isGroundAt,
      Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList])

theorem stepABCApp :
    RuleApplication corpus stepABCInst
      [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
      (judgmentPath theoryData aData cData) :=
  instantiateRule?_eq_some_iff_application.mp (by
    simp [stepABCInst, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt, instantiateSchema?,
      instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?,
      judgmentEdge, judgmentPath, theoryData, aData, bData, cData, InferenceChecker.ruleId,
      Pattern.isGroundAt, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList])

theorem stepAAAApp :
    RuleApplication corpus stepAAAInst
      [judgmentEdge theoryData aData aData, judgmentEdge theoryData aData aData]
      (judgmentPath theoryData aData aData) :=
  instantiateRule?_eq_some_iff_application.mp (by
    simp [stepAAAInst, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt, instantiateSchema?,
      instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?,
      judgmentEdge, judgmentPath, theoryData, aData, InferenceChecker.ruleId,
      Pattern.isGroundAt, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList])

theorem stepAACApp :
    RuleApplication corpus stepAACInst
      [judgmentEdge theoryData aData aData, judgmentEdge theoryData aData cData]
      (judgmentPath theoryData aData cData) :=
  instantiateRule?_eq_some_iff_application.mp (by
    simp [stepAACInst, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt, instantiateSchema?,
      instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?,
      judgmentEdge, judgmentPath, theoryData, aData, cData, InferenceChecker.ruleId,
      Pattern.isGroundAt, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList])

/-- Concrete GSLT derivation of `Path(θ, A, C)` through `B`. -/
def stepDerivation : InferenceChecker.Derivation corpus (judgmentPath theoryData aData cData) :=
  .byRule stepABCInst stepABCApp
    (.cons (.byRule edgeABInst edgeABApp .nil)
      (.cons (.byRule edgeBCInst edgeBCApp .nil) .nil))

/-- Concrete second GSLT derivation of `Path(θ, A, C)` through `A`. -/
def loopACDerivation : InferenceChecker.Derivation corpus (judgmentPath theoryData aData cData) :=
  .byRule stepAACInst stepAACApp
    (.cons (.byRule edgeAAInst edgeAAApp .nil)
      (.cons (.byRule edgeACInst edgeACApp .nil) .nil))

/-- **Positive Control 1 (`path` A→B→C compiled to HOLR v2 `HOLComponent`)**:
evaluates cleanly under `Authority.evaluate`, passes `structuredQDagChecker`, and round-trips
via `readBackRaw?` / `readBackDerivation` back to `stepProof` and `stepDerivation`. -/
theorem path_export_positive :
    Authority.evaluate (ruleWitness (gsltPolicy corpus)) Store.empty
        (compileDerivation corpus stepDerivation) =
      some (compileDerivationTheorem corpus stepDerivation, Store.empty) ∧
    (compileDerivationTheorem corpus stepDerivation).sequent =
      encodeSequent (judgmentPath theoryData aData cData) ∧
    readBackRaw? (compileDerivation corpus stepDerivation) = some stepProof ∧
    readBackDerivation corpus Store.empty (compileDerivation corpus stepDerivation)
      (structuredQDagChecker_compileDerivation corpus Store.empty stepDerivation) =
      stepDerivation :=
  ⟨compileDerivation_evaluate corpus Store.empty stepDerivation,
    compileDerivationTheorem_sequent corpus stepDerivation,
    by simpa [stepDerivation, stepProof, edgeABProof, edgeBCProof, stepABCInst, edgeABInst,
        edgeBCInst, InferenceChecker.Derivation.erase, InferenceChecker.DerivationList.erase] using
      readBackRaw?_compileDerivation corpus stepDerivation,
    readBackDerivation_compileDerivation corpus Store.empty stepDerivation⟩

/-- Chronological 3-node GSLT proof graph for `path` A→B→C. -/
def pathDagNodes : List (GSLTDagNode Unit) :=
  [ ⟨judgmentEdge theoryData aData bData, edgeABInst, [], ()⟩
  , ⟨judgmentEdge theoryData bData cData, edgeBCInst, [], ()⟩
  , ⟨judgmentPath theoryData aData cData, stepABCInst, [0, 1], ()⟩ ]

theorem pathDagNodes_replay :
    DerivationGraph.replay (gsltRuleWitness corpus) pathDagNodes =
      some #[judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData,
        judgmentPath theoryData aData cData] := by
  have h1 : (⟨judgmentEdge theoryData aData bData, edgeABInst, [], ()⟩ : GSLTDagNode Unit).replay
      (gsltRuleWitness corpus) #[] = some #[judgmentEdge theoryData aData bData] := by
    refine (DerivationGraph.Node.replay_eq_some_iff (gsltRuleWitness corpus) #[] _ _).mpr
      ⟨[], rfl, ?_, rfl⟩
    simp [gsltRuleWitness, instantiateRule?_eq_some_iff_application.mpr edgeABApp]
  have h2 : (⟨judgmentEdge theoryData bData cData, edgeBCInst, [], ()⟩ : GSLTDagNode Unit).replay
      (gsltRuleWitness corpus) #[judgmentEdge theoryData aData bData] =
      some #[judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData] := by
    refine (DerivationGraph.Node.replay_eq_some_iff (gsltRuleWitness corpus) _ _ _).mpr
      ⟨[], rfl, ?_, rfl⟩
    simp [gsltRuleWitness, instantiateRule?_eq_some_iff_application.mpr edgeBCApp]
  have h3 : (⟨judgmentPath theoryData aData cData, stepABCInst, [0, 1], ()⟩ :
      GSLTDagNode Unit).replay (gsltRuleWitness corpus)
      #[judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData] =
      some #[judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData,
        judgmentPath theoryData aData cData] := by
    refine (DerivationGraph.Node.replay_eq_some_iff (gsltRuleWitness corpus) _ _ _).mpr
      ⟨[judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData],
        by simp [DerivationGraph.lookupPremises], ?_, rfl⟩
    simp [gsltRuleWitness, instantiateRule?_eq_some_iff_application.mpr stepABCApp]
  exact replayFrom_cons_eq (gsltRuleWitness corpus) h1 <|
    replayFrom_cons_eq (gsltRuleWitness corpus) h2 <|
    replayFrom_cons_eq (gsltRuleWitness corpus) h3 rfl

/-- **Positive Control 1b (`path` A→B→C compiled to HOL Light proof graph + HOLR v2 `Layout.Row`)**:
accepted by both `ProofSystem.checker` and `Layout.run`, with exact row count
`28 + 3 + 3 + 13 = 47`. -/
theorem path_dag_export_positive :
    ∃ (holNodes : List ProofExecution.Receipt) (holRoot : Nat)
      (p : Layout.Placement (ruleWitness (gsltPolicy corpus)) (fun _ => ()) holNodes holRoot)
      (th : Theorem) (m u : HOLMemory),
      p.rows.length = 47 ∧
      (ProofSystem.checker (gsltPolicy corpus)).check th (holNodes, holRoot) = true ∧
      Layout.run (ruleWitness (gsltPolicy corpus)) Store.empty p.rows = some m ∧
      m.read ((), .take p.slot) = some (th, u) ∧
      th.sequent = encodeSequent (judgmentPath theoryData aData cData) := by
  obtain ⟨holNodes, holRoot, p, th, m, u, hlen, hrun, hread, hseq⟩ :=
    compileGSLTDag_layout corpus ("gslt-path", 0) pathDagNodes 2 pathDagNodes_replay rfl
  have hchk : (ProofSystem.checker (gsltPolicy corpus)).check th (holNodes, holRoot) = true := by
    rw [ProofSystem.checker_check_iff]
    exact (p.agrees (ruleWitness (gsltPolicy corpus)) th).mp ⟨m, u, hrun, hread⟩
  refine ⟨holNodes, holRoot, p, th, m, u, ?_, hchk, hrun, hread, hseq⟩
  simpa [pathDagNodes] using hlen

/-- Chronological 2-node shared GSLT proof graph for `loop` A→A→A: node 0 (`edge(A,A)`) is
shared by both premise slots (`parents := [0, 0]`) of node 1 (`step(A,A,A)`). -/
def loopSharedDagNodes : List (GSLTDagNode Unit) :=
  [ ⟨judgmentEdge theoryData aData aData, edgeAAInst, [], ()⟩
  , ⟨judgmentPath theoryData aData aData, stepAAAInst, [0, 0], ()⟩ ]

theorem loopSharedDagNodes_replay :
    DerivationGraph.replay (gsltRuleWitness corpus) loopSharedDagNodes =
      some #[judgmentEdge theoryData aData aData, judgmentPath theoryData aData aData] := by
  have h1 : (⟨judgmentEdge theoryData aData aData, edgeAAInst, [], ()⟩ : GSLTDagNode Unit).replay
      (gsltRuleWitness corpus) #[] = some #[judgmentEdge theoryData aData aData] := by
    refine (DerivationGraph.Node.replay_eq_some_iff (gsltRuleWitness corpus) #[] _ _).mpr
      ⟨[], rfl, ?_, rfl⟩
    simp [gsltRuleWitness, instantiateRule?_eq_some_iff_application.mpr edgeAAApp]
  have h2 : (⟨judgmentPath theoryData aData aData, stepAAAInst, [0, 0], ()⟩ :
      GSLTDagNode Unit).replay (gsltRuleWitness corpus) #[judgmentEdge theoryData aData aData] =
      some #[judgmentEdge theoryData aData aData, judgmentPath theoryData aData aData] := by
    refine (DerivationGraph.Node.replay_eq_some_iff (gsltRuleWitness corpus) _ _ _).mpr
      ⟨[judgmentEdge theoryData aData aData, judgmentEdge theoryData aData aData],
        by simp [DerivationGraph.lookupPremises], ?_, rfl⟩
    simp [gsltRuleWitness, instantiateRule?_eq_some_iff_application.mpr stepAAAApp]
  exact replayFrom_cons_eq (gsltRuleWitness corpus) h1 <|
    replayFrom_cons_eq (gsltRuleWitness corpus) h2 rfl

/-- **Positive Control 2 (Shared-DAG `loop` A→A→A preserves DAG sharing in HOLR v2)**:
compiling the 2-node shared DAG emits `28 + 3 + 13 = 44` HOLR v2 `Layout.Row`s—strictly fewer
than tree-unrolled 3-node compilation (`47`)—and is accepted by both `ProofSystem.checker` and
`Layout.run`. -/
theorem loop_shared_dag_export_positive :
    ∃ (holNodes : List ProofExecution.Receipt) (holRoot : Nat)
      (p : Layout.Placement (ruleWitness (gsltPolicy corpus)) (fun _ => ()) holNodes holRoot)
      (th : Theorem) (m u : HOLMemory),
      p.rows.length = 44 ∧ p.rows.length < 47 ∧
      (ProofSystem.checker (gsltPolicy corpus)).check th (holNodes, holRoot) = true ∧
      Layout.run (ruleWitness (gsltPolicy corpus)) Store.empty p.rows = some m ∧
      m.read ((), .take p.slot) = some (th, u) ∧
      th.sequent = encodeSequent (judgmentPath theoryData aData aData) := by
  obtain ⟨holNodes, holRoot, p, th, m, u, hlen, hrun, hread, hseq⟩ :=
    compileGSLTDag_layout corpus ("gslt-loop", 0) loopSharedDagNodes 1 loopSharedDagNodes_replay rfl
  have hlen44 : p.rows.length = 44 := by simpa [loopSharedDagNodes] using hlen
  have hchk : (ProofSystem.checker (gsltPolicy corpus)).check th (holNodes, holRoot) = true := by
    rw [ProofSystem.checker_check_iff]
    exact (p.agrees (ruleWitness (gsltPolicy corpus)) th).mp ⟨m, u, hrun, hread⟩
  exact ⟨holNodes, holRoot, p, th, m, u, hlen44, by omega, hchk, hrun, hread, hseq⟩

/-! ### Structural Mismatch #1: HOL Light `Theorem.axioms` provenance granularity -/

/-- **Provenance-granularity witness**: the two distinct GSLT derivations `stepDerivation`
(through `B`) and `loopACDerivation` (through `A`) compile to HOL Light theorems with the
EXACT SAME sequent `encodeSequent (Path(θ, A, C))` yet strictly distinct `Theorem.axioms` sets
(hence distinct `Theorem` values). -/
theorem distinct_derivations_distinct_provenance :
    (compileDerivationTheorem corpus stepDerivation).sequent =
      (compileDerivationTheorem corpus loopACDerivation).sequent ∧
    (compileDerivationTheorem corpus stepDerivation).axioms ≠
      (compileDerivationTheorem corpus loopACDerivation).axioms := by
  refine ⟨(compileDerivationTheorem_sequent corpus stepDerivation).trans
      (compileDerivationTheorem_sequent corpus loopACDerivation).symm, ?_⟩
  intro hax
  have hmem : encodeRuleAxiom stepABCInst
      [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
      (judgmentPath theoryData aData cData) ∈
      (compileDerivationTheorem corpus stepDerivation).axioms := by
    simp [compileDerivationTheorem, compileDerivationPair, compileDerivationListPair,
      foldMpComponent, stepDerivation, mpResultTheorem, ruleHornTheorem, ruleAxiomTheorem,
      Theorem.unionResult, Theorem.preserveAxiomsResult, Theorem.axiomResult]
  rw [hax] at hmem
  simp only [compileDerivationTheorem, compileDerivationPair, compileDerivationListPair,
    foldMpComponent, loopACDerivation, mpResultTheorem, ruleHornTheorem, ruleAxiomTheorem,
    Theorem.unionResult, Theorem.preserveAxiomsResult, Theorem.axiomResult,
    Finset.mem_union, Finset.mem_singleton] at hmem
  have hinj : ∀ (ri₁ ri₂ : RuleInstance) (ps₁ ps₂ : List Pattern) (c₁ c₂ : Pattern),
      encodeRuleAxiom ri₁ ps₁ c₁ = encodeRuleAxiom ri₂ ps₂ c₂ → ri₁ = ri₂ := by
    intro ri₁ ri₂ ps₁ ps₂ c₁ c₂ heq
    have hconcl := congrArg (fun s : Sequent => s.concl.term) heq
    simp only [encodeRuleAxiom, encodeRuleAxiomTerm, CanonicalTerm.equalityOfSameType,
      CanonicalTerm.equalityDB, DBTerm.app.injEq] at hconcl
    have htag := hconcl.1.2
    simp only [ruleTag, CanonicalTerm.equalityOfSameType, CanonicalTerm.equalityDB,
      DBTerm.app.injEq] at htag
    exact encodeRuleInstance_injective (CanonicalTerm.ext_term htag.2)
  rcases hmem with heq | heq | heq
  · have hri := hinj _ _ _ _ _ _ heq
    simp [stepABCInst, edgeACInst, InferenceChecker.ruleId] at hri
  · have hri := hinj _ _ _ _ _ _ heq
    simp [stepABCInst, edgeAAInst, InferenceChecker.ruleId] at hri
  · have hri := hinj _ _ _ _ _ _ heq
    simp [stepABCInst, stepAACInst, aData, bData] at hri

/-! ### Negative Control 1: Non-classical calculus (`constructiveCorpus`) & anti-leakage -/

/-- Atomic proposition pattern `Atom`. -/
def atomPat : Pattern := .apply "Atom" []

/-- Object-level negation pattern `Not(x)`. -/
def notPat (x : Pattern) : Pattern := .apply "Not" [x]

/-- Judgment `Holds(x)` (arity 1). -/
def holdsPat (x : Pattern) : Pattern := .apply "Holds" [x]

/-- Single axiom schema `⊢ Holds(Not(Not(Atom)))` with NO double-negation elimination rule. -/
def dnAtomRule : RuleSchema :=
  { id := InferenceChecker.ruleId "dn-atom"
    metavariables := []
    premises := []
    conclusion := holdsPat (notPat (notPat atomPat)) }

/-- Constructor declaration `Atom : Prop` for the constructive fixture language. -/
def atomConstructor : GrammarRule :=
  { label := "Atom", category := "Prop", params := [], syntaxPattern := [] }

/-- Constructor declaration `Not : Prop → Prop` for the constructive fixture language. -/
def notConstructor : GrammarRule :=
  { label := "Not", category := "Prop",
    params := [.simple "inner" (.base "Prop")], syntaxPattern := [] }

/-- Underlying constructor-only language for `constructiveCorpusDef`. -/
def constructiveLangDef : LanguageDef.Source :=
  { name := "constructive-dn-corpus"
    types := [TypeDecl.plain "Prop"]
    terms := [atomConstructor, notConstructor]
    equations := []
    rewrites := [] }

theorem constructiveLangDef_validate : constructiveLangDef.validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_constructorOnly
  · rfl
  · rfl
  · simp [constructiveLangDef, LanguageDef.Source.typeNames]
  · simp [constructiveLangDef, atomConstructor, notConstructor]
  · simp [constructiveLangDef, LanguageDef.Source.typeNames, TypeDecl.plain, atomConstructor,
      notConstructor]
  · simp [constructiveLangDef, LanguageDef.Source.typeNames, TypeDecl.plain, atomConstructor,
      notConstructor, TermParam.typeExpr, TypeExpr.baseNames]
  · simp [constructiveLangDef, atomConstructor, notConstructor]

/-- A concrete non-classical GSLT calculus proving `Holds(Not(Not(Atom)))` without proving
`Holds(Atom)`. -/
def constructiveCorpusDef : CalculusLanguageDef :=
  { toSource := constructiveLangDef
    judgments := [judgmentDecl "Holds" 1]
    rules := [dnAtomRule] }

theorem constructiveCorpusDef_valid : constructiveCorpusDef.isValid = true := by
  simp [constructiveCorpusDef, CalculusLanguageDef.isValid,
    CalculusLanguageDef.judgmentSignatureValid, CalculusLanguageDef.judgmentHeads,
    CalculusLanguageDef.hasValidLocalRules, CalculusLanguageDef.ruleIds,
    constructiveLangDef, atomConstructor, notConstructor,
    dnAtomRule, InferenceChecker.ruleId, judgmentDecl, holdsPat, notPat, atomPat,
    RuleSchema.isValidIn, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, fixedConstructorsValid, languageHasConstructorArity,
    RuleSchema.isLocallyValid, RuleSchema.metavariableNames, RuleSchema.occurrences,
    RuleSchema.patterns, patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest, fixedConstructorListsValid,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead, Pattern.isWellScoped,
    Pattern.isWellScopedAt, Pattern.isWellScopedListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]
  decide

/-- Validated non-classical GSLT calculus fixture. -/
def constructiveCorpus : ValidatedCalculusLanguageDef :=
  ⟨constructiveCorpusDef, constructiveCorpusDef_valid⟩

def dnAtomInst : RuleInstance :=
  { ruleId := InferenceChecker.ruleId "dn-atom", arguments := [] }

theorem dnAtomApp :
    RuleApplication constructiveCorpus dnAtomInst [] (holdsPat (notPat (notPat atomPat))) :=
  instantiateRule?_eq_some_iff_application.mp (by
    simp [dnAtomInst, instantiateRule?, constructiveCorpus, constructiveCorpusDef, dnAtomRule,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, instantiateSchema?,
      instantiateSchemaAt?, instantiateSchemas?, instantiateSchemasAt?, holdsPat, notPat,
      atomPat, InferenceChecker.ruleId])

/-- Positive half: `Holds(Not(Not(Atom)))` IS provable in `constructiveCorpus`. -/
theorem constructive_dn_provable :
    (Systems.GSLTCalculus.signature constructiveCorpus).Provable
      (holdsPat (notPat (notPat atomPat))) :=
  (Systems.GSLTCalculus.provable_iff constructiveCorpus _).mpr
    ⟨.byRule dnAtomInst dnAtomApp .nil⟩

/-- Negative half: `Holds(Atom)` is NOT provable in `constructiveCorpus` (no DNE rule). -/
theorem constructive_atom_unprovable :
    ¬ (Systems.GSLTCalculus.signature constructiveCorpus).Provable (holdsPat atomPat) := by
  intro hprov
  obtain ⟨d⟩ := (Systems.GSLTCalculus.provable_iff constructiveCorpus _).mp hprov
  cases d with
  | byRule ri happ _ =>
      obtain ⟨rule, hlu, _, _, _, hconcl⟩ := happ
      simp only [constructiveCorpus, constructiveCorpusDef, CalculusLanguageDef.lookupRule?,
        List.find?] at hlu
      split at hlu
      · have hrule : rule = dnAtomRule := Option.some.inj hlu.symm
        subst hrule
        simp only [Instantiates, dnAtomRule, holdsPat, notPat, atomPat] at hconcl
        cases hconcl with
        | apply hitems =>
            cases hitems with
            | cons hnot _ =>
                generalize hL : Pattern.apply "Not" [Pattern.apply "Not" [Pattern.apply "Atom" []]] = lhs at hnot
                generalize hR : Pattern.apply "Atom" [] = rhs at hnot
                cases hnot <;> simp at hL hR
                rcases hL with ⟨rfl, _⟩
                simp at hR
      · simp at hlu

/-- **Negative Control 1 (Anti-leakage under full classical HOL Light + HOLR v2)**:
even with ALL 10 HOL Light primitive rules AND classical excluded middle (`∀p. p ∨ ¬p`) admitted
in `gsltClassicalPolicy constructiveCorpus`, `Holds(Atom)` remains UNPROVABLE in HOL Light and
OpenTheory, and EVERY `HOLComponent`, `ProofSystem.Certificate`, and `Layout.Row` program
claiming `encodeSequent (holdsPat atomPat)` is REFUSED! -/
theorem constructive_atom_refused_in_classical_hol :
    (¬ ∃ th : Theorem, th.sequent = encodeSequent (holdsPat atomPat) ∧
        Derives (PolicyPrimitiveRule (gsltClassicalPolicy constructiveCorpus)) th) ∧
    (∀ comp : HOLComponent (gsltPolicy constructiveCorpus),
        (holQDagSequentChecker (gsltPolicy constructiveCorpus) Store.empty).check
          (encodeSequent (holdsPat atomPat)) comp = false) ∧
    (∀ cert : ProofSystem.Certificate,
        (holProofGraphSequentChecker (gsltPolicy constructiveCorpus)).check
          (encodeSequent (holdsPat atomPat)) cert = false) ∧
    (∀ prog : List (Layout.Row Unit Theorem RuleRequest) × Nat,
        (holLayoutSequentChecker (gsltPolicy constructiveCorpus)).check
          (encodeSequent (holdsPat atomPat)) prog = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨th, hseq, hder⟩
    exact constructive_atom_unprovable (classical_em_does_not_leak_openTheory hder hseq)
  · intro comp
    exact Bool.eq_false_iff.mpr fun accepted =>
      constructive_atom_unprovable
        ((gsltThroughQDag_authority constructiveCorpus Store.empty
          (emptyBank_licensed _)).sound (holdsPat atomPat) comp accepted)
  · intro cert
    exact Bool.eq_false_iff.mpr fun accepted =>
      constructive_atom_unprovable
        ((gsltThroughProofGraph_authority constructiveCorpus).sound
          (holdsPat atomPat) cert accepted)
  · intro prog
    exact Bool.eq_false_iff.mpr fun accepted =>
      constructive_atom_unprovable
        ((gsltThroughLayout_authority constructiveCorpus).sound
          (holdsPat atomPat) prog accepted)

/-- **Negative Control 1b (`corpus` non-judgment `aData` and open schema `Fact(θ, x)`)**:
neither is provable even in full classical HOL Light under `gsltClassicalPolicy corpus`, and
every HOLR v2 component claiming either is refused. -/
theorem corpus_unprovables_refused_in_classical_hol :
    (¬ ∃ th : Theorem, th.sequent = encodeSequent aData ∧
        Derives (PolicyPrimitiveRule (gsltClassicalPolicy corpus)) th) ∧
    (¬ ∃ th : Theorem, th.sequent = encodeSequent (judgmentFact theoryData (.fvar "x")) ∧
        Derives (PolicyPrimitiveRule (gsltClassicalPolicy corpus)) th) ∧
    (∀ comp : HOLComponent (gsltPolicy corpus),
        (holQDagSequentChecker (gsltPolicy corpus) Store.empty).check
          (encodeSequent aData) comp = false) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨th, hseq, hder⟩
    exact datum_unprovable (classical_em_does_not_leak_openTheory hder hseq)
  · rintro ⟨th, hseq, hder⟩
    exact open_unprovable (classical_em_does_not_leak_openTheory hder hseq)
  · intro comp
    exact Bool.eq_false_iff.mpr fun accepted =>
      datum_unprovable
        ((gsltThroughQDag_authority corpus Store.empty
          (emptyBank_licensed _)).sound aData comp accepted)

/-! ### Negative Control 2: Wrong axiom policy and missing/tampered premise -/

/-- **Negative Control 2a (Wrong axiom policy)**: the rule axiom for `edge(A,B)` admitted by
`corpus` is NOT admitted by `emptyRuleCorpus`, so BOTH `Authority.evaluate` and
`ProofSystem.checker` refuse it under `gsltPolicy emptyRuleCorpus`. -/
theorem wrong_policy_refused :
    let axSeq := encodeRuleAxiom edgeABInst [] (judgmentEdge theoryData aData bData)
    let axTh := ruleAxiomTheorem edgeABInst [] (judgmentEdge theoryData aData bData)
    let badComp : HOLComponent (gsltPolicy emptyRuleCorpus) :=
      .node () (.axiom axSeq, axTh) []
    let badCert : ProofSystem.Certificate :=
      ([⟨axTh, .axiom axSeq, [], ("tampered-policy", 0)⟩], 0)
    Authority.evaluate (ruleWitness (gsltPolicy emptyRuleCorpus)) Store.empty badComp = none ∧
    (ProofSystem.checker (gsltPolicy emptyRuleCorpus)).check axTh badCert = false := by
  intro axSeq axTh badComp badCert
  have hnot : ¬ gsltPolicy emptyRuleCorpus axSeq := by
    rintro ⟨ri, ps, c, happ, heq⟩
    obtain ⟨rule, hlu, _, _, _, _⟩ := happ
    simp [emptyRuleCorpus, emptyRuleCorpusDefinition, CalculusLanguageDef.lookupRule?] at hlu
  have hinstFalse : (ruleWitness (gsltPolicy emptyRuleCorpus)).isInstance
      (.axiom axSeq) [] axTh = false :=
    Bool.eq_false_iff.mpr fun h => by
      have ⟨_, hsem⟩ :=
        (RuleRequest.isInstance_eq_true_iff (gsltPolicy emptyRuleCorpus) (.axiom axSeq) [] axTh).mp h
      exact hnot hsem.2.1
  refine ⟨?_, ?_⟩
  · simp [badComp, Authority.evaluate, Tree.postorder, Tree.meaning, Tree.arguments,
      Authority.interpret, hinstFalse]
  · simp [badCert, ProofSystem.checker, DerivationGraph.replay, DerivationGraph.replayFrom,
      DerivationGraph.Node.replay, DerivationGraph.lookupPremises, hinstFalse]

/-- **Negative Control 2b (Missing premise / tampered inference step)**: attempting to jump
directly from `ruleUnwrapComponent` of 2-premise rule `step(A,B,C)` (which proves
`Edge(A,B) → Edge(B,C) → Path(A,C)`, NOT `Path(A,C)`) to `encodeSequent (Path(A,C))`, or
forging an `eqMp` node dropping the second premise, is refused by BOTH `Authority.evaluate` and
`ProofSystem.checker`. -/
theorem missing_premise_refused :
    let hornComp := ruleUnwrapComponent corpus stepABCInst
      [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
      (judgmentPath theoryData aData cData)
    let hornTh := ruleHornTheorem stepABCInst
      [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
      (judgmentPath theoryData aData cData)
    let edgeTh := ruleHornTheorem edgeABInst [] (judgmentEdge theoryData aData bData)
    let edgeComp := ruleUnwrapComponent corpus edgeABInst [] (judgmentEdge theoryData aData bData)
    let forgedTh : Theorem := Theorem.emptyResult ∅ (encodeJudgment (judgmentPath theoryData aData cData))
    let forgedComp : HOLComponent (gsltPolicy corpus) :=
      .node () (.inference (.eqMp hornTh edgeTh), forgedTh) [hornComp, edgeComp]
    let forgedCert : ProofSystem.Certificate :=
      (ruleUnwrapReceipts ("forged", 0) stepABCInst
          [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
          (judgmentPath theoryData aData cData) 0 ++
        ruleUnwrapReceipts ("forged", 1) edgeABInst [] (judgmentEdge theoryData aData bData) 3 ++
        [⟨forgedTh, .inference (.eqMp hornTh edgeTh), [2, 5], ("forged", 2)⟩], 6)
    (holQDagSequentChecker (gsltPolicy corpus) Store.empty).check
        (encodeSequent (judgmentPath theoryData aData cData)) hornComp = false ∧
    Authority.evaluate (ruleWitness (gsltPolicy corpus)) Store.empty forgedComp = none ∧
    (ProofSystem.checker (gsltPolicy corpus)).check forgedTh forgedCert = false := by
  intro hornComp hornTh edgeTh edgeComp forgedTh forgedComp forgedCert
  -- First, `hornComp` evaluates to `hornTh`, whose conclusion is `encodeHorn [eAB, eBC] pathAC ≠ encodeJudgment pathAC`:
  have hhornEval : Authority.evaluate (ruleWitness (gsltPolicy corpus)) Store.empty hornComp =
      some (hornTh, Store.empty) :=
    evaluate_of_meaning (ruleUnwrapComponent_meaning stepABCApp)
  have hneqConcl : hornTh.sequent ≠ encodeSequent (judgmentPath theoryData aData cData) := by
    intro hseq
    have hterm := congrArg (fun s : Sequent => s.concl.term) hseq
    change impDB' (encodeJudgment (judgmentEdge theoryData aData bData)).term _ =
      (encodeJudgment (judgmentPath theoryData aData cData)).term at hterm
    simp [impDB', CanonicalTerm.equalityDB, encodeJudgment, encodeJudgmentDB] at hterm
  -- Second, `eqMp hornTh edgeTh` fails its equality-view semantics because `hornTh.sequent.concl`
  -- has LHS `encodeJudgment (Edge A B)` and RHS `lhsImpFn = rhsImpFn ...`, whereas `edgeTh` has
  -- conclusion `encodeJudgment (Edge A B)` (matching LHS), so `eqMp` would conclude `lhsImpFn = rhsImpFn`,
  -- NOT `encodeJudgment (Path A C)`!
  have hforgedInvalid :
      ¬ (RuleRequest.inference (.eqMp hornTh edgeTh)).Semantics (gsltPolicy corpus) forgedTh := by
    rintro ⟨lhs, rhs, ⟨_, heqTerm⟩, _, _, _, hconcl⟩
    change impDB' (encodeJudgment (judgmentEdge theoryData aData bData)).term _ =
      CanonicalTerm.equalityDB lhs.ty lhs.term rhs.term at heqTerm
    simp only [impDB', CanonicalTerm.equalityDB, DBTerm.app.injEq] at heqTerm
    have hrhsEq : rhs.term = CanonicalTerm.equalityDB boolEndoPredTy lhsImpFnDB
        (rhsImpFnDB (encodeJudgment (judgmentEdge theoryData aData bData)).term
          (encodeHorn [judgmentEdge theoryData bData cData]
            (judgmentPath theoryData aData cData)).term) := heqTerm.2.symm
    have hconclTerm : forgedTh.sequent.concl.term = rhs.term := congrArg CanonicalTerm.term hconcl
    rw [hrhsEq] at hconclTerm
    simp [forgedTh, Theorem.emptyResult, encodeJudgment, encodeJudgmentDB,
      CanonicalTerm.equalityDB] at hconclTerm
  have hinstFalse : (ruleWitness (gsltPolicy corpus)).isInstance
      (.inference (.eqMp hornTh edgeTh)) [hornTh, edgeTh] forgedTh = false :=
    Bool.eq_false_iff.mpr fun h =>
      hforgedInvalid ((RuleRequest.isInstance_eq_true_iff (gsltPolicy corpus)
        (.inference (.eqMp hornTh edgeTh)) [hornTh, edgeTh] forgedTh).mp h).2
  refine ⟨?_, ?_, ?_⟩
  · simp [holQDagSequentChecker, hhornEval, hneqConcl]
  · have hhornMean : hornComp.meaning (Authority.interpret (ruleWitness (gsltPolicy corpus)))
        (Store.empty : HOLMemory).bank = some hornTh :=
      ruleUnwrapComponent_meaning stepABCApp
    have hedgeMean : edgeComp.meaning (Authority.interpret (ruleWitness (gsltPolicy corpus)))
        (Store.empty : HOLMemory).bank = some edgeTh :=
      ruleUnwrapComponent_meaning edgeABApp
    simp [forgedComp, Authority.evaluate, Tree.postorder, Tree.meaning, Tree.arguments,
      hhornMean, hedgeMean, Authority.interpret, hinstFalse]
  · refine Bool.eq_false_iff.mpr fun accepted => ?_
    obtain ⟨cache, hrep, _⟩ := (ProofSystem.checker_check_iff (gsltPolicy corpus) forgedTh
      forgedCert).mp accepted
    obtain ⟨c1, _, hrep1, hsz1, hout1, _⟩ :=
      ruleUnwrapReceipts_replay (definition := corpus) ("forged", 0) #[] stepABCApp
    obtain ⟨c2, _, hrep2, hsz2, hout2, hold2⟩ :=
      ruleUnwrapReceipts_replay (definition := corpus) ("forged", 1) c1 edgeABApp
    have h12 : DerivationGraph.replayFrom (ruleWitness (gsltPolicy corpus)) #[]
        (ruleUnwrapReceipts ("forged", 0) stepABCInst
          [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
          (judgmentPath theoryData aData cData) 0 ++
        ruleUnwrapReceipts ("forged", 1) edgeABInst [] (judgmentEdge theoryData aData bData) 3) =
        some c2 := by
      have hc1sz : c1.size = 3 := by simpa using hsz1
      rw [← hc1sz]
      exact DerivationGraph.replayFrom_append (ruleWitness (gsltPolicy corpus)) hrep1 hrep2
    have hsplit := DerivationGraph.replayFrom_append_eq (ruleWitness (gsltPolicy corpus)) #[]
      (ruleUnwrapReceipts ("forged", 0) stepABCInst
          [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
          (judgmentPath theoryData aData cData) 0 ++
        ruleUnwrapReceipts ("forged", 1) edgeABInst [] (judgmentEdge theoryData aData bData) 3)
      [⟨forgedTh, .inference (.eqMp hornTh edgeTh), [2, 5], ("forged", 2)⟩]
    have hrep' : (DerivationGraph.replayFrom (ruleWitness (gsltPolicy corpus)) #[]
      (ruleUnwrapReceipts ("forged", 0) stepABCInst
          [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
          (judgmentPath theoryData aData cData) 0 ++
        ruleUnwrapReceipts ("forged", 1) edgeABInst [] (judgmentEdge theoryData aData bData) 3)).bind
      (fun middle => DerivationGraph.replayFrom (ruleWitness (gsltPolicy corpus)) middle
        [⟨forgedTh, .inference (.eqMp hornTh edgeTh), [2, 5], ("forged", 2)⟩]) = some cache :=
      hsplit.symm.trans hrep
    rw [h12, Option.bind_some] at hrep'
    simp only [DerivationGraph.replayFrom, Bind.bind, Option.bind_eq_some_iff] at hrep'
    obtain ⟨c3, hbad, _⟩ := hrep'
    obtain ⟨ps, hlu, hinst, _⟩ :=
      (DerivationGraph.Node.replay_eq_some_iff (ruleWitness (gsltPolicy corpus)) c2 c3 _).mp hbad
    have hc1sz : c1.size = 3 := by simpa using hsz1
    have h2_2 : c2[2]? = some hornTh := (hold2 2 (by omega)).trans (by simpa using hout1)
    have h2_5 : c2[5]? = some edgeTh := by simpa [hc1sz] using hout2
    simp [DerivationGraph.lookupPremises, h2_2, h2_5] at hlu
    subst hlu
    rw [hinstFalse] at hinst
    cases hinst

/-! ### Negative Control 3: Classical-vs-shallow contrast (`shallow_embedding_classical_leakage`) -/

/-- Atomic Boolean constant `Shallow.Atom : bool` representing `Atom` directly as a HOL Light
proposition in a naive shallow embedding of `constructiveCorpus`. -/
def shallowAtomDB : DBTerm :=
  .const (gsltConst ["GSLT", "Shallow"] "Atom") Ty.bool

def shallowAtomCanonical : CanonicalTerm :=
  ⟨shallowAtomDB, Ty.bool, by simp [shallowAtomDB]⟩

/-- The shallow negation `¬ Shallow.Atom : bool`. -/
def shallowNotAtomCanonical : CanonicalTerm :=
  ⟨DerivedRules.notAppDB shallowAtomDB, Ty.bool,
    DerivedRules.inferType_notAppDB_iff.mpr ⟨by simp [shallowAtomDB], rfl⟩⟩

/-- The shallow double-negation axiom `⊢ ¬¬ Shallow.Atom`, naively translating `dnAtomRule`. -/
def shallowDNSequent : Sequent :=
  ⟨∅, ⟨DerivedRules.notAppDB (DerivedRules.notAppDB shallowAtomDB), Ty.bool,
    DerivedRules.inferType_notAppDB_iff.mpr
      ⟨DerivedRules.inferType_notAppDB_iff.mpr ⟨by simp [shallowAtomDB], rfl⟩, rfl⟩⟩⟩

/-- Naive shallow-embedding policy for `constructiveCorpus` in classical HOL Light: admits the
shallow double-negation axiom `⊢ ¬¬P` together with excluded middle `⊢ ∀p. p ∨ ¬p`. -/
def shallowClassicalPolicy : AxiomPolicy :=
  fun s => s = shallowDNSequent ∨ s = excludedMiddleSequent

private theorem kernelProvable_of_axiom {policy : AxiomPolicy} {s : Sequent}
    (hpol : policy s) (hbool : s.IsBool) :
    KernelProvable policy s.hyp s.concl.term :=
  ⟨Theorem.axiomResult s hbool,
    Derives.node [] (Theorem.axiomResult s hbool)
      ⟨.core (.axiom s), rfl, hpol, ⟨.core (.axiom hbool ⟨rfl, rfl, rfl⟩)⟩⟩
      (fun _ h => nomatch h),
    rfl, rfl⟩

/-- **Negative Control 3 (Classical leakage in a naive shallow embedding)**:
mapping `Holds(Not(Not(Atom)))` directly to classical HOL Light's `¬¬P` with excluded middle
LEAKS `⊢ P`—even though `constructiveCorpus` does NOT prove `Holds(Atom)`! -/
theorem shallow_embedding_classical_leakage :
    ∃ th : Theorem, th.sequent = ⟨∅, shallowAtomCanonical⟩ ∧
      Derives (PolicyPrimitiveRule shallowClassicalPolicy) th := by
  have hDNBool : shallowDNSequent.IsBool := by
    refine ⟨rfl, fun t ht => nomatch ht⟩
  have hEMBool : excludedMiddleSequent.IsBool := by
    refine ⟨?_, fun t ht => nomatch ht⟩
    simp [excludedMiddleSequent, ExcludedMiddle.excludedMiddleTerm,
      CanonicalTerm.ofFormulaTranslation, CanonicalTerm.IsBool]
  have hDN : KernelProvable shallowClassicalPolicy ∅
      (DerivedRules.notAppDB (DerivedRules.notAppDB shallowAtomDB)) :=
    kernelProvable_of_axiom (Or.inl rfl) hDNBool
  have hEM : KernelProvable shallowClassicalPolicy ∅
      (DerivedRules.forallAppDB Ty.bool
        (.abs Ty.bool (DerivedRules.orAppDB (.bound 0) (DerivedRules.notAppDB (.bound 0))))) :=
    kernelProvable_of_axiom (Or.inr rfl) hEMBool
  have hAtomTy : shallowAtomDB.inferType [] = some Ty.bool := by simp [shallowAtomDB]
  have hOr : KernelProvable shallowClassicalPolicy ∅
      (DerivedRules.orAppDB shallowAtomCanonical.term shallowNotAtomCanonical.term) := by
    have hsp := KernelProvable.spec hEM hAtomTy
    have hinst : DBTerm.instantiateAt shallowAtomDB 0
        (DerivedRules.orAppDB (.bound 0) (DerivedRules.notAppDB (.bound 0))) =
        DerivedRules.orAppDB shallowAtomCanonical.term shallowNotAtomCanonical.term := by
      simp [DerivedRules.orAppDB, DerivedRules.notAppDB, shallowAtomCanonical,
        shallowNotAtomCanonical, DBTerm.instantiateAt,
        DBTerm.instantiateAt_closed DerivedRules.inferType_orDB,
        DBTerm.instantiateAt_closed DerivedRules.inferType_notDB]
    rw [hinst] at hsp
    exact hsp
  have hLeft : KernelProvable shallowClassicalPolicy {shallowAtomCanonical} shallowAtomDB :=
    KernelProvable.assume shallowAtomCanonical rfl
  have hRight : KernelProvable shallowClassicalPolicy {shallowNotAtomCanonical} shallowAtomDB := by
    have hF : KernelProvable shallowClassicalPolicy (∅ ∪ {shallowNotAtomCanonical})
        ExcludedMiddle.falsityDefinitionDB :=
      KernelProvable.mp (KernelProvable.notElim hDN)
        (KernelProvable.assume shallowNotAtomCanonical rfl)
    exact (KernelProvable.contr hF hAtomTy).congr_hyp (Finset.empty_union _)
  have hRes : KernelProvable shallowClassicalPolicy ∅ shallowAtomDB :=
    (KernelProvable.disjCases shallowAtomCanonical shallowNotAtomCanonical hOr hLeft hRight).congr_hyp
      (by simp)
  obtain ⟨th, hder, hhyp, hconcl⟩ := hRes
  refine ⟨th, Sequent.ext hhyp (CanonicalTerm.ext_term hconcl), hder⟩

/-- **Headline contrast (Deep `GSLT_Derives` policy blocks classical leakage vs shallow embedding
leaks)**:
1. `constructiveCorpus` does NOT prove `Holds(Atom)`,
2. a naive shallow embedding in classical HOL Light DOES prove `⊢ Shallow.Atom`, yet
3. our faithful deep-predicate `gsltClassicalPolicy constructiveCorpus` does NOT prove
   `⊢ GSLT_Derives (encodePattern (Holds Atom))`, even with `excludedMiddleSequent` admitted! -/
theorem deep_vs_shallow_contrast :
    (¬ (Systems.GSLTCalculus.signature constructiveCorpus).Provable (holdsPat atomPat)) ∧
    (∃ th : Theorem, th.sequent = ⟨∅, shallowAtomCanonical⟩ ∧
        Derives (PolicyPrimitiveRule shallowClassicalPolicy) th) ∧
    (¬ ∃ th : Theorem, th.sequent = encodeSequent (holdsPat atomPat) ∧
        Derives (PolicyPrimitiveRule (gsltClassicalPolicy constructiveCorpus)) th) :=
  ⟨constructive_atom_unprovable,
    shallow_embedding_classical_leakage,
    constructive_atom_refused_in_classical_hol.1⟩

/-! ### Structural Mismatch #2 & #3: Scoped binders vs HOL `Abs`, and non-unit step cost -/

/-- **Structural Mismatch #2 (Binder metadata and local-vs-bound distinction preserved)**:
GSLT distinguishes `.lambda (some "x") (.bvar 0)` from `.lambda (some "y") (.bvar 0)` (different
binder display names), from `.lambda none (.bvar 0)`, and from `.fvar "x"` (local hypothesis /
free reference vs object binder). HOL Light's alpha-canonical `Abs` collapses binder names, so
encoding patterns as deep data in `patTy` preserves all three distinctions injectively. -/
theorem encodePattern_separates_binders_and_local_ref :
    encodePattern (.lambda (some "x") (.bvar 0)) ≠ encodePattern (.lambda (some "y") (.bvar 0)) ∧
    encodePattern (.lambda (some "x") (.bvar 0)) ≠ encodePattern (.lambda none (.bvar 0)) ∧
    encodePattern (.lambda (some "x") (.bvar 0)) ≠ encodePattern (.fvar "x") ∧
    encodePattern (.bvar 0) ≠ encodePattern (.fvar "x") := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := encodePattern_injective h; simp at this
  · intro h; have := encodePattern_injective h; simp at this
  · intro h; have := encodePattern_injective h; simp at this
  · intro h; have := encodePattern_injective h; simp at this

/-- **Structural Mismatch #3 (Explicit non-unit compilation cost)**:
exporting one 2-premise GSLT `step` node does not take 1 HOL Light step; it expands to
`3 + 5 * 2 = 13` primitive HOL Light steps after the fixed `28`-step `thMP` prelude, giving
`44` rows for the 2-node shared `loop` graph and `47` rows for the 3-node `path` graph. -/
theorem non_unit_compilation_cost :
    (thMPReceipts ("cost", 0)).length = 28 ∧
    (ruleUnwrapReceipts ("cost", 0) stepABCInst
      [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
      (judgmentPath theoryData aData cData) 0).length = 3 ∧
    (mpStepReceipts ("cost", 0) (judgmentEdge theoryData aData bData)
      [judgmentEdge theoryData bData cData] (judgmentPath theoryData aData cData)
      (ruleHornTheorem edgeABInst [] (judgmentEdge theoryData aData bData))
      (ruleHornTheorem stepABCInst
        [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
        (judgmentPath theoryData aData cData)) 0 1 2).length = 5 :=
  ⟨thMPReceipts_length _, ruleUnwrapReceipts_length _ _ _ _ _,
    mpStepReceipts_length _ _ _ _ _ _ _ _ _⟩

end Controls

end Mettapedia.Logic.TierZero.QDag.HOLLightExport
