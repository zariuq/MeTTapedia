module

public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.CoreInferences
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Renaming

/-!
# The fourteen inferences of the extended page

The page's theory `Extended()` has the three judgments of the core and `vlookup` (`extendedDecls`), and it adds three
inferences to the eleven of the core (`extendedRows`), written here as Lean values. The file is read and compared with
them in `LeanExtendedLogicSource`.

`VarZeta`, `Let` and `Zeta` say that a variable of a `let` is equal to its value, that `let` is compatible with `≡`, and
that `let x := v; b` is `b` at `v`. The body is typed under the hypotheses `x ∈ A` and `vlookup(x, v, A)`.

`SaysExtended` states what the three say of a set of sequents over the specification's terms, and `obeys_extended_iff`
proves that the fourteen inferences say this and `SaysCore`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean4Lean (VLevel)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.Languages.Lean.Spec (Expr)
open LeanHypothetical (E L EE leanDecls leanRows fv ap bind inst eqC lookupC levelC sortP piP lamP binder)

/-! ## The judgments and inferences, as Lean values -/

/-- `vlookup(Expr, Expr, Expr);` -/
def addedDecls : List Declaration := [⟨"vlookup", [E, E, E], [], .ordinary⟩]

/-- **The judgments of the extended page**: `≡`, `∈` and `≈` of the core, and `vlookup`. -/
abbrev extendedDecls : List Declaration := leanDecls ++ addedDecls

/-- `vlookup(x, v, T)`. -/
def vlookupC (x v T : Pattern) : Call := ⟨"vlookup", [x, v, T]⟩

/-- `"lean:let"(v, A, ^x.?b[x])`. -/
def letP (v A : Pattern) (b : String) : Pattern := ap "lean:let" [v, A, bind "x" (inst b (fv "x"))]

/-- `fresh x:Expr with x ∈ A in {with vlookup(x, v, A) in {P}}`. -/
def letBinder (v A : Pattern) (P : Call) : Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Premise :=
  .fresh "x" E [.assuming (lookupC (fv "x") A) [.assuming (vlookupC (fv "x") v A) [.call P]]]

/-- `VarZeta . x:Expr, v:Expr, T:Expr | vlookup(x, v, T) |- x ≡ v : T;` -/
def varZetaRow : Inference :=
  ⟨"VarZeta", [("x", E), ("v", E), ("T", E)], [.call (vlookupC (fv "x") (fv "v") (fv "T"))],
    eqC (fv "x") (fv "v") (fv "T")⟩

/-- `Let . A, C:Expr, u:Level, v, w:Expr, b, d, B:Expr -> Expr | A ≡ C : "lean:sort"(u), v ≡ w : A,
fresh x:Expr with x ∈ A in {with vlookup(x, v, A) in {?b[x] ≡ ?d[x] : ?B[x]}}
|- "lean:let"(v, A, ^x.?b[x]) ≡ "lean:let"(w, C, ^x.?d[x]) : ?B[v];` -/
def letRow : Inference :=
  ⟨"Let", [("A", E), ("C", E), ("u", L), ("v", E), ("w", E), ("b", EE), ("d", EE), ("B", EE)],
    [.call (eqC (fv "A") (fv "C") (sortP (fv "u"))), .call (eqC (fv "v") (fv "w") (fv "A")),
      letBinder (fv "v") (fv "A") (eqC (inst "b" (fv "x")) (inst "d" (fv "x")) (inst "B" (fv "x")))],
    eqC (letP (fv "v") (fv "A") "b") (letP (fv "w") (fv "C") "d") (inst "B" (fv "v"))⟩

/-- `Zeta . v, A:Expr, b, B:Expr -> Expr | v ≡ v : A,
fresh x:Expr with x ∈ A in {with vlookup(x, v, A) in {?b[x] ≡ ?b[x] : ?B[x]}}
|- "lean:let"(v, A, ^x.?b[x]) ≡ ?b[v] : ?B[v];` -/
def zetaRow : Inference :=
  ⟨"Zeta", [("v", E), ("A", E), ("b", EE), ("B", EE)],
    [.call (eqC (fv "v") (fv "v") (fv "A")),
      letBinder (fv "v") (fv "A") (eqC (inst "b" (fv "x")) (inst "b" (fv "x")) (inst "B" (fv "x")))],
    eqC (letP (fv "v") (fv "A") "b") (inst "b" (fv "v")) (inst "B" (fv "v"))⟩

/-- The three inferences for `let`. -/
def letRows : List Inference := [varZetaRow, letRow, zetaRow]

/-- **The fourteen inferences of the extended page.** -/
def extendedRows : List Inference := leanRows ++ letRows

/-! ## The added judgment over the specification's terms -/

/-- The judgments of the extended page. -/
abbrev J := Judgment (model Expr) extendedDecls

/-- `vlookup(x, v, A)`: the variable `x` of a `let` has the value `v` and the type `A`. -/
def vlookupJ (x v A : Expr) : J := (⟨3, by decide⟩, [.term x, .term v, .term A])

section Read

variable (a : Assign (Val Expr)) (sc : List String)

theorem readCall_vlookupC (x v t : Pattern) : readCall (model Expr) (leanDecls ++ addedDecls) sc a (vlookupC x v t) =
    (readTerm a sc x).bind fun x' => (readTerm a sc v).bind fun v' => (readTerm a sc t).map fun A =>
      vlookupJ x' v' A := by
  show (((readTerm a sc x).map Val.term).bind fun v₁ => (((readTerm a sc v).map Val.term).bind fun v₂ =>
    (((readTerm a sc t).map Val.term).bind fun v₃ => some [v₃]).map (v₂ :: ·)).map (v₁ :: ·)).map
      ((⟨3, by decide⟩ : Fin extendedDecls.length), ·) = _
  cases readTerm a sc x <;> cases readTerm a sc v <;> cases readTerm a sc t <;> rfl

theorem readTerm_letP (v A : Pattern) (b : String) : readTerm a [] (letP v A b) =
    (readTerm a [] v).bind fun v' => (readTerm a [] A).bind fun A' =>
      (readTerm a ["x"] (inst b (fv "x"))).map fun b' => Expr.letE A' v' b' := rfl

end Read

/-- A premise under the binder of a `let`, with the type and the value of its variable as hypotheses. -/
theorem holds_let {D : Sequents (model Expr) (leanDecls ++ addedDecls)} {n : ℕ} {H : List J} {a : Assign (Val Expr)}
    {c type value : Call} : Holds D n H a ⟨[("x", E)], [([("x", E)], value), ([("x", E)], type)], c⟩ ↔
      ∃ j k m, readCall (model Expr) (leanDecls ++ addedDecls) ["x"] a c = some j ∧
        readCall (model Expr) (leanDecls ++ addedDecls) ["x"] a value = some k ∧
        readCall (model Expr) (leanDecls ++ addedDecls) ["x"] a type = some m ∧ D (n + 1) (k :: m :: past 1 H) j := by
  have facts : readFacts (model Expr) (leanDecls ++ addedDecls) 1 a [([("x", E)], value), ([("x", E)], type)] =
      (readCall (model Expr) (leanDecls ++ addedDecls) ["x"] a value).bind fun k =>
        (readCall (model Expr) (leanDecls ++ addedDecls) ["x"] a type).map fun m => [k, m] := by
    refine (readFacts_cons (scope := [("x", E)])).trans ?_
    refine congrArg _ (funext fun k => ?_)
    rw [readFacts_cons (scope := [("x", E)])]
    show ((readCall (model Expr) (leanDecls ++ addedDecls) ["x"] a type).bind fun m => some [m]).map _ = _
    cases readCall (model Expr) (leanDecls ++ addedDecls) ["x"] a type <;> rfl
  constructor
  · rintro ⟨j, F, call, read, h⟩
    obtain ⟨k, value, read⟩ := Option.bind_eq_some_iff.mp (facts.symm.trans read)
    obtain ⟨m, type, rfl⟩ := Option.map_eq_some_iff.mp read
    exact ⟨j, k, m, call, value, type, h⟩
  · rintro ⟨j, k, m, call, value, type, h⟩
    exact ⟨j, [k, m], call, facts.trans (by rw [value, type]; rfl), h⟩

/-! ## What the inferences say -/

/-- **What the three added inferences say** of a set of sequents. -/
structure SaysExtended (D : Sequents (model Expr) extendedDecls) : Prop where
  varZeta {n H} {x v A : Expr} : D n H (vlookupJ x v A) → D n H (eqJ x v A)
  letE {n H} {A C : Expr} {u : VLevel} {v w b d B : Expr} : D n H (eqJ A C (.sort u)) → D n H (eqJ v w A) →
    D (n + 1) (vlookupJ (.bvar 0) v.lift A.lift :: lookupJ (.bvar 0) A.lift :: past 1 H) (eqJ b d B) →
      D n H (eqJ (.letE A v b) (.letE C w d) (B.inst v))
  zeta {n H} {v A b B : Expr} : D n H (eqJ v v A) →
    D (n + 1) (vlookupJ (.bvar 0) v.lift A.lift :: lookupJ (.bvar 0) A.lift :: past 1 H) (eqJ b b B) →
      D n H (eqJ (.letE A v b) (b.inst v) (B.inst v))

theorem proper_added : ∀ r ∈ letRows, proper extendedDecls r = true := by
  simp only [letRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨rfl, rfl, rfl⟩

theorem obeys_added_iff {D : Sequents (model Expr) extendedDecls} :
    (∀ r ∈ letRows, Obeys D r) ↔ SaysExtended D := by
  rw [show (∀ r ∈ letRows, Obeys D r) ↔ ∀ r ∈ letRows, Says D r from
    forall₂_congr fun r member => obeys_iff_says (proper_added r member)]
  simp only [letRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  read_inferences [varZetaRow, letRow, zetaRow, letBinder, holds_let, readCall_vlookupC, readTerm_letP]
  simp only [show ∀ e : Expr, Terms.rename (fun x => x + 1) e = e.lift from fun e => (lift_eq e).symm]
  constructor
  · rintro ⟨varZeta, letE, zeta⟩
    exact
      { varZeta := varZeta _ _ _ _ _
        letE := letE _ _ _ _ _ _ _ _ _ _
        zeta := zeta _ _ _ _ _ _ }
  · exact fun h => ⟨fun _ _ _ _ _ => h.varZeta, fun _ _ _ _ _ _ _ _ _ _ => h.letE, fun _ _ _ _ _ _ => h.zeta⟩

/-- **The fourteen inferences say what `SaysCore` and `SaysExtended` state.** -/
theorem obeys_extended_iff {D : Sequents (model Expr) extendedDecls} :
    (∀ r ∈ extendedRows, Obeys D r) ↔ SaysCore D ∧ SaysExtended D := by
  rw [← obeys_core_iff, ← obeys_added_iff, extendedRows]
  exact List.forall_mem_append

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
