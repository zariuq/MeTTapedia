module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Page
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoTable
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.TableLayout
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading

/-!
# Peano arithmetic, read from its page

`MM0Logic.module` contains the theory `Peano(mm0)` and its instance `PeanoArithmetic`, which `Page.lean` loads.
This file says what the loader reads and lays out the table of `peano.mm0` on it.

* `page_read` and `language_eq`: what the loader reads. The three sorts, the 18 operations, the 6 equations and the
  26 inferences are written out here; the judgment and the first inference, conversion, are those of the core.
* `labels_eq`: the operations, equations and inferences have the names of the declarations of `peano.mm0`, in
  the same order. The page writes `zero` for `d0` and adds `_def` to the name of a defined term.
* `layout`: each sort and each term of the table is the sort and the operation of the page, with the same
  arguments and bound variables. The page has no other operations but substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax (SyntaxItem)
open Mettapedia.Languages.MM0.Kernel (TermDecl)
open Mettapedia.Languages.MM0.GSLTPresentation (regularPositions boundPositions)

/-! ## Sorts and operations -/

/-- The sorts of the page. -/
def families : List ParametricDecode.Family := [⟨.plain "Wff", []⟩, ⟨.plain "Nat", []⟩, ⟨.plain "Set", []⟩]

abbrev H : Sorts := ParametricDecode.heads families

theorem wff_arity : H "Wff" = some 0 := by decide +kernel
theorem nat_arity : H "Nat" = some 0 := by decide +kernel
theorem set_arity : H "Set" = some 0 := by decide +kernel

variable {U V : Type}

/-- The sort of the page for a sort of the table. A table has three sorts; other numbers are sent to sorts that
the page does not use. -/
def sortOf : Nat → Ty H U
  | 0 => Ty.con "Wff" [] wff_arity
  | 1 => Ty.con "Nat" [] nat_arity
  | 2 => Ty.con "Set" [] set_arity
  | n + 3 => (sortOf n).multiBinder

/-- An argument that binds nothing. -/
def plain (x : String) (s : Nat) : Mettapedia.GSLT.LanguageDef.Parametric.Field (Ty H (Parameter [])) := ⟨x, [], sortOf s⟩

/-- A formula below a number variable. -/
def binding (p : String) : Mettapedia.GSLT.LanguageDef.Parametric.Field (Ty H (Parameter [])) :=
  ⟨p, [(some "x", sortOf nat)], sortOf wff⟩

def operation (label : String) (fields : List (Mettapedia.GSLT.LanguageDef.Parametric.Field (Ty H (Parameter []))))
    (result : Nat) (notation' : List SyntaxItem) : Scheme H Constructor :=
  ⟨[], by decide, ⟨label, fields, sortOf result, notation'⟩⟩

open Mettapedia.OSLF.MeTTaIL.Syntax.SyntaxItem in
/-- **The operations of the page.** -/
def constructors : List (Scheme H Constructor) :=
  [operation "im" [plain "p" wff, plain "q" wff] wff [nonTerminal "p", terminal "->", nonTerminal "q"],
   operation "not" [plain "p" wff] wff [terminal "~", nonTerminal "p"],
   operation "an" [plain "p" wff, plain "q" wff] wff [nonTerminal "p", terminal "/\\", nonTerminal "q"],
   operation "iff" [plain "p" wff, plain "q" wff] wff [nonTerminal "p", terminal "<->", nonTerminal "q"],
   operation "tru" [] wff [terminal "T."],
   operation "al" [binding "p"] wff [terminal "A.", nonTerminal "p"],
   operation "ex" [binding "p"] wff [terminal "E.", nonTerminal "p"],
   operation "eq" [plain "a" nat, plain "b" nat] wff [nonTerminal "a", terminal "=", nonTerminal "b"],
   operation "ne" [plain "a" nat, plain "b" nat] wff [nonTerminal "a", terminal "!=", nonTerminal "b"],
   operation "sb" [plain "a" nat, binding "p"] wff
     [terminal "[", nonTerminal "a", terminal "/", terminal "]", nonTerminal "p"],
   operation "ab" [binding "p"] set [terminal "{", nonTerminal "p", terminal "}"],
   operation "el" [plain "a" nat, plain "A" set] wff [nonTerminal "a", terminal "e.", nonTerminal "A"],
   operation "eqs" [plain "A" set, plain "B" set] wff [nonTerminal "A", terminal "==", nonTerminal "B"],
   operation "zero" [] nat [terminal "0"],
   operation "suc" [plain "n" nat] nat [terminal "suc", nonTerminal "n"],
   operation "the" [plain "A" set] nat [terminal "the", nonTerminal "A"],
   operation "add" [plain "a" nat, plain "b" nat] nat [nonTerminal "a", terminal "+", nonTerminal "b"],
   operation "mul" [plain "a" nat, plain "b" nat] nat [nonTerminal "a", terminal "*", nonTerminal "b"]]

/-! ## Equations and inferences -/

namespace Written
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

/-- An unknown of an inference, or an operation without arguments. -/
def name (x : String) : Pattern := .fvar x
def lam (x : String) (t : Pattern) : Pattern := .lambda (some x) t
/-- An unknown applied to arguments. -/
def use (f : String) (xs : List String) : Pattern := .apply Pattern.evalHead ((f :: xs).map .fvar)

def im (s t : Pattern) : Pattern := .apply "im" [s, t]
def no (s : Pattern) : Pattern := .apply "not" [s]
def an (s t : Pattern) : Pattern := .apply "an" [s, t]
def iff (s t : Pattern) : Pattern := .apply "iff" [s, t]
def al (x : String) (s : Pattern) : Pattern := .apply "al" [lam x s]
def ex (x : String) (s : Pattern) : Pattern := .apply "ex" [lam x s]
def eq (s t : Pattern) : Pattern := .apply "eq" [s, t]
def ne (s t : Pattern) : Pattern := .apply "ne" [s, t]
def sb (s : Pattern) (x : String) (t : Pattern) : Pattern := .apply "sb" [s, lam x t]
def ab (x : String) (s : Pattern) : Pattern := .apply "ab" [lam x s]
def el (s t : Pattern) : Pattern := .apply "el" [s, t]
def eqs (s t : Pattern) : Pattern := .apply "eqs" [s, t]
def suc (s : Pattern) : Pattern := .apply "suc" [s]
def the (s : Pattern) : Pattern := .apply "the" [s]
def add (s t : Pattern) : Pattern := .apply "add" [s, t]
def mul (s t : Pattern) : Pattern := .apply "mul" [s, t]

def a := name "a"
def b := name "b"
def c := name "c"
def d := name "d"
def p := name "p"
def q := name "q"
def r := name "r"
def x := name "x"
def y := name "y"
def A := name "A"
def B := name "B"
def zero := name "zero"

abbrev Unknowns := List (String × Ty H (Parameter []))

/-- The sort of a formula that depends on a number, and of one that depends on two. -/
def property : Ty H (Parameter []) := .arrow (sortOf nat) (sortOf wff)
def relation : Ty H (Parameter []) := .arrow (sortOf nat) property

def equation (label : String) (unknowns : Unknowns) (l r : Pattern) : Scheme H ParametricDecode.Rule :=
  ⟨[], by decide, ⟨label, unknowns, [], .equation l r, [], none, []⟩⟩

def inference (label : String) (unknowns : Unknowns) (conclusion : Pattern)
    (premises : List (ParametricDecode.Hypothesis (Ty H (Parameter []))) := []) : Scheme H ParametricDecode.Rule :=
  ⟨[], by decide, ⟨label, unknowns, premises, .judgment ⟨"theorem", [conclusion]⟩, [], none, []⟩⟩

/-- The equations of the page. -/
def equations : List (Scheme H ParametricDecode.Rule) :=
  [equation "an_def" [("p", sortOf wff), ("q", sortOf wff)] (an p q) (no (im p (no q))),
   equation "iff_def" [("p", sortOf wff), ("q", sortOf wff)] (iff p q) (an (im p q) (im q p)),
   equation "ex_def" [("p", property)] (ex "x" (use "p" ["x"])) (no (al "x" (no (use "p" ["x"])))),
   equation "ne_def" [("a", sortOf nat), ("b", sortOf nat)] (ne a b) (no (eq a b)),
   equation "sb_def" [("a", sortOf nat), ("p", property)] (sb a "x" (use "p" ["x"]))
     (al "y" (im (eq y a) (al "x" (im (eq x y) (use "p" ["x"]))))),
   equation "eqs_def" [("A", sortOf set), ("B", sortOf set)] (eqs A B) (al "x" (iff (el x A) (el x B)))]

/-- The inferences of the page. -/
def inferences : List (Scheme H ParametricDecode.Rule) :=
  [inference "ax_1" [("p", sortOf wff), ("q", sortOf wff)] (im p (im q p)),
   inference "ax_2" [("p", sortOf wff), ("q", sortOf wff), ("r", sortOf wff)]
     (im (im p (im q r)) (im (im p q) (im p r))),
   inference "ax_3" [("p", sortOf wff), ("q", sortOf wff)] (im (im (no p) (no q)) (im q p)),
   inference "ax_mp" [("p", sortOf wff), ("q", sortOf wff)] q
     [.call ⟨"theorem", [im p q]⟩, .call ⟨"theorem", [p]⟩],
   inference "itru" [] (name "tru"),
   inference "ax_gen" [("p", property)] (al "x" (use "p" ["x"]))
     [.fresh "x" (sortOf nat) [.call ⟨"theorem", [use "p" ["x"]]⟩]],
   inference "ax_4" [("p", property), ("q", property)] (im (al "x" (im (use "p" ["x"]) (use "q" ["x"])))
     (im (al "x" (use "p" ["x"])) (al "x" (use "q" ["x"])))),
   inference "ax_5" [("p", sortOf wff)] (im p (al "x" p)),
   inference "ax_6" [("a", sortOf nat)] (ex "x" (eq x a)),
   inference "ax_7" [("a", sortOf nat), ("b", sortOf nat), ("c", sortOf nat)] (im (eq a b) (im (eq a c) (eq b c))),
   inference "ax_10" [("p", property)]
     (im (no (al "x" (use "p" ["x"]))) (al "y" (no (al "x" (use "p" ["x"]))))),
   inference "ax_11" [("p", relation)]
     (im (al "x" (al "y" (use "p" ["x", "y"]))) (al "y" (al "x" (use "p" ["x", "y"])))),
   inference "ax_12" [("x", sortOf nat), ("a", sortOf nat), ("p", property)]
     (im (eq x a) (im (use "p" ["x"]) (al "y" (im (eq y a) (use "p" ["y"]))))),
   inference "elab" [("a", sortOf nat), ("p", property)]
     (iff (el a (ab "x" (use "p" ["x"]))) (sb a "x" (use "p" ["x"]))),
   inference "ax_8" [("a", sortOf nat), ("b", sortOf nat), ("A", sortOf set)] (im (eq a b) (im (el a A) (el b A))),
   inference "peano1" [("a", sortOf nat)] (ne (suc a) zero),
   inference "peano2" [("a", sortOf nat), ("b", sortOf nat)] (iff (eq (suc a) (suc b)) (eq a b)),
   inference "peano5" [("p", property)] (im (sb zero "x" (use "p" ["x"])) (im
     (al "x" (im (use "p" ["x"]) (sb (suc x) "y" (use "p" ["y"])))) (al "x" (use "p" ["x"])))),
   inference "theid" [("A", sortOf set), ("a", sortOf nat)] (im (eqs A (ab "x" (eq x a))) (eq (the A) a)),
   inference "the0" [("A", sortOf set)] (im (no (ex "y" (eqs A (ab "x" (eq x y))))) (eq (the A) zero)),
   inference "addeq" [("a", sortOf nat), ("b", sortOf nat), ("c", sortOf nat), ("d", sortOf nat)]
     (im (eq a b) (im (eq c d) (eq (add a c) (add b d)))),
   inference "muleq" [("a", sortOf nat), ("b", sortOf nat), ("c", sortOf nat), ("d", sortOf nat)]
     (im (eq a b) (im (eq c d) (eq (mul a c) (mul b d)))),
   inference "add0" [("a", sortOf nat)] (eq (add a zero) a),
   inference "addS" [("a", sortOf nat), ("b", sortOf nat)] (eq (add a (suc b)) (suc (add a b))),
   inference "mul0" [("a", sortOf nat)] (eq (mul a zero) zero),
   inference "mulS" [("a", sortOf nat), ("b", sortOf nat)] (eq (mul a (suc b)) (add (mul a b) a))]
end Written

/-! ## What the loader reads -/

/-- Conversion, the equations and the inferences. -/
def rules : List (Scheme H ParametricDecode.Rule) := coreRules ++ (Written.equations ++ Written.inferences)

/-- **The page of Peano arithmetic.** -/
def signature : ParametricDecode.Declarations H := ⟨constructors, coreJudgments, rules⟩

theorem page_read : ParametricDeclarations.readNamed [] PeanoArithmetic.module =
    .ok ⟨["PeanoArithmetic"], ⟨families, signature⟩⟩ := by kernel_reflexivity

/-- **The theory of the file is this page.** -/
theorem language_eq : PeanoArithmetic.language = .ok ⟨families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

/-! ## The table on the page -/

theorem sortOf_subst {W : Type} (σ : U → Ty H W) : ∀ s, (sortOf s).subst σ = sortOf s
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => (Ty.subst_multiBinder σ _).trans (congrArg Ty.multiBinder (sortOf_subst σ n))

theorem sortOf_injective : ∀ {s s' : Nat}, (sortOf s : Ty H U) = sortOf s' → s = s'
  | 0, 0, _ | 1, 1, _ | 2, 2, _ => rfl
  | n + 3, m + 3, h => congrArg (· + 3) (sortOf_injective (Ty.ext (SortExpr.multiBinder.inj (congrArg Ty.expr h))))
  | 0, 1, h | 0, 2, h | 1, 0, h | 1, 2, h | 2, 0, h | 2, 1, h =>
    absurd (SortExpr.con.inj (congrArg Ty.expr h)).1 (by decide)
  | 0, _ + 3, h | 1, _ + 3, h | 2, _ + 3, h | _ + 3, 0, h | _ + 3, 1, h | _ + 3, 2, h =>
    nomatch congrArg Ty.expr h

theorem sortOf_base (s : Nat) : (∃ name, (sortOf s : Ty H U).expr = .con name []) ∨
    ∃ a, (sortOf s : Ty H U).expr = .multiBinder a :=
  match s with
  | 0 | 1 | 2 => .inl ⟨_, rfl⟩
  | _ + 3 => .inr ⟨_, rfl⟩

/-- The sorts of the page as names for the sorts of the table. -/
def sortNames : SortNames H where
  sort := sortOf
  subst := sortOf_subst
  injective := sortOf_injective
  not_arrow s a b h := by
    rcases sortOf_base (U := _) s with ⟨_, e⟩ | ⟨_, e⟩ <;> exact nomatch e.symm.trans (congrArg Ty.expr h)
  not_collection s k a h := by
    rcases sortOf_base (U := _) s with ⟨_, e⟩ | ⟨_, e⟩ <;> exact nomatch e.symm.trans (congrArg Ty.expr h)

theorem no_parameters : ∀ i : Fin constructors.length, 0 = (constructors.get i).names.length := by decide +kernel

theorem terms_inside : ∀ p ∈ peano.terms, p.1 < constructors.length := by decide +kernel

theorem terms_onto : ∀ i : Fin constructors.length, (peano.termSignature i.val).isSome = true := by decide +kernel

theorem terms_listed : ∀ p ∈ peano.terms, ∀ h : p.1 < constructors.length,
    (declared no_parameters ⟨p.1, h⟩).result = sortOf p.2.resultSort ∧
      (declared no_parameters ⟨p.1, h⟩).arity =
        mapArities sortOf ((regularPositions p.2.arguments).map (argumentArity p.2.arguments)) := by decide +kernel

/-- **The operations of the page are the terms of the table**, with the same arguments and bound variables. -/
theorem listed : Listed sortNames peano.termSignature constructors id where
  plain := no_parameters
  inside known := terms_inside _ (lookup_mem known)
  apart _ _ same := same
  onto i := (Option.isSome_iff_exists.mp (terms_onto i)).elim fun d known => ⟨i.val, d, known, rfl⟩
  result known := (terms_listed _ (lookup_mem known) _).1
  arity known := (terms_listed _ (lookup_mem known) _).2

/-- **The table of `peano.mm0` on its page.** -/
def layout (σ : Parameter [] → Ty H V) : Layout peano.termSignature constructors V := Layout.ofList listed σ

/-- The names of the declarations of a specification: the sorts, the terms, the definitions and the axioms. -/
def names (declarations : List (String × Mettapedia.Languages.MM0.Kernel.Admission)) :
    List String × List String × List String × List String :=
  (declarations.filterMap fun p => match p.2 with | .sort .. => some p.1 | _ => none,
    declarations.filterMap fun p => match p.2 with | .term .. | .definition .. => some p.1 | _ => none,
    declarations.filterMap fun p => match p.2 with | .definition .. => some p.1 | _ => none,
    declarations.filterMap fun p => match p.2 with | .axiomDecl .. => some p.1 | _ => none)

/-- **The page has the names of `peano.mm0`, in the same order.** It writes sorts with a capital letter and `zero`
for `d0`, and adds `_def` to the name of a defined term. -/
theorem labels_eq :
    constructors.map (fun c => c.body.label) = (names declarations).2.1.map (fun x => if x = "d0" then "zero" else x) ∧
      rules.map (fun r => r.body.label) = "Conversion" ::
        ((names declarations).2.2.1.map (· ++ "_def") ++ (names declarations).2.2.2) := by
  constructor <;> kernel_reflexivity

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
