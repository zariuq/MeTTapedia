module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPages
public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality

/-!
# Lean's core page, written out

`LeanLogic.module` writes the core of Lean's logic as the theory `Lean()`. `LeanPages` computes its typed declarations
from the file. Here they are written out: the operations for levels, names and expressions, the three judgments, and
every inference with its unknowns, premises and conclusion. `signature_eq` and `inferences_read` say that they are the
ones in the file. The kernel checks both, so a change on the page that alters its meaning stops the proof here.

The page has the sorts `Text = String` and `Index = Int`. It declares no operation for a text or a number. They are
names of the frame, over which the expressions of a page are formed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

/-! ## Sorts -/

/-- The sort formers of the page. None has parameters. -/
abbrev H : Sorts := Lean.H

theorem expr_arity : H "Expr" = some 0 := by decide +kernel
theorem level_arity : H "Level" = some 0 := by decide +kernel
theorem name_arity : H "Name" = some 0 := by decide +kernel
theorem text_arity : H "Text" = some 0 := by decide +kernel
theorem index_arity : H "Index" = some 0 := by decide +kernel

variable {U : Type}

/-- Terms, types and proofs. -/
def expr : Ty H U := Ty.con "Expr" [] expr_arity
/-- Universe levels. -/
def level : Ty H U := Ty.con "Level" [] level_arity
/-- Names of constants. -/
def name : Ty H U := Ty.con "Name" [] name_arity
/-- The texts in a name. -/
def text : Ty H U := Ty.con "Text" [] text_arity
/-- The numbers in a name, and the positions of level parameters. -/
def index : Ty H U := Ty.con "Index" [] index_arity
/-- Lists of levels. -/
def levels : Ty H U := .collection .vec level

/-! ## Operations and judgments -/

/-- An operation without sort parameters, written with its label in front. -/
def operation (label : String) (fields : List (Mettapedia.GSLT.LanguageDef.Parametric.Field (Ty H (Parameter []))))
    (result : Ty H (Parameter [])) : Scheme H Constructor :=
  ⟨[], by decide, ⟨label, fields, result, .terminal label :: fields.map fun p => .nonTerminal p.name⟩⟩

/-- The operations of the page: five for levels, three for names and five for expressions. -/
def constructors : List (Scheme H Constructor) :=
  [operation "lean:zero" [] level,
   operation "lean:succ" [⟨"l", [], level⟩] level,
   operation "lean:max" [⟨"l", [], level⟩, ⟨"m", [], level⟩] level,
   operation "lean:imax" [⟨"l", [], level⟩, ⟨"m", [], level⟩] level,
   operation "lean:param" [⟨"i", [], index⟩] level,
   operation "lean:anonymous" [] name,
   operation "lean:str" [⟨"p", [], name⟩, ⟨"s", [], text⟩] name,
   operation "lean:num" [⟨"p", [], name⟩, ⟨"k", [], index⟩] name,
   operation "lean:sort" [⟨"l", [], level⟩] expr,
   operation "lean:const" [⟨"c", [], name⟩, ⟨"ls", [], levels⟩] expr,
   operation "lean:app" [⟨"f", [], expr⟩, ⟨"a", [], expr⟩] expr,
   operation "lean:lam" [⟨"A", [], expr⟩, ⟨"b", [(some "x", expr)], expr⟩] expr,
   operation "lean:pi" [⟨"A", [], expr⟩, ⟨"b", [(some "x", expr)], expr⟩] expr]

/-- `e ≡ f : T`, `x ∈ T` and `l ≈ m`. -/
def judgments : List (Scheme H ParametricDecode.Judgment) :=
  [⟨[], by decide, ⟨⟨"eq", [⟨s!"argument:{0}", [], expr⟩, ⟨s!"argument:{1}", [], expr⟩,
      ⟨s!"argument:{2}", [], expr⟩], []⟩, .ordinary⟩⟩,
   ⟨[], by decide, ⟨⟨"lookup", [⟨s!"argument:{0}", [], expr⟩, ⟨s!"argument:{1}", [], expr⟩], []⟩, .ordinary⟩⟩,
   ⟨[], by decide, ⟨⟨"level", [⟨s!"argument:{0}", [], level⟩, ⟨s!"argument:{1}", [], level⟩], []⟩, .ordinary⟩⟩]

/-- The operations, the judgments and the inferences of the page. -/
def signature : ParametricDecode.Declarations H := ⟨constructors, judgments, Lean.signature.rules⟩

/-- **They are the ones that are read from the file.** -/
theorem signature_eq : Lean.signature = signature := by kernel_reflexivity

/-- The operations of the page together with those of the framework. -/
abbrev Terms : Schemes H Constructor := CollectionSplices.extend (.ofList constructors)
/-- The judgments of the page together with those of the framework. -/
abbrev Judged : Schemes H Relation := ParametricSource.relationTable judgments

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- The expressions of the page in the context `Γ`, over the unknowns or names of `F`. -/
abbrev T (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) (a : Ty H U) :=
  Term (ParametricSource.ParameterTerms Terms F) Γ a

/-- The sort arguments of an operation without sort parameters, as the reader supplies them. -/
abbrev noSorts : Parameter [] → Ty H U :=
  fun x => ([] : List (Ty H U)).get ⟨[].idxOf x.val, List.idxOf_lt_length_of_mem x.property⟩

/-- The level `0`. -/
def levelZero : T F Γ level := .op (.inl ⟨.declared ⟨.inl (0 : Fin 13), noSorts⟩, rfl⟩) .nil
/-- The level `l + 1`. -/
def levelSucc (l : T F Γ level) : T F Γ level := .op (.inl ⟨.declared ⟨.inl (1 : Fin 13), noSorts⟩, rfl⟩) (.cons l .nil)
/-- The larger of two levels. -/
def levelMax (l m : T F Γ level) : T F Γ level :=
  .op (.inl ⟨.declared ⟨.inl (2 : Fin 13), noSorts⟩, rfl⟩) (.cons l (.cons m .nil))
/-- The level `0` if `m` is `0`, and otherwise the larger of the two. -/
def levelIMax (l m : T F Γ level) : T F Γ level :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 13), noSorts⟩, rfl⟩) (.cons l (.cons m .nil))
/-- A level parameter, by its position. -/
def levelParam (i : T F Γ index) : T F Γ level :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 13), noSorts⟩, rfl⟩) (.cons i .nil)
/-- The empty name. -/
def nameAnonymous : T F Γ name := .op (.inl ⟨.declared ⟨.inl (5 : Fin 13), noSorts⟩, rfl⟩) .nil
/-- The name `p.s`, for a text `s`. -/
def nameStr (p : T F Γ name) (s : T F Γ text) : T F Γ name :=
  .op (.inl ⟨.declared ⟨.inl (6 : Fin 13), noSorts⟩, rfl⟩) (.cons p (.cons s .nil))
/-- The name `p.k`, for a number `k`. -/
def nameNum (p : T F Γ name) (k : T F Γ index) : T F Γ name :=
  .op (.inl ⟨.declared ⟨.inl (7 : Fin 13), noSorts⟩, rfl⟩) (.cons p (.cons k .nil))
/-- The universe `Sort l`. -/
def sort (l : T F Γ level) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (8 : Fin 13), noSorts⟩, rfl⟩) (.cons l .nil)
/-- The constant `c` at the levels `ls`. -/
def const (c : T F Γ name) (ls : T F Γ levels) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (9 : Fin 13), noSorts⟩, rfl⟩) (.cons c (.cons ls .nil))
/-- `f a`. -/
def app (f a : T F Γ expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (10 : Fin 13), noSorts⟩, rfl⟩) (.cons f (.cons a .nil))
/-- `λ x : A, b`. -/
def lam (A : T F Γ expr) (b : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (11 : Fin 13), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons b .nil))
/-- `Π x : A, B`. -/
def pi (A : T F Γ expr) (B : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (12 : Fin 13), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons B .nil))

/-- The arguments `f x₁, …, f xₙ`, for the members of a list. -/
def members {X : Type} (f : X → T F Γ level) : (xs : List X) →
    Args (ParametricSource.ParameterTerms Terms F) (List.replicate xs.length ([], level)) Γ
  | [] => .nil
  | x :: xs => .cons (bs := []) (f x) (members f xs)

/-- The list `[f x₁, …, f xₙ]` of levels. -/
def levelList {X : Type} (f : X → T F Γ level) (xs : List X) : T F Γ levels :=
  .op (.inl ⟨.collection .vec level xs.length, rfl⟩) (members f xs)

/-- The judgments of the page in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Terms Judged U) F Γ

/-- `e ≡ f : A`. -/
def equal (e f A : T F Γ expr) : J F Γ := ⟨⟨.inl (0 : Fin 3), noSorts⟩, .cons e (.cons f (.cons A .nil))⟩
/-- `x ∈ A`. -/
def lookup (x A : T F Γ expr) : J F Γ := ⟨⟨.inl (1 : Fin 3), noSorts⟩, .cons x (.cons A .nil)⟩
/-- `l ≈ m`. -/
def sameLevel (l m : T F Γ level) : J F Γ := ⟨⟨.inl (2 : Fin 3), noSorts⟩, .cons l (.cons m .nil)⟩

/-! ## The inferences -/

open FamilyFormation (Reading)
open ParametricSource (frame)

/-- The scope of an inference: its unknowns, how many arguments each written use of an unknown with arguments has, and
the unknowns that are only written below one binder, at its variable. -/
def scope (unknowns : List (String × Ty H (Parameter []))) (uses : List (String × Nat)) (inside : List String) :
    ParametricSource.Environment signature (Parameter []) :=
  ⟨unknowns, uses ++ unknowns.map fun p => (p.1, 0),
    unknowns.map fun p => (p.1, if p.1 ∈ inside then ⟨[expr], [expr], List.suffix_rfl⟩ else ⟨[], [], List.suffix_rfl⟩)⟩

/-- A premise, below binders and with hypotheses of its own. -/
def premise {F : Frame (Constructor.signature Terms U)} (binders : List (Ty H U))
    (hypotheses : List (J F (binders ++ []))) (judgment : J F (binders ++ [])) :
    ParametricSource.Condition Terms Judged F [] :=
  .claim ⟨binders, hypotheses, judgment⟩

/-- `x ∈ A` gives `x ≡ x : A`. -/
def «variable» : Reading signature :=
  let E := scope [("x", expr), ("T", expr)] [] []
  let x : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let A : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] [] (lookup x A)], equal x x A)

/-- `a ≡ b : A` gives `b ≡ a : A`. -/
def symmetry : Reading signature :=
  let E := scope [("a", expr), ("b", expr), ("T", expr)] [] []
  let a : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let b : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let A : T (frame E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] [] (equal a b A)], equal b a A)

/-- `a ≡ b : A` and `b ≡ c : A` give `a ≡ c : A`. -/
def transitivity : Reading signature :=
  let E := scope [("a", expr), ("b", expr), ("c", expr), ("T", expr)] [] []
  let a : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let b : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let c : T (frame E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let A : T (frame E) [] expr := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] [] (equal a b A), premise [] [] (equal b c A)], equal a c A)

/-- `l ≈ m` gives `Sort l ≡ Sort m : Sort (l + 1)`. -/
def universes : Reading signature :=
  let E := scope [("l", level), ("m", level)] [] []
  let l : T (frame E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let m : T (frame E) [] level := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] [] (sameLevel l m)], equal (sort l) (sort m) (sort (levelSucc l)))

/-- `f ≡ g : Π x : A, B[x]` and `a ≡ c : A` give `f a ≡ g c : B[a]`. -/
def application : Reading signature :=
  let E := scope [("f", expr), ("g", expr), ("a", expr), ("c", expr), ("A", expr), ("B", .arrow expr expr)]
    [("B", 1), ("B", 1)] []
  let f : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let g : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 6))) .nil
  let a : T (frame E) [] expr := .op (.inr (.mk (2 : Fin 6))) .nil
  let c : T (frame E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let A : T (frame E) [] expr := .op (.inr (.mk (4 : Fin 6))) .nil
  let B {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (5 : Fin 6))) (.cons x .nil)
  .mk [] E ([premise [] [] (equal f g (pi A (B (.var .zero)))), premise [] [] (equal a c A)],
    equal (app f a) (app g c) (B a))

/-- `A ≡ C : Sort u`, and `b[x] ≡ d[x] : B[x]` for a new `x ∈ A`, give
`(λ x : A, b[x]) ≡ (λ x : C, d[x]) : Π x : A, B[x]`. -/
def abstraction : Reading signature :=
  let E := scope [("A", expr), ("C", expr), ("u", level), ("b", .arrow expr expr), ("d", .arrow expr expr),
    ("B", .arrow expr expr)] [("b", 1), ("d", 1), ("B", 1), ("b", 1), ("d", 1), ("B", 1)] []
  let A {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let C : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 6))) .nil
  let u : T (frame E) [] level := .op (.inr (.mk (2 : Fin 6))) .nil
  let b {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (3 : Fin 6))) (.cons x .nil)
  let d {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (4 : Fin 6))) (.cons x .nil)
  let B {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (5 : Fin 6))) (.cons x .nil)
  .mk [] E ([premise [] [] (equal A C (sort u)),
      premise [expr] [lookup (.var .zero) A] (equal (b (.var .zero)) (d (.var .zero)) (B (.var .zero)))],
    equal (lam A (b (.var .zero))) (lam C (d (.var .zero))) (pi A (B (.var .zero))))

/-- `A ≡ C : Sort u`, and `b[x] ≡ d[x] : Sort v` for a new `x ∈ A`, give
`(Π x : A, b[x]) ≡ (Π x : C, d[x]) : Sort (imax u v)`. -/
def product : Reading signature :=
  let E := scope [("A", expr), ("C", expr), ("u", level), ("v", level), ("b", .arrow expr expr),
    ("d", .arrow expr expr)] [("b", 1), ("d", 1), ("b", 1), ("d", 1)] []
  let A {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let C : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 6))) .nil
  let u : T (frame E) [] level := .op (.inr (.mk (2 : Fin 6))) .nil
  let v {Γ} : T (frame E) Γ level := .op (.inr (.mk (3 : Fin 6))) .nil
  let b {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (4 : Fin 6))) (.cons x .nil)
  let d {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (5 : Fin 6))) (.cons x .nil)
  .mk [] E ([premise [] [] (equal A C (sort u)),
      premise [expr] [lookup (.var .zero) A] (equal (b (.var .zero)) (d (.var .zero)) (sort v))],
    equal (pi A (b (.var .zero))) (pi C (d (.var .zero))) (sort (levelIMax u v)))

/-- `A ≡ B : Sort u` and `e ≡ f : A` give `e ≡ f : B`. -/
def conversion : Reading signature :=
  let E := scope [("A", expr), ("B", expr), ("u", level), ("e", expr), ("f", expr)] [] []
  let A : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 5))) .nil
  let B : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let u : T (frame E) [] level := .op (.inr (.mk (2 : Fin 5))) .nil
  let e : T (frame E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let f : T (frame E) [] expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] [] (equal A B (sort u)), premise [] [] (equal e f A)], equal e f B)

/-- `e[x] ≡ e[x] : B[x]` for a new `x ∈ A`, and `a ≡ a : A`, give `(λ x : A, e[x]) a ≡ e[a] : B[a]`. -/
def beta : Reading signature :=
  let E := scope [("A", expr), ("e", .arrow expr expr), ("B", .arrow expr expr), ("a", expr)]
    [("e", 1), ("e", 1), ("B", 1), ("e", 1), ("e", 1), ("B", 1)] []
  let A {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let e {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (1 : Fin 4))) (.cons x .nil)
  let B {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (2 : Fin 4))) (.cons x .nil)
  let a : T (frame E) [] expr := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [expr] [lookup (.var .zero) A] (equal (e (.var .zero)) (e (.var .zero)) (B (.var .zero))),
      premise [] [] (equal a a A)],
    equal (app (lam A (e (.var .zero))) a) (e a) (B a))

/-- `e ≡ e : Π x : A, B[x]` gives `(λ x : A, e x) ≡ e : Π x : A, B[x]`. -/
def eta : Reading signature :=
  let E := scope [("e", expr), ("A", expr), ("B", .arrow expr expr)] [("B", 1), ("B", 1)] ["B"]
  let e {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let A : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let B {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (2 : Fin 3))) (.cons x .nil)
  .mk [] E ([premise [] [] (equal e e (pi A (B (.var .zero))))],
    equal (lam A (app e (.var .zero))) e (pi A (B (.var .zero))))

/-- `p ≡ p : Sort 0`, `h ≡ h : p` and `k ≡ k : p` give `h ≡ k : p`. -/
def irrelevance : Reading signature :=
  let E := scope [("p", expr), ("h", expr), ("k", expr)] [] []
  let p : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let h : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let k : T (frame E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] [] (equal p p (sort levelZero)), premise [] [] (equal h h p), premise [] [] (equal k k p)],
    equal h k p)

/-- The eleven inferences, in the order of the page. -/
def inferences : List (Reading signature) :=
  [«variable», symmetry, transitivity, universes, application, abstraction, product, conversion, beta, eta, irrelevance]

/-- **They are the ones on the page.** -/
theorem inferences_read : FamilyFormation.readings signature = .ok inferences := by kernel_reflexivity

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core
