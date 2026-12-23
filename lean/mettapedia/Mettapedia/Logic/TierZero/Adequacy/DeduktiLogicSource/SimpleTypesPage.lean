module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Page

/-!
# The page's example as Lean reads it: simple type theory

`SimpleTypeTheory` in `DeduktiLogic.module` is the λΠ-calculus of the page with nine constants, their types and
four equations. A constant is an operation without arguments, and its type is an inference without premises.

This file writes the contents of the example out in Lean. `language_eq` says that the loader reads these operations
and the judgment of the core from the file. `inferences_read` lists the equations and the inferences: those of the
core, `Prf (p ⇒ q)`, `Prf (∀ a p)`, `El o` and `El (a → b)` with their values, and the nine types. Both are checked
by the kernel, so a change on the page that alters its meaning stops the proof here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax (SyntaxItem TypeDecl)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

variable {U : Type}

/-! ## Operations -/

/-- The operations of the core, and the constants `Prop`, `Prf`, `imp`, `all`, `Set`, `El`, `i`, `o` and `arr`. -/
def constructors : List (Scheme H Constructor) :=
  [⟨[], by decide, ⟨"Type", [], univ, [.terminal "Type"]⟩⟩,
   ⟨[], by decide, ⟨"Kind", [], univ, [.terminal "Kind"]⟩⟩,
   ⟨[], by decide, ⟨"Sort", [⟨"s", [], univ⟩], expr, [.nonTerminal "s"]⟩⟩,
   ⟨[], by decide, ⟨"Pi", [⟨"A", [], expr⟩, ⟨"B", [(some "x", expr)], expr⟩], expr,
      [.terminal "!", .nonTerminal "A", .nonTerminal "B"]⟩⟩,
   ⟨[], by decide, ⟨"Lam", [⟨"A", [], expr⟩, ⟨"t", [(some "x", expr)], expr⟩], expr,
      [.terminal "\\", .nonTerminal "A", .nonTerminal "t"]⟩⟩,
   ⟨[], by decide, ⟨"App", [⟨"f", [], expr⟩, ⟨"a", [], expr⟩], expr, [.nonTerminal "f", .nonTerminal "a"]⟩⟩,
   ⟨[], by decide, ⟨"Prop", [], expr, [.terminal "Prop"]⟩⟩,
   ⟨[], by decide, ⟨"Prf", [], expr, [.terminal "Prf"]⟩⟩,
   ⟨[], by decide, ⟨"imp", [], expr, [.terminal "imp"]⟩⟩,
   ⟨[], by decide, ⟨"all", [], expr, [.terminal "all"]⟩⟩,
   ⟨[], by decide, ⟨"Set", [], expr, [.terminal "Set"]⟩⟩,
   ⟨[], by decide, ⟨"El", [], expr, [.terminal "El"]⟩⟩,
   ⟨[], by decide, ⟨"i", [], expr, [.terminal "i"]⟩⟩,
   ⟨[], by decide, ⟨"o", [], expr, [.terminal "o"]⟩⟩,
   ⟨[], by decide, ⟨"arr", [], expr, [.terminal "arr"]⟩⟩]

/-- The operations of the example together with those of the framework. -/
abbrev Terms : Schemes H Constructor := CollectionSplices.extend (.ofList constructors)

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- The terms of the example in the context `Γ`, over the unknowns or names of `F`. -/
abbrev T (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) (a : Ty H U) :=
  Term (ParametricSource.ParameterTerms Terms F) Γ a

/-- The universe `Type`. -/
def type : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (0 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- The universe `Kind`. -/
def kind : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (1 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- A universe as an expression. -/
def sort (s : T F Γ univ) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (2 : Fin 15), noSorts⟩, rfl⟩) (.cons s .nil)
/-- `Πx:A. B`. -/
def Pi (A : T F Γ expr) (B : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 15), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons B .nil))
/-- `λx:A. t`. -/
def Lam (A : T F Γ expr) (t : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 15), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons t .nil))
/-- `f a`. -/
def App (f a : T F Γ expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (5 : Fin 15), noSorts⟩, rfl⟩) (.cons f (.cons a .nil))
/-- `Prop`, the type of the propositions. -/
def prop : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (6 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- `Prf`: a proposition to the type of its proofs. -/
def prf : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (7 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- `imp`, the implication. -/
def imp : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (8 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- `all`, the universal quantification. -/
def all : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (9 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- `Set`, the type of the simple types. -/
def set : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (10 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- `El`: a simple type to the type of its terms. -/
def el : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (11 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- `i`, the simple type of the individuals. -/
def i : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (12 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- `o`, the simple type of the propositions. -/
def o : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (13 : Fin 15), noSorts⟩, rfl⟩) .nil
/-- `arr`, the simple types of functions. -/
def arr : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (14 : Fin 15), noSorts⟩, rfl⟩) .nil

/-- The judgments of the example in the context `Γ`. The judgment is the one of the core. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Terms Judged U) F Γ

/-- `t ∈ A`. -/
def typed (t A : T F Γ expr) : J F Γ := ⟨⟨.inl (0 : Fin 1), noSorts⟩, .cons t (.cons A .nil)⟩

/-! ## What the file contains -/

/-- The signature of the example, as the kernel reads it from the file. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] SimpleTypeTheory.module).toOption.get (by decide +kernel)).declarations

theorem families_eq : page.families = families := by kernel_reflexivity

/-- The equations and the inferences as they are written on the page. -/
def rules : List (Scheme H ParametricDecode.Rule) :=
  (families_eq ▸ page.signature : ParametricDecode.Declarations (ParametricDecode.heads families)).rules

/-- The operations, the judgment and the inferences of the example. -/
def signature : ParametricDecode.Declarations H := ⟨constructors, judgments, rules⟩

theorem page_read :
    ParametricDeclarations.readNamed [] SimpleTypeTheory.module =
      .ok ⟨["SimpleTypeTheory"], ⟨families, signature⟩⟩ := by
  kernel_reflexivity

/-- **What the loader reads from the file**: these operations, and the sorts and the judgment of the core. -/
theorem language_eq : SimpleTypeTheory.language = .ok ⟨families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

/-! ## Its equations and inferences -/

open FamilyFormation (Reading)
open ParametricSource (frame)

/-- The scope of an inference: its unknowns, and how many arguments each written use has. -/
def scope (unknowns : List (String × Ty H (Parameter []))) (uses : List (String × Nat)) :
    ParametricSource.Environment signature (Parameter []) :=
  ⟨unknowns, uses, unknowns.map fun p => (p.1, ⟨[], [], List.suffix_rfl⟩)⟩

/-- A premise, below binders and with hypotheses of its own. -/
def premise {F : Frame (Constructor.signature Terms U)} (binders : List (Ty H U))
    (hypotheses : List (J F (binders ++ []))) (judgment : J F (binders ++ [])) :
    ParametricSource.Condition Terms Judged F [] :=
  .claim ⟨binders, hypotheses, judgment⟩

/-- `l == r` as the reader writes it, with the sorts of its two ends. -/
def written {a : Ty H U} (l r : T F Γ a) : J F Γ :=
  ⟨⟨.inr (.holds .equation), fun x => if x.val = "A" then a else a⟩, .cons l (.cons r .nil)⟩

/-! ### Those of the core -/

/-- `(λx:A. t[x]) a == t[a]`. -/
def beta : Reading signature :=
  let E := scope [("A", expr), ("t", .arrow expr expr), ("a", expr)] [("t", 1), ("t", 1)]
  let A : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let t {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (1 : Fin 3))) (.cons x .nil)
  let a : T (frame E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([], written (App (Lam A (t (.var .zero))) a) (t a))

/-- `Type ∈ Kind`. -/
def «universe» : Reading signature :=
  .mk [] (scope [] []) ([], typed (sort type) (sort kind))

/-- `A ∈ Type`, and `B[x] ∈ s` for a new `x ∈ A`, give `Πx:A. B[x] ∈ s`. -/
def product : Reading signature :=
  let E := scope [("A", expr), ("B", .arrow expr expr), ("s", univ)]
    [("B", 1), ("B", 1), ("A", 0), ("B", 0), ("s", 0)]
  let A {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let B {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (1 : Fin 3))) (.cons x .nil)
  let s {Γ} : T (frame E) Γ univ := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] [] (typed A (sort type)),
      premise [expr] [typed (.var .zero) A] (typed (B (.var .zero)) (sort s))],
    typed (Pi A (B (.var .zero))) (sort s))

/-- `A ∈ Type`, and `B[x] ∈ s` and `t[x] ∈ B[x]` for a new `x ∈ A`, give `λx:A. t[x] ∈ Πx:A. B[x]`. -/
def abstraction : Reading signature :=
  let E := scope [("A", expr), ("t", .arrow expr expr), ("B", .arrow expr expr), ("s", univ)]
    [("B", 1), ("t", 1), ("B", 1), ("t", 1), ("B", 1), ("A", 0), ("t", 0), ("B", 0), ("s", 0)]
  let A {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let t {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (1 : Fin 4))) (.cons x .nil)
  let B {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (2 : Fin 4))) (.cons x .nil)
  let s {Γ} : T (frame E) Γ univ := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] [] (typed A (sort type)),
      premise [expr] [typed (.var .zero) A] (typed (B (.var .zero)) (sort s)),
      premise [expr] [typed (.var .zero) A] (typed (t (.var .zero)) (B (.var .zero)))],
    typed (Lam A (t (.var .zero))) (Pi A (B (.var .zero))))

/-- `f ∈ Πx:A. B[x]` and `a ∈ A` give `f a ∈ B[a]`. -/
def application : Reading signature :=
  let E := scope [("f", expr), ("a", expr), ("A", expr), ("B", .arrow expr expr)]
    [("B", 1), ("B", 1), ("f", 0), ("a", 0), ("A", 0), ("B", 0)]
  let f : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let a : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let A : T (frame E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let B {Γ} (x : T (frame E) Γ expr) : T (frame E) Γ expr := .op (.inr (.mk (3 : Fin 4))) (.cons x .nil)
  .mk [] E ([premise [] [] (typed f (Pi A (B (.var .zero)))), premise [] [] (typed a A)],
    typed (App f a) (B a))

/-- `t ∈ A`, `A == B` and `B ∈ s` give `t ∈ B`. -/
def conversion : Reading signature :=
  let E := scope [("t", expr), ("A", expr), ("B", expr), ("s", univ)]
    [("t", 0), ("A", 0), ("B", 0), ("s", 0)]
  let t : T (frame E) [] expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let A : T (frame E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let B : T (frame E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let s : T (frame E) [] univ := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] [] (typed t A), premise [] [] (written A B), premise [] [] (typed B (sort s))],
    typed t B)

/-! ### The four equations -/

/-- `Prf (p ⇒ q) == Prf p → Prf q`. -/
def prfImp : Reading signature :=
  let E := scope [("p", expr), ("q", expr)] []
  let p {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let q {Γ} : T (frame E) Γ expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([], written (App prf (App (App imp p) q)) (Pi (App prf p) (App prf q)))

/-- `Prf (∀ a p) == Πx:El a. Prf (p x)`. -/
def prfAll : Reading signature :=
  let E := scope [("a", expr), ("p", expr)] []
  let a {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let p {Γ} : T (frame E) Γ expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([], written (App prf (App (App all a) p)) (Pi (App el a) (App prf (App p (.var .zero)))))

/-- `El o == Prop`. -/
def elO : Reading signature :=
  .mk [] (scope [] []) ([], written (App el o) prop)

/-- `El (a → b) == El a → El b`. -/
def elArr : Reading signature :=
  let E := scope [("a", expr), ("b", expr)] []
  let a {Γ} : T (frame E) Γ expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let b {Γ} : T (frame E) Γ expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([], written (App el (App (App arr a) b)) (Pi (App el a) (App el b)))

/-! ### The types of the nine constants -/

/-- `Prop ∈ Type`. -/
def propType : Reading signature := .mk [] (scope [] []) ([], typed prop (sort type))
/-- `Prf ∈ Prop → Type`. -/
def prfType : Reading signature := .mk [] (scope [] []) ([], typed prf (Pi prop (sort type)))
/-- `imp ∈ Prop → Prop → Prop`. -/
def impType : Reading signature := .mk [] (scope [] []) ([], typed imp (Pi prop (Pi prop prop)))
/-- `all ∈ Πa:Set. (El a → Prop) → Prop`. -/
def allType : Reading signature :=
  .mk [] (scope [] []) ([], typed all (Pi set (Pi (Pi (App el (.var .zero)) prop) prop)))
/-- `Set ∈ Type`. -/
def setType : Reading signature := .mk [] (scope [] []) ([], typed set (sort type))
/-- `El ∈ Set → Type`. -/
def elType : Reading signature := .mk [] (scope [] []) ([], typed el (Pi set (sort type)))
/-- `i ∈ Set`. -/
def iType : Reading signature := .mk [] (scope [] []) ([], typed i set)
/-- `o ∈ Set`. -/
def oType : Reading signature := .mk [] (scope [] []) ([], typed o set)
/-- `arr ∈ Set → Set → Set`. -/
def arrType : Reading signature := .mk [] (scope [] []) ([], typed arr (Pi set (Pi set set)))

/-- The equations and the inferences, in the order in which the page is read. -/
def inferences : List (Reading signature) :=
  [beta, «universe», product, abstraction, application, conversion, prfImp, prfAll, elO, elArr,
    propType, prfType, impType, allType, setType, elType, iType, oType, arrType]

/-- **They are the ones on the page.** -/
theorem inferences_read : FamilyFormation.readings signature = .ok inferences := by kernel_reflexivity

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
