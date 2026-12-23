module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading
public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality
public import Mettapedia.Tools.KernelReflexivity

/-!
# Dedukti's page as Lean reads it

`DeduktiLogic.module` presents the logic of Dedukti, the λΠ-calculus modulo rewriting. Its core has the
expressions, built from the universes `Type` and `Kind`, products, abstractions and applications, the
judgment `t ∈ A`, the equation β and five inferences.

This file loads the page and writes its contents out in Lean. `language_eq` says that the loader reads these
operations and this judgment from the file. `inferences_read` lists the equation and the inferences with their
unknowns, premises and conclusions. Both are checked by the kernel, so a change on the page that alters its
meaning stops the proof here.

The page's example is loaded, too: `SimpleTypeTheory.module`, simple type theory as a signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax (SyntaxItem TypeDecl)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#module_file "../../../../../../../metta/gslt/module/DeduktiLogic.module"
#module_theory "../../../../../../../metta/gslt/module/DeduktiLogic.module" SimpleTypeTheory
end

/-! ## Sorts, operations and the judgment -/

/-- The page's two sorts. Neither has parameters. -/
def families : List ParametricDecode.Family := [⟨.plain "Expr", []⟩, ⟨.plain "Universe", []⟩]

abbrev H : Sorts := ParametricDecode.heads families

theorem expr_arity : H "Expr" = some 0 := by decide +kernel
theorem univ_arity : H "Universe" = some 0 := by decide +kernel

variable {U : Type}

/-- The expressions. -/
def expr : Ty H U := Ty.con "Expr" [] expr_arity
/-- The universes. -/
def univ : Ty H U := Ty.con "Universe" [] univ_arity

/-- The sort arguments of an operation without sort parameters, as the reader supplies them. -/
abbrev noSorts : Parameter [] → Ty H U :=
  fun x => ([] : List (Ty H U)).get ⟨[].idxOf x.val, List.idxOf_lt_length_of_mem x.property⟩

/-- `Type`, `Kind`, the universe `s` as an expression, `Πx:A. B`, `λx:A. t` and `f a`. -/
def constructors : List (Scheme H Constructor) :=
  [⟨[], by decide, ⟨"Type", [], univ, [.terminal "Type"]⟩⟩,
   ⟨[], by decide, ⟨"Kind", [], univ, [.terminal "Kind"]⟩⟩,
   ⟨[], by decide, ⟨"Sort", [⟨"s", [], univ⟩], expr, [.nonTerminal "s"]⟩⟩,
   ⟨[], by decide, ⟨"Pi", [⟨"A", [], expr⟩, ⟨"B", [(some "x", expr)], expr⟩], expr,
      [.terminal "!", .nonTerminal "A", .nonTerminal "B"]⟩⟩,
   ⟨[], by decide, ⟨"Lam", [⟨"A", [], expr⟩, ⟨"t", [(some "x", expr)], expr⟩], expr,
      [.terminal "\\", .nonTerminal "A", .nonTerminal "t"]⟩⟩,
   ⟨[], by decide, ⟨"App", [⟨"f", [], expr⟩, ⟨"a", [], expr⟩], expr, [.nonTerminal "f", .nonTerminal "a"]⟩⟩]

/-- `t ∈ A`. -/
def judgments : List (Scheme H ParametricDecode.Judgment) :=
  [⟨[], by decide, ⟨⟨"typed", [⟨s!"argument:{0}", [], expr⟩, ⟨s!"argument:{1}", [], expr⟩], []⟩, .ordinary⟩⟩]

/-- The operations of the page together with those of the framework. -/
abbrev Terms : Schemes H Constructor := CollectionSplices.extend (.ofList constructors)
/-- The judgments of the page together with those of the framework. -/
abbrev Judged : Schemes H Relation := ParametricSource.relationTable judgments

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- The terms of the page in the context `Γ`, over the unknowns or constants of `F`. -/
abbrev T (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) (a : Ty H U) :=
  Term (ParametricSource.ParameterTerms Terms F) Γ a

/-- The universe `Type`. -/
def type : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (0 : Fin 6), noSorts⟩, rfl⟩) .nil
/-- The universe `Kind`. -/
def kind : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (1 : Fin 6), noSorts⟩, rfl⟩) .nil
/-- A universe as an expression. -/
def sort (s : T F Γ univ) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (2 : Fin 6), noSorts⟩, rfl⟩) (.cons s .nil)
/-- `Πx:A. B`. -/
def Pi (A : T F Γ expr) (B : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 6), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons B .nil))
/-- `λx:A. t`. -/
def Lam (A : T F Γ expr) (t : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 6), noSorts⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons t .nil))
/-- `f a`. -/
def App (f a : T F Γ expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (5 : Fin 6), noSorts⟩, rfl⟩) (.cons f (.cons a .nil))

/-- The judgments of the page in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Terms Judged U) F Γ

/-- `t ∈ A`. -/
def typed (t A : T F Γ expr) : J F Γ := ⟨⟨.inl (0 : Fin 1), noSorts⟩, .cons t (.cons A .nil)⟩

/-! ## What the file contains -/

/-- The signature on the page, as the kernel reads it from the file. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] DeduktiLogic.module).toOption.get (by decide +kernel)).declarations

theorem families_eq : page.families = families := by kernel_reflexivity

/-- The equation and the inferences as they are written on the page. -/
def rules : List (Scheme H ParametricDecode.Rule) :=
  (families_eq ▸ page.signature : ParametricDecode.Declarations (ParametricDecode.heads families)).rules

/-- The operations, the judgment and the inferences of the page. -/
def signature : ParametricDecode.Declarations H := ⟨constructors, judgments, rules⟩

theorem page_read :
    ParametricDeclarations.readNamed [] DeduktiLogic.module = .ok ⟨["LambdaPi"], ⟨families, signature⟩⟩ := by
  kernel_reflexivity

/-- **What the loader reads from the file**: these sorts, operations, judgment and inferences. -/
theorem language_eq : DeduktiLogic.language = .ok ⟨families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

/-! ## Its equation and inferences -/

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

/-- The equation and the five inferences, in the order in which the page is read. -/
def inferences : List (Reading signature) :=
  [beta, «universe», product, abstraction, application, conversion]

/-- **They are the ones on the page.** -/
theorem inferences_read : FamilyFormation.readings signature = .ok inferences := by kernel_reflexivity

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
