module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings
public import Mettapedia.Tools.KernelReflexivity

/-!
# HOL Light's core, and theories that extend it

`HOLLogic.module` builds HOL Light in steps. Its core has the sorts `Bool` and `Fun(A,B)`, the constant
`(=)`, application and abstraction, the judgments `⊢ p` and `s ≡ t`, and ten inferences. Further theories
keep all this and add types, operations and inferences of their own.

An `Extension` is a theory of this form. The core's operations, judgments and inferences are written here
for every extension, so what is proved about them holds in each theory of the page.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax (SyntaxItem TypeDecl)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

/-! ## Sorts, operations and judgments -/

/-- A theory over HOL Light's core. Its sort formers include `Bool` and `Fun(A,B)`, and its operations
are the core's followed by its own. -/
structure Extension where
  H : Sorts
  bool_arity : H "Bool" = some 0
  fn_arity : H "Fun" = some 2
  operations : List (Scheme H Constructor)
  rules : List (Scheme H ParametricDecode.Rule)

variable {E : Extension} {U : Type}

/-- The propositions. -/
def bool : Ty E.H U := Ty.con "Bool" [] E.bool_arity
/-- The functions from `a` to `b`. -/
def fn (a b : Ty E.H U) : Ty E.H U := Ty.con "Fun" [a, b] E.fn_arity

/-- The value of the sort parameters `names` at the list `ts`. -/
abbrev sortsAt (names : List String) (ts : List (Ty E.H U)) (h : ts.length = names.length) :
    Parameter names → Ty E.H U :=
  fun x => ts.get ⟨names.idxOf x.val, h.symm ▸ List.idxOf_lt_length_of_mem x.property⟩

abbrev A₁ : Parameter ["A"] := ⟨"A", by decide⟩
abbrev A₂ : Parameter ["A","B"] := ⟨"A", by decide⟩
abbrev B₂ : Parameter ["A","B"] := ⟨"B", by decide⟩

example (a b : Ty E.H U) : sortsAt ["A","B"] [a,b] rfl A₂ = a := rfl
example (a b : Ty E.H U) : sortsAt ["A","B"] [a,b] rfl B₂ = b := rfl
example (a b : Ty E.H U) : (fn (.param A₂) (.param B₂)).subst (sortsAt ["A","B"] [a,b] rfl) = fn a b := rfl

/-- `(=)`, `f x` and `λx. t`, and the further operations. -/
def constructors (E : Extension) : List (Scheme E.H Constructor) :=
  ⟨["A"], by decide, ⟨"Equal", [], fn (.param A₁) (fn (.param A₁) bool), [.terminal "(=)"]⟩⟩ ::
  ⟨["A","B"], by decide, ⟨"Comb", [⟨"f", [], fn (.param A₂) (.param B₂)⟩, ⟨"x", [], .param A₂⟩],
      .param B₂, [.nonTerminal "f", .nonTerminal "x"]⟩⟩ ::
  ⟨["A","B"], by decide, ⟨"Abs", [⟨"t", [(some "x", .param A₂)], .param B₂⟩],
      fn (.param A₂) (.param B₂), [.terminal "\\", .nonTerminal "t"]⟩⟩ ::
  E.operations

/-- `⊢ p` and `s ≡ t`. -/
def judgments (E : Extension) : List (Scheme E.H ParametricDecode.Judgment) :=
  [⟨[], by decide, ⟨⟨"theorem", [⟨s!"argument:{0}", [], bool⟩], []⟩, .ordinary⟩⟩,
   ⟨["A"], by decide, ⟨⟨"equal", [⟨s!"argument:{0}", [], .param A₁⟩, ⟨s!"argument:{1}", [], .param A₁⟩], []⟩,
      .ordinary⟩⟩]

/-- The operations of the page together with those of the framework. -/
abbrev Terms (E : Extension) : Schemes E.H Constructor := CollectionSplices.extend (.ofList (constructors E))
/-- The judgments of the page together with those of the framework. -/
abbrev Judged (E : Extension) : Schemes E.H Relation := ParametricSource.relationTable (judgments E)

variable {F : Frame (Constructor.signature (Terms E) U)} {Γ : List (Ty E.H U)}

/-- The terms of the page in the context `Γ`, over the unknowns or constants of `F`. -/
abbrev T (F : Frame (Constructor.signature (Terms E) U)) (Γ : List (Ty E.H U)) (a : Ty E.H U) :=
  Term (ParametricSource.ParameterTerms (Terms E) F) Γ a

/-- The constant `(=)` at a sort. -/
def Equal (a : Ty E.H U) : T F Γ (fn a (fn a bool)) :=
  .op (.inl ⟨.declared ⟨.inl ⟨0, Nat.succ_pos _⟩, sortsAt ["A"] [a] rfl⟩, rfl⟩) .nil

/-- `f x`. -/
def Comb {a b : Ty E.H U} (f : T F Γ (fn a b)) (x : T F Γ a) : T F Γ b :=
  .op (.inl ⟨.declared ⟨.inl ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, sortsAt ["A","B"] [a,b] rfl⟩, rfl⟩) (.cons f (.cons x .nil))

/-- `λx. t`. -/
def Abs {a b : Ty E.H U} (t : T F (a :: Γ) b) : T F Γ (fn a b) :=
  .op (.inl ⟨.declared ⟨.inl ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩, sortsAt ["A","B"] [a,b] rfl⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms (Terms E) F) [([a], b)] Γ from .cons t .nil)

/-- The judgments of the page in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature (Terms E) U)) (Γ : List (Ty E.H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities (Terms E) (Judged E) U) F Γ

/-- `⊢ p`. -/
def «theorem» (p : T F Γ bool) : J F Γ :=
  ⟨⟨.inl (0 : Fin 2), sortsAt [] [] rfl⟩, .cons p .nil⟩

/-- `s ≡ t`. -/
def equal {a : Ty E.H U} (s t : T F Γ a) : J F Γ :=
  ⟨⟨.inl (1 : Fin 2), sortsAt ["A"] [a] rfl⟩, .cons s (.cons t .nil)⟩

/-- The operations, judgments and inferences of a theory. -/
def signature (E : Extension) : ParametricDecode.Declarations E.H := ⟨constructors E, judgments E, E.rules⟩

/-! ## The ten inferences -/

/-- The scope of an inference: its unknowns, and how many arguments each written use has. -/
def scope {names : List String} (unknowns : List (String × Ty E.H (Parameter names)))
    (uses : List (String × Nat) := []) : ParametricSource.Environment (signature E) (Parameter names) :=
  ⟨unknowns, uses ++ unknowns.map fun p => (p.1, 0),
    unknowns.map fun p => (p.1, ⟨[], [], List.suffix_rfl⟩)⟩

open FamilyFormation (Reading)

/-- A premise, below binders and with hypotheses of its own. -/
def premise {F : Frame (Constructor.signature (Terms E) U)} (binders : List (Ty E.H U))
    (hypotheses : List (J F (binders ++ []))) (judgment : J F (binders ++ [])) :
    ParametricSource.Condition (Terms E) (Judged E) F [] :=
  .claim ⟨binders, hypotheses, judgment⟩

open ParametricSource (frame)

/-- `s ≡ t` gives `⊢ s = t`. -/
def mkEq : Reading (signature E) :=
  let S := scope (names := ["A"]) [("s", .param A₁), ("t", .param A₁)]
  let s : T (frame S) [] (.param A₁) := .op (.inr (.mk (0 : Fin 2))) .nil
  let t : T (frame S) [] (.param A₁) := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A"] S ([premise [] [] (equal s t)], «theorem» (Comb (Comb (Equal _) s) t))

/-- `⊢ s = t` gives `s ≡ t`. -/
def destEq : Reading (signature E) :=
  let S := scope (names := ["A"]) [("s", .param A₁), ("t", .param A₁)]
  let s : T (frame S) [] (.param A₁) := .op (.inr (.mk (0 : Fin 2))) .nil
  let t : T (frame S) [] (.param A₁) := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A"] S ([premise [] [] («theorem» (Comb (Comb (Equal _) s) t))], equal s t)

/-- A theorem proved with a variable that it does not mention holds without the variable. -/
def nonempty : Reading (signature E) :=
  let S := scope (names := ["A"]) [("p", bool)]
  let p {Γ} : T (frame S) Γ bool := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk ["A"] S ([premise [.param A₁] [] («theorem» p)], «theorem» p)

/-- `t ≡ t`. -/
def refl : Reading (signature E) :=
  let S := scope (names := ["A"]) [("t", .param A₁)]
  let t : T (frame S) [] (.param A₁) := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk ["A"] S ([], equal t t)

/-- `s ≡ t` and `t ≡ u` give `s ≡ u`. -/
def trans : Reading (signature E) :=
  let S := scope (names := ["A"]) [("s", .param A₁), ("t", .param A₁), ("u", .param A₁)]
  let s : T (frame S) [] (.param A₁) := .op (.inr (.mk (0 : Fin 3))) .nil
  let t : T (frame S) [] (.param A₁) := .op (.inr (.mk (1 : Fin 3))) .nil
  let u : T (frame S) [] (.param A₁) := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk ["A"] S ([premise [] [] (equal s t), premise [] [] (equal t u)], equal s u)

/-- `f ≡ g` and `x ≡ y` give `f x ≡ g y`. -/
def mkComb : Reading (signature E) :=
  let S := scope (names := ["A","B"]) [("f", fn (.param A₂) (.param B₂)),
    ("g", fn (.param A₂) (.param B₂)), ("x", .param A₂), ("y", .param A₂)]
  let f : T (frame S) [] (fn (.param A₂) (.param B₂)) := .op (.inr (.mk (0 : Fin 4))) .nil
  let g : T (frame S) [] (fn (.param A₂) (.param B₂)) := .op (.inr (.mk (1 : Fin 4))) .nil
  let x : T (frame S) [] (.param A₂) := .op (.inr (.mk (2 : Fin 4))) .nil
  let y : T (frame S) [] (.param A₂) := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk ["A","B"] S ([premise [] [] (equal f g), premise [] [] (equal x y)],
    equal (Comb f x) (Comb g y))

/-- `s[x] ≡ t[x]` for a new variable `x` gives `λx. s[x] ≡ λx. t[x]`. -/
def abs : Reading (signature E) :=
  let S := scope (names := ["A","B"]) [("s", .arrow (.param A₂) (.param B₂)),
    ("t", .arrow (.param A₂) (.param B₂))] [("s", 1), ("t", 1), ("s", 1), ("t", 1)]
  let s {Γ} (x : T (frame S) Γ (.param A₂)) : T (frame S) Γ (.param B₂) :=
    .op (.inr (.mk (0 : Fin 2))) (.cons x .nil)
  let t {Γ} (x : T (frame S) Γ (.param A₂)) : T (frame S) Γ (.param B₂) :=
    .op (.inr (.mk (1 : Fin 2))) (.cons x .nil)
  .mk ["A","B"] S ([premise [.param A₂] [] (equal (s (.var .zero)) (t (.var .zero)))],
    equal (Abs (s (.var .zero))) (Abs (t (.var .zero))))

/-- `(λx. t[x]) a ≡ t[a]`. -/
def beta : Reading (signature E) :=
  let S := scope (names := ["A","B"]) [("t", .arrow (.param A₂) (.param B₂)), ("a", .param A₂)]
    [("t", 1), ("t", 1)]
  let t {Γ} (x : T (frame S) Γ (.param A₂)) : T (frame S) Γ (.param B₂) :=
    .op (.inr (.mk (0 : Fin 2))) (.cons x .nil)
  let a : T (frame S) [] (.param A₂) := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A","B"] S ([], equal (Comb (Abs (t (.var .zero))) a) (t a))

/-- `p ≡ q` and `⊢ p` give `⊢ q`. -/
def eqMp : Reading (signature E) :=
  let S := scope (names := []) [("p", bool), ("q", bool)]
  let p : T (frame S) [] bool := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : T (frame S) [] bool := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] S ([premise [] [] (equal p q), premise [] [] («theorem» p)], «theorem» q)

/-- `⊢ p` under `⊢ q`, and `⊢ q` under `⊢ p`, give `p ≡ q`. -/
def deductAntisym : Reading (signature E) :=
  let S := scope (names := []) [("p", bool), ("q", bool)]
  let p : T (frame S) [] bool := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : T (frame S) [] bool := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] S ([premise [] [«theorem» q] («theorem» p), premise [] [«theorem» p] («theorem» q)],
    equal p q)

/-- The ten inferences, in the order of the page. -/
def core (E : Extension) : List (Reading (signature E)) :=
  [mkEq, destEq, nonempty, refl, trans, mkComb, abs, beta, eqMp, deductAntisym]

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
