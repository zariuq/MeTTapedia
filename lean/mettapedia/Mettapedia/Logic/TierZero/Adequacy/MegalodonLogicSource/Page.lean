module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading
public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality
public import Mettapedia.Tools.KernelReflexivity

/-!
# Megalodon's page as Lean reads it

`MegalodonLogic.module` presents the logic of Megalodon: simple type theory with implication and universal
quantification. Its core has the sorts `Prop`, `Set` and `Fun(A,B)`, application, abstraction and the two
connectives, the judgment `theorem(p)`, the equations β and η and five inferences. The page's later theories,
`Logic.module` with the defined connectives and `SetTheory.module` with the set theory of Egal, add operations and lines
to the core.

This file loads all of them and writes the core out in Lean, for a theory of the page with any list `ks` of further
operations and any lines `rs` (`extension`): the operations, the judgment, the two equations and the five inferences
with their unknowns, premises and conclusions. The core itself is the theory without further operations (`signature`).

`language_eq` says that the loader reads these sorts, operations and this judgment from the file, and `inferences_read`
that it reads these equations and inferences. Both are checked by the kernel, so a change on the page that alters its
meaning stops the proof here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#module_file "../../../../../../../metta/gslt/module/MegalodonLogic.module"
set_option linter.dupNamespace false in
#module_theory "../../../../../../../metta/gslt/module/MegalodonLogic.module" Logic
#module_theory "../../../../../../../metta/gslt/module/MegalodonLogic.module" SetTheory
end

/-! ## Sorts, and the operations and the judgment of the core -/

/-- The page's three sort formers: `Prop`, `Set` and `Fun(A,B)`. -/
def families : List ParametricDecode.Family :=
  [⟨.plain "Prop", []⟩, ⟨.plain "Set", []⟩, ⟨.plain "Fun", ["A","B"]⟩]

/-- The numbers of parameters of the sort formers. -/
abbrev H : Sorts := ParametricDecode.heads families

theorem prop_arity : H "Prop" = some 0 := by decide +kernel
theorem set_arity : H "Set" = some 0 := by decide +kernel
theorem fn_arity : H "Fun" = some 2 := by decide +kernel

variable {U : Type}

/-- The formulas. -/
def prop : Ty H U := Ty.con "Prop" [] prop_arity
/-- The sets. -/
def sets : Ty H U := Ty.con "Set" [] set_arity
/-- The functions from `a` to `b`. -/
def fn (a b : Ty H U) : Ty H U := Ty.con "Fun" [a, b] fn_arity

/-- The value of the sort parameters `names` at the list `ts`. -/
abbrev sortsAt (names : List String) (ts : List (Ty H U)) (h : ts.length = names.length) :
    Parameter names → Ty H U :=
  fun x => ts.get ⟨names.idxOf x.val, h.symm ▸ List.idxOf_lt_length_of_mem x.property⟩

abbrev A₁ : Parameter ["A"] := ⟨"A", by decide⟩
abbrev A₂ : Parameter ["A","B"] := ⟨"A", by decide⟩
abbrev B₂ : Parameter ["A","B"] := ⟨"B", by decide⟩

/-- `f x`, `fun x => t`, `p -> q` and `forall x, p`. -/
def constructors : List (Scheme H Constructor) :=
  [⟨["A","B"], by decide, ⟨"Ap", [⟨"f", [], fn (.param A₂) (.param B₂)⟩, ⟨"x", [], .param A₂⟩],
      .param B₂, [.nonTerminal "f", .nonTerminal "x"]⟩⟩,
   ⟨["A","B"], by decide, ⟨"Lam", [⟨"t", [(some "x", .param A₂)], .param B₂⟩],
      fn (.param A₂) (.param B₂), [.terminal "fun", .nonTerminal "t"]⟩⟩,
   ⟨[], by decide, ⟨"Imp", [⟨"p", [], prop⟩, ⟨"q", [], prop⟩], prop,
      [.nonTerminal "p", .terminal "->", .nonTerminal "q"]⟩⟩,
   ⟨["A"], by decide, ⟨"All", [⟨"p", [(some "x", .param A₁)], prop⟩], prop,
      [.terminal "forall", .nonTerminal "p"]⟩⟩]

/-- `theorem(p)`. -/
def judgments : List (Scheme H ParametricDecode.Judgment) :=
  [⟨[], by decide, ⟨⟨"theorem", [⟨s!"argument:{0}", [], prop⟩], []⟩, .ordinary⟩⟩]

/-! ## A theory of the page -/

/-- The core with the further operations `ks` and the lines `rs`. -/
def extension (ks : List (Scheme H Constructor)) (rs : List (Scheme H ParametricDecode.Rule)) :
    ParametricDecode.Declarations H := ⟨constructors ++ ks, judgments, rs⟩

/-- The core's operations, the further ones and those of the framework. -/
abbrev Terms (ks : List (Scheme H Constructor)) : Schemes H Constructor :=
  CollectionSplices.extend (.ofList (constructors ++ ks))
/-- The judgments of the page together with those of the framework. -/
abbrev Judged : Schemes H Relation := ParametricSource.relationTable judgments

variable {ks : List (Scheme H Constructor)} {F : Frame (Constructor.signature (Terms ks) U)} {Γ : List (Ty H U)}

/-- The operations of the theory and the framework with those of a frame. -/
abbrev Ops (F : Frame (Constructor.signature (Terms ks) U)) := ParametricSource.ParameterTerms (Terms ks) F

/-- The terms in the context `Γ`, over the unknowns or constants of `F`. -/
abbrev T (F : Frame (Constructor.signature (Terms ks) U)) (Γ : List (Ty H U)) (a : Ty H U) := Term (Ops F) Γ a

theorem core_lt {i : Nat} (h : i < 4) : i < (constructors ++ ks).length := by
  rw [List.length_append]
  exact Nat.lt_add_right _ h

theorem further_lt (k : Fin ks.length) : k.val + 4 < (constructors ++ ks).length := by
  rw [List.length_append]
  exact (Nat.add_comm _ _).trans_lt (Nat.add_lt_add_left k.isLt 4)

theorem lt_of_further {k : Nat} (h : k + 4 < (constructors ++ ks).length) : k < ks.length := by
  rw [List.length_append] at h
  exact Nat.lt_of_add_lt_add_left ((Nat.add_comm 4 k).trans_lt h)

/-- `f x`. -/
def Ap {a b : Ty H U} (f : T F Γ (fn a b)) (x : T F Γ a) : T F Γ b :=
  .op (.inl ⟨.declared ⟨.inl ⟨0, core_lt (by decide)⟩, sortsAt ["A","B"] [a,b] rfl⟩, rfl⟩) (.cons f (.cons x .nil))

/-- `fun x => t`. -/
def Lam {a b : Ty H U} (t : T F (a :: Γ) b) : T F Γ (fn a b) :=
  .op (.inl ⟨.declared ⟨.inl ⟨1, core_lt (by decide)⟩, sortsAt ["A","B"] [a,b] rfl⟩, rfl⟩)
    (show Args (Ops F) [([a], b)] Γ from .cons t .nil)

/-- `p -> q`. -/
def Imp (p q : T F Γ prop) : T F Γ prop :=
  .op (.inl ⟨.declared ⟨.inl ⟨2, core_lt (by decide)⟩, sortsAt [] [] rfl⟩, rfl⟩) (.cons p (.cons q .nil))

/-- `forall x, p`. -/
def All {a : Ty H U} (p : T F (a :: Γ) prop) : T F Γ prop :=
  .op (.inl ⟨.declared ⟨.inl ⟨3, core_lt (by decide)⟩, sortsAt ["A"] [a] rfl⟩, rfl⟩)
    (show Args (Ops F) [([a], prop)] Γ from .cons p .nil)

/-- The arguments of the further operation `k` at the sorts `τ`: the sorts that each of them binds, and its own. -/
abbrev places (k : Fin ks.length) (τ : Parameter (ks.get k).names → Ty H U) : List (List (Ty H U) × Ty H U) :=
  (((ks.get k).body.fields).map (Field.map (Ty.subst τ))).map Field.arity

/-- Its sort. -/
abbrev sortOf (k : Fin ks.length) (τ : Parameter (ks.get k).names → Ty H U) : Ty H U :=
  (ks.get k).body.result.subst τ

/-- The further operation `k` at the sorts `τ`, applied to its arguments. -/
def Use (k : Fin ks.length) (τ : Parameter (ks.get k).names → Ty H U) (xs : Args (Ops F) (places k τ) Γ) :
    T F Γ (sortOf k τ) :=
  .op (.inl ⟨.declared ⟨.inl ⟨k.val + 4, further_lt k⟩, τ⟩, rfl⟩) xs

/-- The judgments in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature (Terms ks) U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities (Terms ks) Judged U) F Γ

/-- `theorem(p)`. -/
def «theorem» (p : T F Γ prop) : J F Γ := ⟨⟨.inl (0 : Fin 1), sortsAt [] [] rfl⟩, .cons p .nil⟩

/-! ### The equations and the inferences of the core -/

section
open FamilyFormation (Reading)
open ParametricSource (frame)

variable {rs : List (Scheme H ParametricDecode.Rule)}

/-- The scope of a line: its unknowns, and how many arguments each written use has. -/
def scope {names : List String} (unknowns : List (String × Ty H (Parameter names))) (uses : List (String × Nat)) :
    ParametricSource.Environment (extension ks rs) (Parameter names) :=
  ⟨unknowns, uses, unknowns.map fun p => (p.1, ⟨[], [], List.suffix_rfl⟩)⟩

/-- A premise, below binders and with hypotheses of its own. -/
def premise (binders : List (Ty H U)) (hypotheses : List (J F (binders ++ []))) (judgment : J F (binders ++ [])) :
    ParametricSource.Condition (Terms ks) Judged F [] :=
  .claim ⟨binders, hypotheses, judgment⟩

/-- `l == r` as the reader writes it, with the sorts of its two ends. -/
def written {a : Ty H U} (l r : T F Γ a) : J F Γ :=
  ⟨⟨.inr (.holds .equation), fun x => if x.val = "A" then a else a⟩, .cons l (.cons r .nil)⟩

/-- `(fun x => t[x]) a == t[a]`. -/
def beta : Reading (extension ks rs) :=
  let E := scope (names := ["A","B"]) [("t", .arrow (.param A₂) (.param B₂)), ("a", .param A₂)]
    [("t", 1), ("t", 1)]
  let t {Γ} (x : T (frame E) Γ (.param A₂)) : T (frame E) Γ (.param B₂) :=
    .op (.inr (.mk (0 : Fin 2))) (.cons x .nil)
  let a : T (frame E) [] (.param A₂) := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A","B"] E ([], written (Ap (Lam (t (.var .zero))) a) (t a))

/-- `fun x => f x == f`. -/
def eta : Reading (extension ks rs) :=
  let E := scope (names := ["A","B"]) [("f", fn (.param A₂) (.param B₂))] []
  let f {Γ} : T (frame E) Γ (fn (.param A₂) (.param B₂)) := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk ["A","B"] E ([], written (Lam (Ap f (.var .zero))) f)

/-- `theorem(q)` from the hypothesis `theorem(p)` gives `theorem(p -> q)`. -/
def proofLam : Reading (extension ks rs) :=
  let E := scope (names := []) [("p", prop), ("q", prop)] [("p", 0), ("q", 0)]
  let p : T (frame E) [] prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : T (frame E) [] prop := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] [«theorem» p] («theorem» q)], «theorem» (Imp p q))

/-- `theorem(p -> q)` and `theorem(p)` give `theorem(q)`. -/
def proofApp : Reading (extension ks rs) :=
  let E := scope (names := []) [("p", prop), ("q", prop)] [("p", 0), ("q", 0)]
  let p : T (frame E) [] prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : T (frame E) [] prop := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] [] («theorem» (Imp p q)), premise [] [] («theorem» p)], «theorem» q)

/-- `theorem(p[x])` for a new variable `x` gives `theorem(forall x, p[x])`. -/
def termLam : Reading (extension ks rs) :=
  let E := scope (names := ["A"]) [("p", .arrow (.param A₁) prop)] [("p", 1), ("p", 1), ("p", 0)]
  let p {Γ} (x : T (frame E) Γ (.param A₁)) : T (frame E) Γ prop :=
    .op (.inr (.mk (0 : Fin 1))) (.cons x .nil)
  .mk ["A"] E ([premise [.param A₁] [] («theorem» (p (.var .zero)))], «theorem» (All (p (.var .zero))))

/-- `theorem(forall x, p[x])` gives `theorem(p[a])`. -/
def termApp : Reading (extension ks rs) :=
  let E := scope (names := ["A"]) [("p", .arrow (.param A₁) prop), ("a", .param A₁)]
    [("p", 1), ("p", 1), ("p", 0), ("a", 0)]
  let p {Γ} (x : T (frame E) Γ (.param A₁)) : T (frame E) Γ prop :=
    .op (.inr (.mk (0 : Fin 2))) (.cons x .nil)
  let a : T (frame E) [] (.param A₁) := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A"] E ([premise [] [] («theorem» (All (p (.var .zero))))], «theorem» (p a))

/-- `theorem(p)` and `p == q` give `theorem(q)`. -/
def conversion : Reading (extension ks rs) :=
  let E := scope (names := []) [("p", prop), ("q", prop)] [("p", 0), ("q", 0)]
  let p : T (frame E) [] prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : T (frame E) [] prop := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] [] («theorem» p), premise [] [] (written p q)], «theorem» q)

/-- The two equations and the five inferences, in the order in which the page is read. -/
def inferences : List (Reading (extension ks rs)) := [beta, eta, proofLam, proofApp, termLam, termApp, conversion]
end

/-! ## What the file contains -/

/-- The signature on the page, as the kernel reads it from the file. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] MegalodonLogic.module).toOption.get (by decide +kernel)).declarations

theorem families_eq : page.families = families := by kernel_reflexivity

/-- The equations and the inferences as they are written on the page. -/
def rules : List (Scheme H ParametricDecode.Rule) :=
  (families_eq ▸ page.signature : ParametricDecode.Declarations (ParametricDecode.heads families)).rules

/-- **The core of the page**: no further operations, and the lines of the file. -/
abbrev signature : ParametricDecode.Declarations H := extension [] rules

theorem page_read :
    ParametricDeclarations.readNamed [] MegalodonLogic.module = .ok ⟨["HOL"], ⟨families, signature⟩⟩ := by
  kernel_reflexivity

/-- **What the loader reads from the file**: these sorts, operations, judgment, equations and inferences. -/
theorem language_eq : MegalodonLogic.language = .ok ⟨families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

/-- **Its equations and inferences are the seven above**, with the sort arguments that the reader finds. -/
theorem inferences_read : FamilyFormation.readings signature = .ok inferences := by kernel_reflexivity

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
