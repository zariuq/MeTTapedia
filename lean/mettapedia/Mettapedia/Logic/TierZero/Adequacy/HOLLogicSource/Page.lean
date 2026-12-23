module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Core
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading

/-!
# HOL Light's page as Lean reads it

`HOLLogic.module` presents the logic of HOL Light: the core, the connectives with their definitions, and the
three axioms. This file loads the page and writes its contents out in Lean. `language_eq` says that the
loader reads these sorts, operations and judgments from the file. `inferences_read` lists the inferences
that follow the core's ten, with their unknowns and conclusions. Both are checked by the kernel, so a change
on the page that alters its meaning stops the proof here.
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

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#module_file "../../../../../../../metta/gslt/module/HOLLogic.module"
end

/-! ## What the file contains -/

/-- The page's sort formers: `Bool`, `Fun(A,B)` and `Ind`. -/
def families : List ParametricDecode.Family :=
  [⟨.plain "Bool", []⟩, ⟨.plain "Fun", ["A","B"]⟩, ⟨.plain "Ind", []⟩]

/-- The signature on the page, as the kernel reads it from the file. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] HOLLogic.module).toOption.get (by decide +kernel)).declarations

theorem families_eq : page.families = families := by kernel_reflexivity

/-- The inferences as they are written on the page. -/
def rules : List (Scheme (ParametricDecode.heads families) ParametricDecode.Rule) :=
  (families_eq ▸ page.signature : ParametricDecode.Declarations (ParametricDecode.heads families)).rules

theorem standard_bool : ParametricDecode.heads families "Bool" = some 0 := by decide +kernel
theorem standard_fn : ParametricDecode.heads families "Fun" = some 2 := by decide +kernel
theorem standard_ind : ParametricDecode.heads families "Ind" = some 0 := by decide +kernel

/-- HOL Light's page: the connectives and the three axioms over the core. -/
def standard : Extension where
  H := ParametricDecode.heads families
  bool_arity := standard_bool
  fn_arity := standard_fn
  operations :=
    [⟨["A"], by decide, ⟨"Eq", [⟨"s", [], .param A₁⟩, ⟨"t", [], .param A₁⟩], .con "Bool" [] standard_bool,
        [.nonTerminal "s", .terminal "=", .nonTerminal "t"]⟩⟩,
     ⟨[], by decide, ⟨"T", [], .con "Bool" [] standard_bool, [.terminal "T"]⟩⟩,
     ⟨[], by decide, ⟨"And", [⟨"p", [], .con "Bool" [] standard_bool⟩, ⟨"q", [], .con "Bool" [] standard_bool⟩],
        .con "Bool" [] standard_bool, [.nonTerminal "p", .terminal "/\\", .nonTerminal "q"]⟩⟩,
     ⟨[], by decide, ⟨"Imp", [⟨"p", [], .con "Bool" [] standard_bool⟩, ⟨"q", [], .con "Bool" [] standard_bool⟩],
        .con "Bool" [] standard_bool, [.nonTerminal "p", .terminal "==>", .nonTerminal "q"]⟩⟩,
     ⟨["A"], by decide, ⟨"Forall", [⟨"p", [(some "x", .param A₁)], .con "Bool" [] standard_bool⟩],
        .con "Bool" [] standard_bool, [.terminal "!", .nonTerminal "p"]⟩⟩,
     ⟨["A"], by decide, ⟨"Exists", [⟨"p", [(some "x", .param A₁)], .con "Bool" [] standard_bool⟩],
        .con "Bool" [] standard_bool, [.terminal "?", .nonTerminal "p"]⟩⟩,
     ⟨[], by decide, ⟨"Or", [⟨"p", [], .con "Bool" [] standard_bool⟩, ⟨"q", [], .con "Bool" [] standard_bool⟩],
        .con "Bool" [] standard_bool, [.nonTerminal "p", .terminal "\\/", .nonTerminal "q"]⟩⟩,
     ⟨[], by decide, ⟨"F", [], .con "Bool" [] standard_bool, [.terminal "F"]⟩⟩,
     ⟨[], by decide, ⟨"Not", [⟨"p", [], .con "Bool" [] standard_bool⟩], .con "Bool" [] standard_bool,
        [.terminal "~", .nonTerminal "p"]⟩⟩,
     ⟨["A"], by decide, ⟨"Select", [], .con "Fun" [.con "Fun" [.param A₁, .con "Bool" [] standard_bool] standard_fn,
        .param A₁] standard_fn, [.terminal "(@)"]⟩⟩]
  rules := rules

theorem page_read :
    ParametricDeclarations.readNamed [] HOLLogic.module = .ok ⟨["HOLLight"], ⟨families, signature standard⟩⟩ := by
  kernel_reflexivity

/-- **What the loader reads from the file**: these sorts, operations, judgments and inferences. -/
theorem language_eq : HOLLogic.language = .ok ⟨families, signature standard⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

/-! ## The connectives and the choice operator -/

variable {U : Type} {F : Frame (Constructor.signature (Terms standard) U)} {Γ : List (Ty standard.H U)}

namespace Page

/-- The individuals. -/
protected def Ind : Ty standard.H U := .con "Ind" [] standard_ind

protected def Eq {a : Ty standard.H U} (s t : T F Γ a) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 13), sortsAt ["A"] [a] rfl⟩, rfl⟩) (.cons s (.cons t .nil))

protected def T : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 13), sortsAt [] [] rfl⟩, rfl⟩) .nil

protected def And (p q : T F Γ bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (5 : Fin 13), sortsAt [] [] rfl⟩, rfl⟩) (.cons p (.cons q .nil))

protected def Imp (p q : T F Γ bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (6 : Fin 13), sortsAt [] [] rfl⟩, rfl⟩) (.cons p (.cons q .nil))

protected def Forall {a : Ty standard.H U} (p : T F (a :: Γ) bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (7 : Fin 13), sortsAt ["A"] [a] rfl⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms (Terms standard) F) [([a], bool)] Γ from .cons p .nil)

protected def Exists {a : Ty standard.H U} (p : T F (a :: Γ) bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (8 : Fin 13), sortsAt ["A"] [a] rfl⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms (Terms standard) F) [([a], bool)] Γ from .cons p .nil)

protected def Or (p q : T F Γ bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (9 : Fin 13), sortsAt [] [] rfl⟩, rfl⟩) (.cons p (.cons q .nil))

protected def F : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (10 : Fin 13), sortsAt [] [] rfl⟩, rfl⟩) .nil

protected def Not (p : T F Γ bool) : T F Γ bool :=
  .op (.inl ⟨.declared ⟨.inl (11 : Fin 13), sortsAt [] [] rfl⟩, rfl⟩) (.cons p .nil)

/-- The choice operator `(@)`. -/
protected def Select (a : Ty standard.H U) : T F Γ (fn (fn a bool) a) :=
  .op (.inl ⟨.declared ⟨.inl (12 : Fin 13), sortsAt ["A"] [a] rfl⟩, rfl⟩) .nil

end Page

/-! ## The definitions and the axioms -/

open FamilyFormation (Reading)
open ParametricSource (frame)

/-- `s = t` is `(=) s t`. -/
def eqDef : Reading (signature standard) :=
  let S := scope (names := ["A"]) [("s", .param A₁), ("t", .param A₁)]
  let s : T (frame S) [] (.param A₁) := .op (.inr (.mk (0 : Fin 2))) .nil
  let t : T (frame S) [] (.param A₁) := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A"] S ([], equal (Page.Eq s t) (Comb (Comb (Equal _) s) t))

/-- `T` is `(λp. p) = (λp. p)`. -/
def truthDef : Reading (signature standard) :=
  .mk [] (scope (names := []) []) ([], equal Page.T (Page.Eq (Abs (a := bool) (.var .zero)) (Abs (.var .zero))))

/-- `p ∧ q` is `(λf. f p q) = (λf. f T T)`. -/
def andDef : Reading (signature standard) :=
  let S := scope (names := []) [("p", bool), ("q", bool)]
  let p {Γ} : T (frame S) Γ bool := .op (.inr (.mk (0 : Fin 2))) .nil
  let q {Γ} : T (frame S) Γ bool := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] S ([], equal (Page.And p q)
    (Page.Eq (Abs (a := fn bool (fn bool bool)) (Comb (Comb (.var .zero) p) q))
      (Abs (Comb (Comb (.var .zero) Page.T) Page.T))))

/-- `p ⇒ q` is `(p ∧ q) = p`. -/
def impDef : Reading (signature standard) :=
  let S := scope (names := []) [("p", bool), ("q", bool)]
  let p : T (frame S) [] bool := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : T (frame S) [] bool := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] S ([], equal (Page.Imp p q) (Page.Eq (Page.And p q) p))

/-- `∀x. p[x]` is `(λx. p[x]) = (λx. T)`. Every use of `p` is directly below one binder, and the reader notes its
sort. -/
def forallDef : Reading (signature standard) :=
  let S := { scope (names := ["A"]) [("p", .arrow (.param A₁) bool)] [("p", 1), ("p", 1)] with
    captures := [("p", ⟨[.param A₁], [.param A₁], List.suffix_rfl⟩)] }
  let p {Γ} (x : T (frame S) Γ (.param A₁)) : T (frame S) Γ bool := .op (.inr (.mk (0 : Fin 1))) (.cons x .nil)
  .mk ["A"] S ([], equal (Page.Forall (p (.var .zero))) (Page.Eq (Abs (p (.var .zero))) (Abs Page.T)))

/-- `∃x. p[x]` is `∀q. (∀x. p[x] ⇒ q) ⇒ q`. -/
def existsDef : Reading (signature standard) :=
  let S := scope (names := ["A"]) [("p", .arrow (.param A₁) bool)] [("p", 1), ("p", 1)]
  let p {Γ} (x : T (frame S) Γ (.param A₁)) : T (frame S) Γ bool := .op (.inr (.mk (0 : Fin 1))) (.cons x .nil)
  .mk ["A"] S ([], equal (Page.Exists (p (.var .zero)))
    (Page.Forall (Page.Imp (Page.Forall (Page.Imp (p (.var .zero)) (.var (.succ .zero)))) (.var .zero))))

/-- `p ∨ q` is `∀r. (p ⇒ r) ⇒ (q ⇒ r) ⇒ r`. -/
def orDef : Reading (signature standard) :=
  let S := scope (names := []) [("p", bool), ("q", bool)]
  let p {Γ} : T (frame S) Γ bool := .op (.inr (.mk (0 : Fin 2))) .nil
  let q {Γ} : T (frame S) Γ bool := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] S ([], equal (Page.Or p q)
    (Page.Forall (Page.Imp (Page.Imp p (.var .zero)) (Page.Imp (Page.Imp q (.var .zero)) (.var .zero)))))

/-- `F` is `∀p. p`. -/
def falsityDef : Reading (signature standard) :=
  .mk [] (scope (names := []) []) ([], equal Page.F (Page.Forall (.var .zero)))

/-- `¬p` is `p ⇒ F`. -/
def notDef : Reading (signature standard) :=
  let S := scope (names := []) [("p", bool)]
  let p : T (frame S) [] bool := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] S ([], equal (Page.Not p) (Page.Imp p Page.F))

/-- ETA_AX: `λx. t x` is `t`. -/
def etaAx : Reading (signature standard) :=
  let S := scope (names := ["A","B"]) [("t", fn (.param A₂) (.param B₂))]
  let t {Γ} : T (frame S) Γ (fn (.param A₂) (.param B₂)) := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk ["A","B"] S ([], equal (Abs (Comb t (.var .zero))) t)

/-- SELECT_AX: `p x ⇒ p ((@) p)`. -/
def selectAx : Reading (signature standard) :=
  let S := scope (names := ["A"]) [("p", fn (.param A₁) bool), ("x", .param A₁)]
  let p : T (frame S) [] (fn (.param A₁) bool) := .op (.inr (.mk (0 : Fin 2))) .nil
  let x : T (frame S) [] (.param A₁) := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A"] S ([], «theorem» (Page.Imp (Comb p x) (Comb p (Comb (Page.Select _) p))))

/-- Some function on the individuals is injective and not surjective. -/
def infinite : T F Γ bool :=
  Page.Exists (a := fn Page.Ind Page.Ind) (Page.And
    (Page.Forall (Page.Forall (Page.Imp
      (Page.Eq (Comb (.var (.succ (.succ .zero))) (.var (.succ .zero))) (Comb (.var (.succ (.succ .zero))) (.var .zero)))
      (Page.Eq (.var (.succ .zero)) (.var .zero)))))
    (Page.Not (Page.Forall (Page.Exists (Page.Eq (.var (.succ .zero)) (Comb (.var (.succ (.succ .zero))) (.var .zero)))))))

/-- INFINITY_AX. -/
def infinityAx : Reading (signature standard) :=
  .mk [] (scope (names := []) []) ([], «theorem» infinite)

/-- The definitions and the axioms, in the order of the page. -/
def further : List (Reading (signature standard)) :=
  [eqDef, truthDef, andDef, impDef, forallDef, existsDef, orDef, falsityDef, notDef, etaAx, selectAx, infinityAx]

/-- **The inferences are the ones on the page**, with the sort arguments that the reader finds: the core's ten,
the nine definitions and the three axioms. -/
theorem inferences_read : FamilyFormation.readings (signature standard) = .ok (core standard ++ further) := by
  kernel_reflexivity

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
