module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Page

/-!
# The page's two later theories as Lean reads them

`Logic()` adds eight connectives to the core, each with an equation that defines it. `SetTheory()` adds to them the
set theory of Egal: seven operations without a definition, six defined predicates and thirteen axioms.

This file writes the contents of both theories out in Lean. `Logic.language_eq` and `SetTheory.language_eq` say that
the loader reads these operations from the file, `Logic.lines_read` and `SetTheory.lines_read` that it reads these
lines. All are checked by the kernel, so a change on the page that alters its meaning stops the proof here.
-/

@[expose] public section

set_option autoImplicit false
-- one of the two theories is called `Logic`, like the directory
set_option linter.dupNamespace false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

/-! ## The operations -/

/-- The connectives of `Logic()`. -/
def logical : List (Scheme H Constructor) :=
  [⟨[], by decide, ⟨"True", [], prop, [.terminal "True"]⟩⟩,
   ⟨[], by decide, ⟨"False", [], prop, [.terminal "False"]⟩⟩,
   ⟨[], by decide, ⟨"Not", [⟨"p", [], prop⟩], prop, [.terminal "~", .nonTerminal "p"]⟩⟩,
   ⟨[], by decide, ⟨"And", [⟨"p", [], prop⟩, ⟨"q", [], prop⟩], prop,
      [.nonTerminal "p", .terminal "/\\", .nonTerminal "q"]⟩⟩,
   ⟨[], by decide, ⟨"Or", [⟨"p", [], prop⟩, ⟨"q", [], prop⟩], prop,
      [.nonTerminal "p", .terminal "\\/", .nonTerminal "q"]⟩⟩,
   ⟨[], by decide, ⟨"Iff", [⟨"p", [], prop⟩, ⟨"q", [], prop⟩], prop,
      [.nonTerminal "p", .terminal "<->", .nonTerminal "q"]⟩⟩,
   ⟨["A"], by decide, ⟨"Eq", [⟨"x", [], .param A₁⟩, ⟨"y", [], .param A₁⟩], prop,
      [.nonTerminal "x", .terminal "=", .nonTerminal "y"]⟩⟩,
   ⟨["A"], by decide, ⟨"Ex", [⟨"p", [(some "x", .param A₁)], prop⟩], prop,
      [.terminal "exists", .nonTerminal "p"]⟩⟩]

/-- The operations that `SetTheory()` adds to the connectives. -/
def setOperations : List (Scheme H Constructor) :=
  [⟨[], by decide, ⟨"Eps_i", [⟨"p", [(some "x", sets)], prop⟩], sets, [.terminal "Eps_i", .nonTerminal "p"]⟩⟩,
   ⟨[], by decide, ⟨"In", [⟨"x", [], sets⟩, ⟨"X", [], sets⟩], prop,
      [.nonTerminal "x", .terminal ":e", .nonTerminal "X"]⟩⟩,
   ⟨[], by decide, ⟨"Subq", [⟨"X", [], sets⟩, ⟨"Y", [], sets⟩], prop,
      [.nonTerminal "X", .terminal "c=", .nonTerminal "Y"]⟩⟩,
   ⟨[], by decide, ⟨"Empty_set", [], sets, [.terminal "Empty"]⟩⟩,
   ⟨[], by decide, ⟨"Union", [⟨"X", [], sets⟩], sets, [.terminal "Union", .nonTerminal "X"]⟩⟩,
   ⟨[], by decide, ⟨"Power", [⟨"X", [], sets⟩], sets, [.terminal "Power", .nonTerminal "X"]⟩⟩,
   ⟨[], by decide, ⟨"Repl", [⟨"X", [], sets⟩, ⟨"F", [(some "x", sets)], sets⟩], sets,
      [.terminal "{", .nonTerminal "F", .terminal "|", .nonTerminal "X", .terminal "}"]⟩⟩,
   ⟨[], by decide, ⟨"UnivOf", [⟨"N", [], sets⟩], sets, [.terminal "UnivOf", .nonTerminal "N"]⟩⟩,
   ⟨[], by decide, ⟨"TransSet", [⟨"U", [], sets⟩], prop, [.terminal "TransSet", .nonTerminal "U"]⟩⟩,
   ⟨[], by decide, ⟨"Union_closed", [⟨"U", [], sets⟩], prop, [.terminal "Union_closed", .nonTerminal "U"]⟩⟩,
   ⟨[], by decide, ⟨"Power_closed", [⟨"U", [], sets⟩], prop, [.terminal "Power_closed", .nonTerminal "U"]⟩⟩,
   ⟨[], by decide, ⟨"Repl_closed", [⟨"U", [], sets⟩], prop, [.terminal "Repl_closed", .nonTerminal "U"]⟩⟩,
   ⟨[], by decide, ⟨"ZF_closed", [⟨"U", [], sets⟩], prop, [.terminal "ZF_closed", .nonTerminal "U"]⟩⟩]

section Connectives
variable {more : List (Scheme H Constructor)} {U : Type}
  {F : Frame (Constructor.signature (Terms (logical ++ more)) U)} {Γ : List (Ty H U)}

theorem logical_lt {i : Nat} (h : i < 8) : i < (logical ++ more).length := by
  rw [List.length_append]
  exact Nat.lt_add_right _ h

/-- `True`. -/
def truth : T F Γ prop := Use ⟨0, logical_lt (by decide)⟩ (sortsAt [] [] rfl) .nil
/-- `False`. -/
def falsity : T F Γ prop := Use ⟨1, logical_lt (by decide)⟩ (sortsAt [] [] rfl) .nil
/-- `~p`. -/
def neg (p : T F Γ prop) : T F Γ prop := Use ⟨2, logical_lt (by decide)⟩ (sortsAt [] [] rfl) (.cons p .nil)
/-- `p /\ q`. -/
def conj (p q : T F Γ prop) : T F Γ prop :=
  Use ⟨3, logical_lt (by decide)⟩ (sortsAt [] [] rfl) (.cons p (.cons q .nil))
/-- `p \/ q`. -/
def disj (p q : T F Γ prop) : T F Γ prop :=
  Use ⟨4, logical_lt (by decide)⟩ (sortsAt [] [] rfl) (.cons p (.cons q .nil))
/-- `p <-> q`. -/
def equiv (p q : T F Γ prop) : T F Γ prop :=
  Use ⟨5, logical_lt (by decide)⟩ (sortsAt [] [] rfl) (.cons p (.cons q .nil))
/-- `x = y`. -/
def equal {a : Ty H U} (x y : T F Γ a) : T F Γ prop :=
  Use ⟨6, logical_lt (by decide)⟩ (sortsAt ["A"] [a] rfl) (.cons x (.cons y .nil))
/-- `exists x, p`. -/
def exist {a : Ty H U} (p : T F (a :: Γ) prop) : T F Γ prop :=
  Use ⟨7, logical_lt (by decide)⟩ (sortsAt ["A"] [a] rfl) (show Args (Ops F) [([a], prop)] Γ from .cons p .nil)
end Connectives

section Sets
variable {U : Type} {F : Frame (Constructor.signature (Terms (logical ++ setOperations)) U)} {Γ : List (Ty H U)}

/-- `Eps_i (fun x => p)`: some set with the property `p`, when there is one. -/
def choose (p : T F (sets :: Γ) prop) : T F Γ sets :=
  Use (ks := logical ++ setOperations) ⟨8, by decide⟩ (sortsAt [] [] rfl)
    (show Args (Ops F) [([sets], prop)] Γ from .cons p .nil)
/-- `x :e X`. -/
def mem (x X : T F Γ sets) : T F Γ prop :=
  Use (ks := logical ++ setOperations) ⟨9, by decide⟩ (sortsAt [] [] rfl) (.cons x (.cons X .nil))
/-- `X c= Y`. -/
def subset (X Y : T F Γ sets) : T F Γ prop :=
  Use (ks := logical ++ setOperations) ⟨10, by decide⟩ (sortsAt [] [] rfl) (.cons X (.cons Y .nil))
/-- `Empty`. -/
def emptySet : T F Γ sets := Use (ks := logical ++ setOperations) ⟨11, by decide⟩ (sortsAt [] [] rfl) .nil
/-- `Union X`. -/
def union (X : T F Γ sets) : T F Γ sets :=
  Use (ks := logical ++ setOperations) ⟨12, by decide⟩ (sortsAt [] [] rfl) (.cons X .nil)
/-- `Power X`. -/
def power (X : T F Γ sets) : T F Γ sets :=
  Use (ks := logical ++ setOperations) ⟨13, by decide⟩ (sortsAt [] [] rfl) (.cons X .nil)
/-- `{G | x in X}`. -/
def replace (X : T F Γ sets) (G : T F (sets :: Γ) sets) : T F Γ sets :=
  Use (ks := logical ++ setOperations) ⟨14, by decide⟩ (sortsAt [] [] rfl)
    (show Args (Ops F) [([], sets), ([sets], sets)] Γ from .cons X (.cons G .nil))
/-- `UnivOf N`: the least universe with the element `N`. -/
def universeOf (N : T F Γ sets) : T F Γ sets :=
  Use (ks := logical ++ setOperations) ⟨15, by decide⟩ (sortsAt [] [] rfl) (.cons N .nil)
/-- `TransSet X`. -/
def transitive (X : T F Γ sets) : T F Γ prop :=
  Use (ks := logical ++ setOperations) ⟨16, by decide⟩ (sortsAt [] [] rfl) (.cons X .nil)
/-- `Union_closed X`. -/
def unionClosed (X : T F Γ sets) : T F Γ prop :=
  Use (ks := logical ++ setOperations) ⟨17, by decide⟩ (sortsAt [] [] rfl) (.cons X .nil)
/-- `Power_closed X`. -/
def powerClosed (X : T F Γ sets) : T F Γ prop :=
  Use (ks := logical ++ setOperations) ⟨18, by decide⟩ (sortsAt [] [] rfl) (.cons X .nil)
/-- `Repl_closed X`. -/
def replClosed (X : T F Γ sets) : T F Γ prop :=
  Use (ks := logical ++ setOperations) ⟨19, by decide⟩ (sortsAt [] [] rfl) (.cons X .nil)
/-- `ZF_closed X`. -/
def zfClosed (X : T F Γ sets) : T F Γ prop :=
  Use (ks := logical ++ setOperations) ⟨20, by decide⟩ (sortsAt [] [] rfl) (.cons X .nil)
end Sets

/-! ## The lines -/

open FamilyFormation (Reading)
open ParametricSource (frame)

/-- The variable of the innermost binder. -/
abbrev v₀ {S : Mettapedia.OSLF.Binding.Signature} {Γ : Ctx S} {a : S.Srt} : Term S (a :: Γ) a := .var .zero
/-- The variable of the next binder. -/
abbrev v₁ {S : Mettapedia.OSLF.Binding.Signature} {Γ : Ctx S} {a b : S.Srt} : Term S (b :: a :: Γ) a :=
  .var (.succ .zero)

section
variable {ks : List (Scheme H Constructor)} {rs : List (Scheme H ParametricDecode.Rule)}

/-- The scope of a line in which the unknowns are read below the binders that all their uses share. -/
def scopeBelow {names : List String} (unknowns : List (String × Ty H (Parameter names))) (uses : List (String × Nat))
    (binders : List (List (Ty H (Parameter names)))) :
    ParametricSource.Environment (extension ks rs) (Parameter names) :=
  ⟨unknowns, uses, List.zipWith (fun p bs => (p.1, ⟨bs, bs, List.suffix_rfl⟩)) unknowns binders⟩

/-- A line without premises that states an equation. -/
def equational {names : List String} (E : ParametricSource.Environment (extension ks rs) (Parameter names))
    {a : Ty H (Parameter names)} (l r : T (frame E) [] a) : Reading (extension ks rs) := .mk names E ([], written l r)

/-- A line without premises that states a theorem. -/
def axiomatic {names : List String} (E : ParametricSource.Environment (extension ks rs) (Parameter names))
    (p : T (frame E) [] prop) : Reading (extension ks rs) := .mk names E ([], «theorem» p)
end

section Definitions
variable {more : List (Scheme H Constructor)} {rs : List (Scheme H ParametricDecode.Rule)}

/-- `True == forall p, p -> p`. -/
def trueLine : Reading (extension (logical ++ more) rs) :=
  equational (scope (names := []) [] []) truth (All (Imp v₀ v₀))

/-- `False == forall p, p`. -/
def falseLine : Reading (extension (logical ++ more) rs) :=
  equational (scope (names := []) [] []) falsity (All v₀)

/-- `~p == p -> False`. -/
def notLine : Reading (extension (logical ++ more) rs) :=
  let E := scope (names := []) [("p", prop)] []
  let p : T (frame E) [] prop := .op (.inr (.mk (0 : Fin 1))) .nil
  equational E (neg p) (Imp p falsity)

/-- `p /\ q == forall r, (p -> q -> r) -> r`. -/
def andLine : Reading (extension (logical ++ more) rs) :=
  let E := scope (names := []) [("p", prop), ("q", prop)] []
  let p {Γ} : T (frame E) Γ prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let q {Γ} : T (frame E) Γ prop := .op (.inr (.mk (1 : Fin 2))) .nil
  equational E (conj p q) (All (Imp (Imp p (Imp q v₀)) v₀))

/-- `p \/ q == forall r, (p -> r) -> (q -> r) -> r`. -/
def orLine : Reading (extension (logical ++ more) rs) :=
  let E := scope (names := []) [("p", prop), ("q", prop)] []
  let p {Γ} : T (frame E) Γ prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let q {Γ} : T (frame E) Γ prop := .op (.inr (.mk (1 : Fin 2))) .nil
  equational E (disj p q) (All (Imp (Imp p v₀) (Imp (Imp q v₀) v₀)))

/-- `(p <-> q) == (p -> q) /\ (q -> p)`. -/
def iffLine : Reading (extension (logical ++ more) rs) :=
  let E := scope (names := []) [("p", prop), ("q", prop)] []
  let p : T (frame E) [] prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : T (frame E) [] prop := .op (.inr (.mk (1 : Fin 2))) .nil
  equational E (equiv p q) (conj (Imp p q) (Imp q p))

/-- `x = y == forall r, r x y -> r y x`. -/
def eqLine : Reading (extension (logical ++ more) rs) :=
  let E := scope (names := ["A"]) [("x", .param A₁), ("y", .param A₁)] []
  let x {Γ} : T (frame E) Γ (.param A₁) := .op (.inr (.mk (0 : Fin 2))) .nil
  let y {Γ} : T (frame E) Γ (.param A₁) := .op (.inr (.mk (1 : Fin 2))) .nil
  equational E (equal x y)
    (All (a := fn (.param A₁) (fn (.param A₁) prop)) (Imp (Ap (Ap v₀ x) y) (Ap (Ap v₀ y) x)))

/-- `(exists x, p[x]) == forall q, (forall x, p[x] -> q) -> q`. -/
def exLine : Reading (extension (logical ++ more) rs) :=
  let E := scope (names := ["A"]) [("p", .arrow (.param A₁) prop)] [("p", 1), ("p", 1)]
  let p {Γ} (x : T (frame E) Γ (.param A₁)) : T (frame E) Γ prop := .op (.inr (.mk (0 : Fin 1))) (.cons x .nil)
  equational E (exist (p v₀)) (All (Imp (All (Imp (p v₀) v₁)) v₀))

/-- The definitions of the connectives. -/
def definitions : List (Reading (extension (logical ++ more) rs)) :=
  [trueLine, falseLine, notLine, andLine, orLine, iffLine, eqLine, exLine]
end Definitions

section SetLines
variable {rs : List (Scheme H ParametricDecode.Rule)}

/-- `X c= Y == forall x, x :e X -> x :e Y`. -/
def subsetLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("X", sets), ("Y", sets)] []
  let X {Γ} : T (frame E) Γ sets := .op (.inr (.mk (0 : Fin 2))) .nil
  let Y {Γ} : T (frame E) Γ sets := .op (.inr (.mk (1 : Fin 2))) .nil
  equational E (subset X Y) (All (Imp (mem v₀ X) (mem v₀ Y)))

/-- `TransSet U == forall x, x :e U -> x c= U`. -/
def transitiveLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("U", sets)] []
  let U {Γ} : T (frame E) Γ sets := .op (.inr (.mk (0 : Fin 1))) .nil
  equational E (transitive U) (All (Imp (mem v₀ U) (subset v₀ U)))

/-- `Union_closed U == forall X, X :e U -> Union X :e U`. -/
def unionClosedLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("U", sets)] []
  let U {Γ} : T (frame E) Γ sets := .op (.inr (.mk (0 : Fin 1))) .nil
  equational E (unionClosed U) (All (Imp (mem v₀ U) (mem (union v₀) U)))

/-- `Power_closed U == forall X, X :e U -> Power X :e U`. -/
def powerClosedLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("U", sets)] []
  let U {Γ} : T (frame E) Γ sets := .op (.inr (.mk (0 : Fin 1))) .nil
  equational E (powerClosed U) (All (Imp (mem v₀ U) (mem (power v₀) U)))

/-- `Repl_closed U == forall X, X :e U -> forall f, (forall x, x :e X -> f x :e U) -> {f x | x in X} :e U`. -/
def replClosedLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("U", sets)] []
  let U {Γ} : T (frame E) Γ sets := .op (.inr (.mk (0 : Fin 1))) .nil
  equational E (replClosed U)
    (All (Imp (mem v₀ U) (All (a := fn sets sets) (Imp
      (All (Imp (mem v₀ (.var (.succ (.succ .zero)))) (mem (Ap v₁ v₀) U)))
      (mem (replace v₁ (Ap v₁ v₀)) U)))))

/-- `ZF_closed U == (Union_closed U /\ Power_closed U) /\ Repl_closed U`. -/
def zfClosedLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("U", sets)] []
  let U : T (frame E) [] sets := .op (.inr (.mk (0 : Fin 1))) .nil
  equational E (zfClosed U) (conj (conj (unionClosed U) (powerClosed U)) (replClosed U))

/-- `p[x] -> p[Eps_i (fun y => p[y])]`. -/
def chooseLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("p", .arrow sets prop), ("x", sets)] [("p", 1), ("p", 1), ("p", 1), ("p", 0), ("x", 0)]
  let p {Γ} (x : T (frame E) Γ sets) : T (frame E) Γ prop := .op (.inr (.mk (0 : Fin 2))) (.cons x .nil)
  let x : T (frame E) [] sets := .op (.inr (.mk (1 : Fin 2))) .nil
  axiomatic E (Imp (p x) (p (choose (p v₀))))

/-- `(forall x, f x = g x) -> f = g`. -/
def functionsLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := ["A","B"]) [("f", fn (.param A₂) (.param B₂)), ("g", fn (.param A₂) (.param B₂))]
    [("f", 0), ("g", 0)]
  let f {Γ} : T (frame E) Γ (fn (.param A₂) (.param B₂)) := .op (.inr (.mk (0 : Fin 2))) .nil
  let g {Γ} : T (frame E) Γ (fn (.param A₂) (.param B₂)) := .op (.inr (.mk (1 : Fin 2))) .nil
  axiomatic E (Imp (All (equal (Ap f v₀) (Ap g v₀))) (equal f g))

/-- `(p <-> q) -> p = q`. -/
def propositionsLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("p", prop), ("q", prop)] [("p", 0), ("q", 0)]
  let p : T (frame E) [] prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : T (frame E) [] prop := .op (.inr (.mk (1 : Fin 2))) .nil
  axiomatic E (Imp (equiv p q) (equal p q))

/-- `X c= Y -> Y c= X -> X = Y`. -/
def setsLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("X", sets), ("Y", sets)] [("X", 0), ("Y", 0)]
  let X : T (frame E) [] sets := .op (.inr (.mk (0 : Fin 2))) .nil
  let Y : T (frame E) [] sets := .op (.inr (.mk (1 : Fin 2))) .nil
  axiomatic E (Imp (subset X Y) (Imp (subset Y X) (equal X Y)))

/-- `(forall X, (forall x, x :e X -> p[x]) -> p[X]) -> forall X, p[X]`. -/
def inductionLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scopeBelow (names := []) [("p", .arrow sets prop)] [("p", 1), ("p", 1), ("p", 1), ("p", 0)] [[sets]]
  let p {Γ} (x : T (frame E) Γ sets) : T (frame E) Γ prop := .op (.inr (.mk (0 : Fin 1))) (.cons x .nil)
  axiomatic E (Imp (All (Imp (All (Imp (mem v₀ v₁) (p v₀))) (p v₀))) (All (p v₀)))

/-- `~exists x, x :e Empty`. -/
def emptyLine : Reading (extension (logical ++ setOperations) rs) :=
  axiomatic (scope (names := []) [] []) (neg (exist (mem v₀ emptySet)))

/-- `x :e Union X <-> exists Y, x :e Y /\ Y :e X`. -/
def unionLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("X", sets), ("x", sets)] [("X", 0), ("x", 0)]
  let X {Γ} : T (frame E) Γ sets := .op (.inr (.mk (0 : Fin 2))) .nil
  let x {Γ} : T (frame E) Γ sets := .op (.inr (.mk (1 : Fin 2))) .nil
  axiomatic E (equiv (mem x (union X)) (exist (conj (mem x v₀) (mem v₀ X))))

/-- `Y :e Power X <-> Y c= X`. -/
def powerLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("X", sets), ("Y", sets)] [("X", 0), ("Y", 0)]
  let X : T (frame E) [] sets := .op (.inr (.mk (0 : Fin 2))) .nil
  let Y : T (frame E) [] sets := .op (.inr (.mk (1 : Fin 2))) .nil
  axiomatic E (equiv (mem Y (power X)) (subset Y X))

/-- `y :e {F[x] | x in X} <-> exists x, x :e X /\ y = F[x]`. -/
def replaceLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scopeBelow (names := []) [("X", sets), ("F", .arrow sets sets), ("y", sets)]
    [("F", 1), ("F", 1), ("X", 0), ("F", 0), ("y", 0)] [[], [sets], []]
  let X {Γ} : T (frame E) Γ sets := .op (.inr (.mk (0 : Fin 3))) .nil
  let G {Γ} (x : T (frame E) Γ sets) : T (frame E) Γ sets := .op (.inr (.mk (1 : Fin 3))) (.cons x .nil)
  let y {Γ} : T (frame E) Γ sets := .op (.inr (.mk (2 : Fin 3))) .nil
  axiomatic E (equiv (mem y (replace X (G v₀))) (exist (conj (mem v₀ X) (equal y (G v₀)))))

/-- `N :e UnivOf N`. -/
def universeInLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("N", sets)] [("N", 0)]
  let N : T (frame E) [] sets := .op (.inr (.mk (0 : Fin 1))) .nil
  axiomatic E (mem N (universeOf N))

/-- `TransSet (UnivOf N)`. -/
def universeTransitiveLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("N", sets)] [("N", 0)]
  let N : T (frame E) [] sets := .op (.inr (.mk (0 : Fin 1))) .nil
  axiomatic E (transitive (universeOf N))

/-- `ZF_closed (UnivOf N)`. -/
def universeClosedLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("N", sets)] [("N", 0)]
  let N : T (frame E) [] sets := .op (.inr (.mk (0 : Fin 1))) .nil
  axiomatic E (zfClosed (universeOf N))

/-- `N :e U -> TransSet U -> ZF_closed U -> UnivOf N c= U`. -/
def universeLeastLine : Reading (extension (logical ++ setOperations) rs) :=
  let E := scope (names := []) [("N", sets), ("U", sets)] [("N", 0), ("U", 0)]
  let N : T (frame E) [] sets := .op (.inr (.mk (0 : Fin 2))) .nil
  let U : T (frame E) [] sets := .op (.inr (.mk (1 : Fin 2))) .nil
  axiomatic E (Imp (mem N U) (Imp (transitive U) (Imp (zfClosed U) (subset (universeOf N) U))))

/-- The definitions and the axioms of the set theory. -/
def setLines : List (Reading (extension (logical ++ setOperations) rs)) :=
  [subsetLine, transitiveLine, unionClosedLine, powerClosedLine, replClosedLine, zfClosedLine, chooseLine,
    functionsLine, propositionsLine, setsLine, inductionLine, emptyLine, unionLine, powerLine, replaceLine,
    universeInLine, universeTransitiveLine, universeClosedLine, universeLeastLine]
end SetLines

/-! ## What the file contains -/

namespace Logic

/-- The theory `Logic()` of the page, as the kernel reads it from the file. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] Logic.module).toOption.get (by decide +kernel)).declarations

theorem families_eq : page.families = families := by kernel_reflexivity

/-- Its equations and inferences as they are written on the page. -/
def rules : List (Scheme H ParametricDecode.Rule) :=
  (families_eq ▸ page.signature : ParametricDecode.Declarations (ParametricDecode.heads families)).rules

/-- The core with the eight connectives and the lines of the file. -/
def signature : ParametricDecode.Declarations H := extension (logical ++ []) rules

theorem page_read :
    ParametricDeclarations.readNamed [] Logic.module = .ok ⟨["Logic"], ⟨families, signature⟩⟩ := by
  kernel_reflexivity

/-- **What the loader reads from the file as `Logic()`.** -/
theorem language_eq : Logic.language = .ok ⟨families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

/-- **Its lines are those of the core and the eight definitions.** -/
theorem lines_read : FamilyFormation.readings signature = .ok (inferences ++ definitions) := by
  kernel_reflexivity

end Logic

namespace SetTheory

/-- The theory `SetTheory()` of the page, as the kernel reads it from the file. -/
def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] SetTheory.module).toOption.get (by decide +kernel)).declarations

theorem families_eq : page.families = families := by kernel_reflexivity

/-- Its equations and inferences as they are written on the page. -/
def rules : List (Scheme H ParametricDecode.Rule) :=
  (families_eq ▸ page.signature : ParametricDecode.Declarations (ParametricDecode.heads families)).rules

/-- The core with the connectives, the operations of the set theory and the lines of the file. -/
def signature : ParametricDecode.Declarations H := extension (logical ++ setOperations) rules

theorem page_read :
    ParametricDeclarations.readNamed [] SetTheory.module = .ok ⟨["SetTheory"], ⟨families, signature⟩⟩ := by
  kernel_reflexivity

/-- **What the loader reads from the file as `SetTheory()`.** -/
theorem language_eq : SetTheory.language = .ok ⟨families, signature⟩ :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (ParametricDeclarations.read_of_named page_read)

/-- **Its lines are those of `Logic()`, six more definitions and thirteen axioms.** -/
theorem lines_read : FamilyFormation.readings signature = .ok (inferences ++ (definitions ++ setLines)) := by
  kernel_reflexivity

end SetTheory

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
