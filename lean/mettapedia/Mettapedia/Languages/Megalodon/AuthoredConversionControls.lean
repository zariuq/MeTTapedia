module

public import Mettapedia.Languages.Megalodon.AuthoredTheory
public meta import Mettapedia.Languages.Megalodon.AuthoredTheory

/-!
# Controls: Megalodon's conversion, read from its module

`AuthoredConversion` is about every theory that is read as `Reads` requires, as the module's is (`authored_reads`). The
comparison derived from it gives these answers. Without the etas, or without the definitions, it gives others, and
the order of the declarations changes none.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.AuthoredConversionControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.EvaluationComparison (Theory)
open AuthoredConversion (Reads)
open AuthoredConversion.Authored (theory)

/-! ## Terms in the module's notation -/

private def prop : Pattern := .apply "Prop" []
private def base : Pattern := .apply "Base" [.fvar "i"]
private def arrow (a b : Pattern) : Pattern := .apply "Arr" [a, b]
private def named (x : String) : Pattern := .apply "Named" [.fvar x]
private def app (f x : Pattern) : Pattern := .apply "App" [f, x]
private def lam (a b : Pattern) : Pattern := .apply "Lam" [a, .lambda none b]
private def imp (p q : Pattern) : Pattern := .apply "Imp" [p, q]
private def all (a b : Pattern) : Pattern := .apply "All" [a, .lambda none b]
private def typeApp (f a : Pattern) : Pattern := .apply "TypeApp" [f, a]
private def typeLam (b : Pattern) : Pattern := .apply "TypeLam" [.lambda none b]

/-- `id`, `twice` and `const`, in this order. -/
private def definitions : List (ℕ × List Pattern) :=
  [(0, [.fvar "id", lam prop (.bvar 0)]),
    (1, [.fvar "twice", lam (arrow prop prop) (lam prop (app (.bvar 1) (app (.bvar 1) (.bvar 0))))]),
    (2, [.fvar "const", lam prop (lam prop (.bvar 1))])]

private def p := named "p"
private def q := named "q"
private def f := named "f"

/-! ## The module -/

/-- The answer of the derived comparison. -/
def answer (change : Theory → Theory) (atoms : List (ℕ × List Pattern)) (a b : Pattern) : Option Bool :=
  (theory atoms).toOption.bind fun S => (change S).language.answer 1000 a b

/-- It answers as it stands. -/
private def asks (a b : Pattern) : Option Bool := answer id definitions a b

/-! ## What it answers -/

-- the betas
#guard asks (app (lam prop (.bvar 0)) p) p = some true
#guard asks (typeApp (typeLam (lam (.bvar 0) (.bvar 0))) prop) (lam prop (.bvar 0)) = some true
#guard asks p q = some false

-- the etas, and what is no eta
#guard asks (lam prop (app f (.bvar 0))) f = some true
#guard asks (typeLam (typeApp f (.bvar 0))) f = some true
#guard asks (lam prop (app (app f (.bvar 0)) (.bvar 0))) f = some false

-- the definitions
#guard asks (app (named "id") p) p = some true
#guard asks (app (app (named "twice") f) p) (app f (app f p)) = some true
#guard asks (app (app (named "twice") f) p) (app f p) = some false

-- one defined head: its arguments differ, and its unfoldings agree
#guard asks (app (app (named "const") p) q) (app (app (named "const") p) p) = some true

-- under binders, and at different types
#guard asks (all prop (imp (.bvar 0) (.bvar 0))) (all prop (imp (app (named "id") (.bvar 0)) (.bvar 0))) = some true
#guard asks (all prop (imp (.bvar 0) (.bvar 0))) (all base (imp (.bvar 0) (.bvar 0))) = some false
#guard asks (lam prop (.bvar 0)) (lam base (.bvar 0)) = some false

/-! ## What each part of the module contributes -/

/-- The theory without its equations. -/
private def withoutEtas (S : Theory) : Theory := { S with extension := { S.extension with equations := [] } }

-- without the etas, a function and its expansion differ, and the theory is not read as required
#guard answer withoutEtas definitions (lam prop (app f (.bvar 0))) f = some false
#guard (theory definitions).toOption.any (fun S => !decide (Reads (withoutEtas S)))

-- of two defined names the one declared later unfolds first, as the module says; another choice is not the one the
-- theorems are about, and gives the same answers
private def earlierFirst (S : Theory) : Theory := { S with first := .earlier }
#guard (theory definitions).toOption.map (fun S => S.language.next (.ends (.stuck (named "id") []) (.stuck (named "const") []))) =
  some (.goto (.right (.stuck (named "id") []) (lam prop (lam prop (.bvar 1))) []))
#guard (theory definitions).toOption.any (fun S => !decide (Reads (earlierFirst S)))
#guard answer earlierFirst definitions (app (named "id") p) p = some true
#guard answer earlierFirst definitions (app (app (named "twice") f) p) (app f p) = some false

-- without its definition, a name stands for itself
#guard answer id [] (app (named "id") p) p = some false

-- the order of the declarations changes no answer
#guard answer id (definitions.map fun atom => (10 - atom.1, atom.2)) (app (app (named "twice") f) p)
  (app f (app (named "id") (app f p))) = some true
#guard asks (app (app (named "twice") f) p) (app f (app (named "id") (app f p))) = some true

end Mettapedia.Languages.Megalodon.AuthoredConversionControls
