module

public import Mettapedia.GSLT.Compilation.Correctness.NaturalDefinitions
public meta import Mettapedia.GSLT.Compilation.Correctness.NaturalDefinitions

/-!
# Copying, erasing and binding in an interpreted operation

Repeated, reordered and unused parameters are permitted in a defining
body. The left side must receive its parameters independently. A spread
of an unknown is deliberately separated from an ordinary occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion.Examples

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (substitute single)
open Substitution (instantiateBVar)

def unary (name : String) (p : Pattern) := Pattern.apply name [p]
def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]
def x := Pattern.fvar "x"
def y := Pattern.fvar "y"
def c := Pattern.apply "C" []

def defining (name : String) (parameters : List String) (body : Pattern) : Equation :=
  ⟨name,parameters.map (fun p => (p,.base "T")),[],.apply name (parameters.map .fvar),body,none⟩

def theory : LanguageDef.Source := LanguageDef.Source.ofRows "Definitions" [] []
  [defining "Copy" ["x"] (pair x x),
   defining "Under" ["x"] (.lambda (some "z") (pair x (.bvar 0))),
   defining "Swap" ["x","y"] (pair y x),
   defining "Drop" ["x"] c,
   defining "Apply" ["x","y"] (.subst (.apply "Pair" [.bvar 0,x]) y),
   defining "Spread" ["xs"] (.collection .hashBag [] (some "xs")),
   defining "Repeat" ["x","x"] x,
   defining "Escapes" ["x"] (.lambda none (.bvar 1)),
   defining "Missing" ["x"] (pair x y)] []

def entries : List Definition :=
  [⟨0,"Copy",["x"]⟩,⟨1,"Under",["x"]⟩,⟨2,"Swap",["x","y"]⟩,
   ⟨3,"Drop",["x"]⟩,⟨4,"Apply",["x","y"]⟩]

theorem accepted : (Family.inspect theory entries).isSome := by decide +kernel

def operations := (Family.inspect theory entries).get accepted
def interpret := operations.render .empty

theorem computed :
    interpret (unary "Copy" (.bvar 0)) = pair (.bvar 0) (.bvar 0) ∧
    interpret (unary "Under" (.bvar 0)) = .lambda (some "z") (pair (.bvar 1) (.bvar 0)) ∧
    interpret (.apply "Swap" [x,y]) = pair y x ∧
    interpret (.apply "Apply" [x,y]) = pair y x ∧
    interpret (unary "Drop" x) = c ∧
    interpret (unary "Under" (.bvar 0)) ≠ .lambda (some "z") (pair (.bvar 0) (.bvar 0)) := by
  decide +kernel

theorem under_argument (t : Pattern) :
    interpret (instantiateBVar t (unary "Under" (.bvar 0))) =
      instantiateBVar (interpret t) (.lambda (some "z") (pair (.bvar 1) (.bvar 0))) := by
  rw [← computed.2.1]
  exact operations.bind .empty _ _

theorem negative :
    (Family.inspect theory [⟨5,"Spread",["xs"]⟩]).isNone ∧
    (Family.inspect theory [⟨6,"Repeat",["x","x"]⟩]).isNone ∧
    (Family.inspect theory [⟨7,"Escapes",["x"]⟩]).isNone ∧
    (Family.inspect theory [⟨8,"Missing",["x"]⟩]).isNone ∧
    (Family.inspect theory [⟨9,"Missing",["x"]⟩]).isNone := by decide +kernel

def spread (t : Pattern) := read .empty theory {position := 5} 1 (unary "Spread" t)

/-- Allowing a spread in the substitution theorem would change a
formerly unrecognized tail into an actual collection of members. -/
theorem spread_changes :
    let a := Pattern.collection .hashBag [c] none
    spread a ≠ (spread (.bvar 0)).map (substitute (single a)) := by decide +kernel

#print axioms computed
#print axioms under_argument
#print axioms negative
#print axioms spread_changes

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion.Examples
