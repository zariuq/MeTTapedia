module

import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
meta import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch

/-!
# The two sides of an equation share their implicit parameters

The chain starts on the second side. A function applied in the reply
does not determine the depth of the request. The pair example reads
one occurrence at a shallower site, with an ambient variable outside
the rule. Neither freshness nor a quantified premise can import a name
from a binder local to an endpoint.
-/

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.BilateralScopes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation
open Correctness ModuleGrammar
open ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications

def source := include_str "../../../../../metta/gslt/examples/BilateralScopes.module"

def entry : Option Entry := do
  let [(_,e)] ← Notation.reader.entries 8192 ⟨[],source⟩ .nominal | none
  return e

def unary (c : String) (x : Pattern) := Pattern.apply c [x]
def under (c : String) (x : Pattern) := unary c (.lambda none x)
def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]
def use (c : String) (b a : Pattern) := Pattern.apply c [.lambda none b, a]
def result := unary "Result"
def send := unary "Send"
def item := Pattern.bvar 0
def outer := Pattern.bvar 1
def a := Pattern.apply "A" []
def b := Pattern.apply "B" []

def offer (l : LanguageDef.Source) (e : Equation) (d : Orientation) (k : Nat) (s : Pattern) : List Pattern :=
  ConditionalSearch.outputs (ScopedPremiseCorrespondence.RequestInputs.translate .schematic .empty l)
    [] ScopedSearch.unchanged 8 k s (EquationFirings.orient e d .schematic)

def exchange (e : Equation) := asEquation (orientedRule e .forward) .reverse

def trials (e : Entry) : Option (List (String × Bool)) := do
  let [chain, supply, across, localLaw, every, fresh] := e.toAssembled.written.equations | none
  let trySide (q : Equation) (d : Orientation) (k : Nat) (s t : Pattern) : Bool :=
    match lowerEquation q with
    | .error _ => false
    | .ok law => (offer e.language law d k s).any (Frame.agrees t)
  let both (q : Equation) (k : Nat) (s t : Pattern) :=
    trySide q .forward k s t && trySide (exchange q) .reverse k s t
  let x := unary "Wrap" item
  let y := unary "Wrap" (pair item outer)
  let subject (v : Pattern) := under "Under" (use "Gather" (result item) v)
  let answer (v : Pattern) := under "Under" (result v)
  let shared (p actual : Pattern) := pair (under "Under" p) (use "Take" (pair item b) actual)
  -- The sole carrier for HashBag(T) is represented directly by the collection.
  let hold (p : Pattern) :=
    Pattern.apply "Hold" [.collection .hashBag [a,b,a] none, under "Under" p]
  let safe (p q : Pattern) := under "Safe" (pair p q)
  let name := Pattern.fvar "n"
  return [
    ("chain", trySide chain .reverse 0 (under "Before" (unary "Echo" (unary "Echo" item))) (under "After" item)),
    ("in-place", both supply 0 (subject x) (answer x)),
    ("ambient", both supply 1 (subject y) (answer y)),
    ("closed", both across 0 (shared a a) (send (pair a b))),
    ("lifted", both across 1 (shared outer item) (send (pair item b))),
    ("no escape", !trySide across .forward 1 (shared item item) (send (pair item b))),
    ("two arguments", both localLaw 0 (under "Under" (use "Compare" (pair item outer) a))
        (under "Under" (send (pair a item)))),
    ("each", both every 0 (hold a) (under "Read" a)),
    ("fresh", both fresh 0 (safe name a) (safe a name)),
    ("forbidden", !trySide fresh .forward 0 (safe name name) (safe name name))]

#guard ((entry.bind trials).map (·.all Prod.snd)) == some true

end Mettapedia.Validation.GSLT.BilateralScopes
