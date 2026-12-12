module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution

/-! Address-only simultaneous substitutions on a topologically ordered HOL
graph. Each original row is visited once. Substitutions retain the first
applicable source maplet and never recurse into a replacement. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory (Name)
open HOLNativeTermGraph (Graph Id TyKey TermKey TermNode)

/-- Execute ordinary simultaneous substitution, retaining the ordered roots. -/
def substituteTerms (g : Graph) (es : Maplets) (roots : List Id) : Option (Graph × List Id) := do
  guard (roots.all (HOLNativeTermGraph.closedB g))
  guard (validTermMap g es)
  if es.isEmpty then return (g,roots)
  let live ← termMask g roots
  let (out,ids) ← rewriteTerms g g some es live
  return (out, ← references ids roots)

/-- Apply a simultaneous graph substitution to the ordered roots of a
sequent. Axiom grants are not substituted by the HOL Light source rule. -/
def substitute (types : Bool) (g : Graph) (es : Maplets) (roots : List Id) : Option (Graph × List Id) :=
  if types then TypeInstantiation.substituteTypes g es roots else substituteTerms g es roots

def occurrenceValue (name : Name) (ty : Id) (earlier : Array Bool) : TermKey → Bool
  | .free n t => decide (n = name ∧ t = ty)
  | .app f x => earlier[f]?.getD true || earlier[x]?.getD true
  | .lam _ body => earlier[body]?.getD true
  | .const .. | .bound .. => false

def scanOccurrences (name : Name) (ty : Id) : Array Bool → List TermNode → Array Bool
  | earlier, [] => earlier
  | earlier, n :: rest => scanOccurrences name ty (earlier.push (occurrenceValue name ty earlier n.key)) rest

/-- Cache free-variable occurrence information once per graph, across all
hypotheses of an ABS. The key contains both name and canonical type handle. -/
def occurrences (g : Graph) (name : Name) (ty : Id) : Array Bool :=
  scanOccurrences name ty #[] g.terms.toList

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
