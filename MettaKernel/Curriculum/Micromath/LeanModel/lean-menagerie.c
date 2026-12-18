/* The menagerie of inductive types in the Aczel model of Lean.
 *
 * Inductive blocks are translated into a fixed collection of type operators
 * (Carneiro, The Type Theory of Lean, section 5.1). These are the ones a
 * block without recursive arguments needs:
 *   leanTrunc A        = { false | x in A }                    the truncation
 *   leanSum A B        = { (false,x) | x in A } u { (true,y) | y in B }
 *   leanSigma A (x. B) = union over x in A of { (x,y) | y in B }
 * The unit type is true = {false} and the empty type is false. A truncation
 * is a proposition: true when A is inhabited and false otherwise, and its
 * only proof is false, as for every proposition. The dependent pairs are the
 * same set as the abstraction of their family: in this model a function is
 * the set of its argument-result edges.
 *
 * Only definitions are added; no axiom.
 *
 * Classification: untrusted source adapter. These are definitions of the
 * model, conservative over the foundation; a proof that uses them is checked
 * by the stock kernel. */
#include "definitions/definition.h"
#include "definitions/auxiliary.h"
#include "lean-menagerie.h"
#include "symbols.h"

#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define S(key) definition_symbol(s,key)

static Symbol build_trunc(DefinitionState *s) {
  return definition_expression(s,A(S("set.Image"),R(X),R(S("bool.False"))));
}
Symbol require_lean_trunc(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.Trunc.v1","leanTrunc",1,0,build_trunc,NULL};
  return definition_require(s,&r);
}

/* Under the image binder the element is bvar0; the tag is a constant. */
static Symbol build_sum(DefinitionState *s) {
  Symbol image=S("set.Image"),pair=S("bool.Pair"),b=S("context.Bvar0");
  const DefinitionExpr *left=A(image,R(X),A(pair,R(S("bool.False")),R(b)));
  const DefinitionExpr *right=A(image,R(Y),A(pair,R(S("bool.True")),R(b)));
  return definition_expression(s,A(S("set.Union2"),left,right));
}
Symbol require_lean_sum(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.Sum.v1","leanSum",2,0,build_sum,NULL};
  return definition_require(s,&r);
}

/* Y is the family under the outer binder; under the image binder the first
 * component is that binder, lifted, and the second is bvar0. */
static Symbol build_sigma(DefinitionState *s) {
  Symbol pair=S("bool.Pair"),b=S("context.Bvar0");
  const DefinitionExpr *edges=A(S("set.Image"),R(Y),A(pair,U(S("context.Lift"),R(b)),R(b)));
  return definition_expression(s,A(S("set.Iunion"),R(X),edges));
}
Symbol require_lean_sigma(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.Sigma.v1","leanSigma",2,2,build_sigma,NULL};
  return definition_require(s,&r);
}
