/* Sorts above Prop in the Aczel model of Lean.
 *
 * leanNext S is the intersection of the raw universes that have S as a
 * member, taken inside one of them, chosen:
 *   leanNext S = { y in rawUniv(choice R. S in rawUniv R) |
 *                  all R. S in rawUniv R -> y in rawUniv R }.
 * Sort 0 is two and Sort (n+1) = leanNext (Sort n). Every rawUniv is closed
 * under the set operations, so leanNext S is too, for any S; S belongs to
 * leanNext S as soon as one raw universe contains S. The universe of a base
 * (isUnivBase) is nonempty, hence contains two, so leanNext two contains
 * Prop.
 *
 * The definition needs the universe axioms: a foundation without them (the
 * finitary profile) has no sort above Prop, and a question that mentions one
 * cannot be built there. Only definitions are added; no axiom.
 *
 * Classification: untrusted source adapter. These are definitions of the
 * model, conservative over the foundation; a proof that uses them is checked
 * by the stock kernel. */
#include "definitions/definition.h"
#include "definitions/auxiliary.h"
#include "lean-universes.h"
#include "symbols.h"

#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})

/* leanNext X. Under the choice binder and the outer binder of select, the
 * argument X is lifted once; under the inner binder of all, twice. */
static Symbol build_next(DefinitionState *s) {
#define S(key) definition_symbol(s,key)
  Symbol in=S("set.In"),lift=S("context.Lift"),bvar=S("context.Bvar0");
  Symbol all_impl=S("quant.AllImpl"),choice=S("quant.Choice");
  Symbol raw=S("universe.RawUniv"),select=require_select(s);
#undef S
  const DefinitionExpr *b=R(bvar);
  const DefinitionExpr *family=A(in,U(lift,R(X)),U(raw,b));
  const DefinitionExpr *ambient=U(raw,U(choice,family));
  const DefinitionExpr *inner=A(in,U(lift,U(lift,R(X))),U(raw,b));
  const DefinitionExpr *every=A(all_impl,inner,A(in,U(lift,b),U(raw,b)));
  return definition_expression(s,A(select,ambient,every));
}
Symbol require_lean_next(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.Next.v1","leanNext",1,0,build_next,NULL};
  return definition_require(s,&r);
}
