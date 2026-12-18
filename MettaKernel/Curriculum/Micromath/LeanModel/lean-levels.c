/* Universe levels and the sorts of the Lean model.
 *
 * A level denotes a natural number, a finite ordinal of the set theory: zero
 * is the empty set, succ is the successor, max is the union, and
 *   leanImax A B = ite(B = 0, 0, A u B).
 * The sort of level N is defined by natural recursion from Prop:
 *   leanSortOf N = naturalRecursion((two, N), (p, v). leanNext v),
 * so that leanSortOf 0 = two and leanSortOf (n+1) = leanNext (leanSortOf n).
 * This recursion is the only definition of the universe hierarchy; a closed
 * level is the same recursion at a numeral.
 *
 * With finitely many raw universes the next sort of the top one is no
 * universe, so a question about a level-polymorphic declaration assumes
 *   leanChain N = all m. m in N -> leanSortOf m in leanNext (leanSortOf m)
 * for a bound N of its levels.
 *
 * The sorts need the universe axioms (leanNext); the levels alone do not.
 * Only definitions are added; no axiom.
 *
 * Classification: untrusted source adapter. These are definitions of the
 * model, conservative over the foundation; a proof that uses them is checked
 * by the stock kernel. */
#include "definitions/definition.h"
#include "definitions/auxiliary.h"
#include "definitions/set-theory.h"
#include "lean-universes.h"
#include "lean-levels.h"
#include "symbols.h"

#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define S(key) definition_symbol(s,key)

static Symbol build_imax(DefinitionState *s) {
  Symbol ite=S("ite.Ite"),eq=S("eq.Eq"),zero=S("bool.False"),join=S("set.Union2"),pair=S("bool.Pair");
  return definition_expression(s,A(ite,A(eq,R(Y),R(zero)),A(pair,R(zero),A(join,R(X),R(Y)))));
}
Symbol require_lean_imax(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.Imax.v1","leanImax",2,0,build_imax,NULL};
  return definition_require(s,&r);
}

/* The step receives the pair (predecessor, previous sort) as its bound
 * variable. */
static Symbol build_sort_of(DefinitionState *s) {
  Symbol recursion=require_natural_recursion(s),next=require_lean_next(s);
  Symbol pair=S("bool.Pair"),p1=S("bool.P1"),two=S("set.Two"),bvar=S("context.Bvar0");
  return definition_expression(s,A(recursion,A(pair,R(two),R(X)),U(next,U(p1,R(bvar)))));
}
Symbol require_lean_sort_of(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.SortOf.v1","leanSortOf",1,0,build_sort_of,NULL};
  return definition_require(s,&r);
}

/* Under the binder of allImpl, the argument is lifted once. */
static Symbol build_chain(DefinitionState *s) {
  Symbol all_impl=S("quant.AllImpl"),in=S("set.In"),lift=S("context.Lift"),bvar=S("context.Bvar0");
  Symbol sort_of=require_lean_sort_of(s),next=require_lean_next(s);
  const DefinitionExpr *b=R(bvar);
  return definition_expression(s,A(all_impl,A(in,b,U(lift,R(X))),A(in,U(sort_of,b),U(next,U(sort_of,b)))));
}
Symbol require_lean_chain(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.Chain.v1","leanChain",1,0,build_chain,NULL};
  return definition_require(s,&r);
}

/* Parameter i of n, as a chain of projections of X: the packing of a law's
 * parameters, and of a declaration's level parameters. Each projection is
 * applied diagonally, p(t,t), as the Lean templates' chains are. */
Symbol lean_param(DefinitionState *s,unsigned i,unsigned n) {
  Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
  Symbol t=X;
  unsigned lo=0,hi=n;
  while (hi-lo>1) {
    unsigned mid=lo+(hi-lo)/2;
    if (i<mid) { t=definition_term(s,p0,t,t); hi=mid; }
    else { t=definition_term(s,p1,t,t); lo=mid; }
  }
  return t;
}

/* The level operations: imax, and the natural numbers with their successor.
 * A question that mentions a level defines all of them, so that its dump has
 * the whole level calculus. */
void require_lean_levels(DefinitionState *s) {
  require_lean_imax(s); require_natural(s); require_successor(s);
}

/* The sorts at a level and the chain, for a question that mentions a sort
 * above Prop (needs the universe axioms). */
void require_lean_sorts(DefinitionState *s) {
  require_lean_levels(s); require_lean_sort_of(s); require_lean_chain(s);
}
