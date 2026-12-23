/* Statements of the laws of the Aczel interpretation, as Micromath
 * definitions: one per LeanLogic rule and per context-substitution step, and
 * the rules of the menagerie of inductive types (lean-menagerie.c).
 *
 * Every law has the shape true = law(X,Y). Its parameters are packed into X as
 * a balanced tree of pairs: parameter i of n is reached from X through p0/p1,
 * splitting [lo,hi) at lo+(hi-lo)/2. The compiler in
 * Mettapedia.Languages.Micromath.LeanModel builds the same trees and checks
 * each proved law against its own copy before using it. Constants that carry
 * meaning (true, two, bvar0) occur as themselves, never as parameters.
 *
 * A judgment Γ ⊢ e ≡ e' : T is read as impl(G, and(eq(e,e'), in(e,T))) and,
 * when only the equation is needed, as impl(G, eq(e,e')). G is the context
 * predicate: true for the empty context, and(in(bvar0, lift A), lift G) for A::Γ.
 * Truth values in Micromath form a Boolean algebra larger than {false,true},
 * and a premise under a binder only says something where G is rounded. The
 * binder laws therefore conclude under round(G); since every context predicate
 * is a proposition, round(G) = G follows from the four rounding laws below.
 * Only definitions are added; no axiom.
 *
 * Classification: untrusted source adapter. These statements belong to the
 * untrusted proof producer prove-lean-laws.c: a statement enters a proof as
 * fresh definitions, never a challenge, and the stock kernel checks every proof
 * that uses it. (With LEAN_LAW_BUILDER, one law becomes its own challenge so
 * that a proof of that law alone can be checked.) Acceptance by stock Micromath
 * on each run establishes that each emitted proof is valid. It does NOT
 * establish that the compiler is correct; that needs a theorem about the
 * compiler. */
#include <string.h>
#include "definitions/definition.h"
#include "definitions/auxiliary.h"
#include "lean-model.h"
#include "lean-laws.h"
#include "lean-universes.h"
#include "lean-menagerie.h"
#include "lean-levels.h"
#include "definitions/set-theory.h"
#include "symbols.h"

typedef struct {
  Symbol in,eq,and_,impl,pair,p0,p1,bvar,lift,comp,all,let,two,truth,falsity,id,round,app,lam,pi;
} Ops;
static Ops ops(DefinitionState *s) {
#define S(key) definition_symbol(s,key)
  return (Ops){S("set.In"),S("eq.Eq"),S("bool.And"),S("bool.Impl"),S("bool.Pair"),S("bool.P0"),
    S("bool.P1"),S("context.Bvar0"),S("context.Lift"),S("context.Comp"),S("quant.All"),
    S("context.Let"),S("set.Two"),S("bool.True"),S("bool.False"),S("context.Id"),S("ite.RoundBool"),
    require_lean_app(s),require_lean_lam(s),require_lean_pi(s)};
#undef S
}

typedef struct { DefinitionState *s; Ops o; Symbol p[8]; } L;
static L start(DefinitionState *s,unsigned n) {
  L l={s,ops(s),{0}};
  for (unsigned i=0;i<n;++i) l.p[i]=lean_param(s,i,n);
  return l;
}
static Symbol T2(L *l,Symbol f,Symbol a,Symbol b) { return definition_term(l->s,f,a,b); }
/* A unary operation applied diagonally, f(a,a): the term the Lean templates
 * denote. (definition_unary reads f(X) as f itself.) */
static Symbol T1(L *l,Symbol f,Symbol a) { return definition_term(l->s,f,a,a); }
#define IMP(a,b) T2(&l,l.o.impl,a,b)
#define AND(a,b) T2(&l,l.o.and_,a,b)
#define EQ(a,b) T2(&l,l.o.eq,a,b)
#define IN(a,b) T2(&l,l.o.in,a,b)
#define LIFT(a) T1(&l,l.o.lift,a)
#define ALL(a) T1(&l,l.o.all,a)
#define ROUND(a) T1(&l,l.o.round,a)
#define COMP(a,b) T2(&l,l.o.comp,a,b)
#define PAIR(a,b) T2(&l,l.o.pair,a,b)
#define APP(a,b) T2(&l,l.o.app,a,b)
#define LAM(a,b) T2(&l,l.o.lam,a,b)
#define PI(a,b) T2(&l,l.o.pi,a,b)
#define LET(a,b) T2(&l,l.o.let,a,b)
#define BV l.o.bvar
#define TRUTH l.o.truth
#define TWO l.o.two
/* The proof of every proposition, and the empty type. */
#define FALSE_ l.o.falsity
/* The full reading and the equation reading of a judgment under G. */
#define FULL(g,a,b,t) IMP(g,AND(EQ(a,b),IN(a,t)))
#define EQN(g,a,b) IMP(g,EQ(a,b))
/* The context predicate one binder deeper. */
#define UNDER(g,a) AND(IN(BV,LIFT(a)),LIFT(g))
/* The next sort: only the universe laws use it, so only they need the
 * universe axioms. */
#define NEXT(a) T1(&l,require_lean_next(l.s),a)
/* The menagerie of inductive types: truncation, sum and dependent pair. */
#define TRUNC(a) T1(&l,require_lean_trunc(l.s),a)
#define SUM(a,b) T2(&l,require_lean_sum(l.s),a,b)
#define SIGMA(a,b) T2(&l,require_lean_sigma(l.s),a,b)
/* A proposition P holds under G: false, the proof of every proposition, is
 * a member of P. */
#define HOLDS(g,p) FULL(g,FALSE_,FALSE_,p)

/* Rule laws. Parameter names follow LeanLogic's rules. */
static Symbol eq_refl(DefinitionState *s) { /* G, a */
  L l=start(s,2); Symbol g=l.p[0],a=l.p[1];
  return EQN(g,a,a);
}
static Symbol var_zero(DefinitionState *s) { /* A, G: the head of A::Γ */
  L l=start(s,2); Symbol a=l.p[0],g=l.p[1];
  return IMP(AND(IN(BV,LIFT(a)),g),AND(EQ(BV,BV),IN(BV,LIFT(a))));
}
static Symbol weaken_guard(DefinitionState *s) { /* H, G, P */
  L l=start(s,3); Symbol h=l.p[0],g=l.p[1],p=l.p[2];
  return IMP(IMP(g,p),IMP(AND(h,g),p));
}
/* Weakening of a reading by one binder, whose domain H states: the context
 * predicate is and(H, lift G), as below a binder, and every term is weakened. */
static Symbol weak_r(DefinitionState *s) { /* G, e, e', T, H */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],b=l.p[2],t=l.p[3],h=l.p[4];
  return IMP(LIFT(FULL(g,a,b,t)),FULL(AND(h,LIFT(g)),LIFT(a),LIFT(b),LIFT(t)));
}
static Symbol weak_e(DefinitionState *s) { /* G, e, e', H */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],h=l.p[3];
  return IMP(LIFT(EQN(g,a,b)),EQN(AND(h,LIFT(g)),LIFT(a),LIFT(b)));
}
static Symbol lam_refl(DefinitionState *s) { /* G, A, b, B */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],bt=l.p[3];
  Symbol body=ALL(IMP(UNDER(g,a),AND(EQ(b,b),IN(b,bt))));
  Symbol f=LAM(a,b);
  return IMP(body,FULL(ROUND(g),f,f,PI(a,bt)));
}
static Symbol pi_refl_prop(DefinitionState *s) { /* G, A, B */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  Symbol body=ALL(IMP(UNDER(g,a),AND(EQ(b,b),IN(b,TWO))));
  Symbol p=PI(a,b);
  return IMP(body,FULL(ROUND(g),p,p,TWO));
}
static Symbol conv_full(DefinitionState *s) { /* G, A, A', e, e' */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],a2=l.p[2],e=l.p[3],e2=l.p[4];
  return IMP(EQN(g,a,a2),IMP(FULL(g,e,e2,a),FULL(g,e,e2,a2)));
}
static Symbol app_full(DefinitionState *s) { /* G, f, f', A, B, a, a' */
  L l=start(s,7); Symbol g=l.p[0],f=l.p[1],f2=l.p[2],a=l.p[3],b=l.p[4],x=l.p[5],x2=l.p[6];
  Symbol fx=APP(f,x);
  return IMP(FULL(g,f,f2,PI(a,b)),IMP(FULL(g,x,x2,a),FULL(g,fx,APP(f2,x2),LET(x,b))));
}
static Symbol cited(DefinitionState *s) { /* G, c, T: a closed typing under any context */
  L l=start(s,3); Symbol g=l.p[0],c=l.p[1],t=l.p[2];
  return IMP(IN(c,t),FULL(g,c,c,t));
}
static Symbol root(DefinitionState *s) { /* a, T: the empty context */
  L l=start(s,2); Symbol a=l.p[0],t=l.p[1];
  return IMP(FULL(TRUTH,a,a,t),IN(a,t));
}

/* Beta: the argument's typing gives the reduction; the body's typing under the
 * binder gives the reduct's type. */
static Symbol beta_e(DefinitionState *s) { /* G, A, e, a */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],e=l.p[2],x=l.p[3];
  return IMP(FULL(g,x,x,a),EQN(g,APP(LAM(a,e),x),LET(x,e)));
}
/* A function that equals an abstraction under the substitution S, applied to a:
 * the argument joins the substitution of the body. */
static Symbol beta_step(DefinitionState *s) { /* G, f, A, e, S, a */
  L l=start(s,6); Symbol g=l.p[0],f=l.p[1],a=l.p[2],e=l.p[3],m=l.p[4],x=l.p[5];
  return IMP(EQN(g,f,COMP(LAM(a,e),m)),IMP(FULL(g,x,x,COMP(a,m)),EQN(g,APP(f,x),COMP(e,PAIR(x,m)))));
}
static Symbol beta_r(DefinitionState *s) { /* G, A, e, B, a */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],e=l.p[2],bt=l.p[3],x=l.p[4];
  Symbol body=ALL(IMP(UNDER(g,a),AND(EQ(e,e),IN(e,bt))));
  Symbol r=ROUND(g);
  return IMP(body,IMP(FULL(r,x,x,a),FULL(r,APP(LAM(a,e),x),LET(x,e),LET(x,bt))));
}
/* Eta: a function is the abstraction of its applications. */
static Symbol eta_e(DefinitionState *s) { /* G, f, A, B */
  L l=start(s,4); Symbol g=l.p[0],f=l.p[1],a=l.p[2],bt=l.p[3];
  return IMP(FULL(g,f,f,PI(a,bt)),EQN(g,LAM(a,APP(LIFT(f),BV)),f));
}
static Symbol eta_r(DefinitionState *s) { /* G, f, A, B */
  L l=start(s,4); Symbol g=l.p[0],f=l.p[1],a=l.p[2],bt=l.p[3];
  return IMP(FULL(g,f,f,PI(a,bt)),FULL(g,LAM(a,APP(LIFT(f),BV)),f,PI(a,bt)));
}
/* Proof irrelevance. */
static Symbol irrel_e(DefinitionState *s) { /* G, p, h, h' */
  L l=start(s,4); Symbol g=l.p[0],p=l.p[1],h=l.p[2],k=l.p[3];
  return IMP(FULL(g,p,p,TWO),IMP(FULL(g,h,h,p),IMP(FULL(g,k,k,p),EQN(g,h,k))));
}
static Symbol irrel_r(DefinitionState *s) { /* G, p, h, h' */
  L l=start(s,4); Symbol g=l.p[0],p=l.p[1],h=l.p[2],k=l.p[3];
  return IMP(FULL(g,p,p,TWO),IMP(FULL(g,h,h,p),IMP(FULL(g,k,k,p),FULL(g,h,k,p))));
}
/* Equality: symmetry and transitivity. */
static Symbol symm_e(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(EQN(g,a,b),EQN(g,b,a));
}
static Symbol symm_r(DefinitionState *s) { /* G, a, b, T */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],t=l.p[3];
  return IMP(FULL(g,a,b,t),FULL(g,b,a,t));
}
static Symbol trans_e(DefinitionState *s) { /* G, a, b, c */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],c=l.p[3];
  return IMP(EQN(g,a,b),IMP(EQN(g,b,c),EQN(g,a,c)));
}
static Symbol trans_r(DefinitionState *s) { /* G, a, b, c, T */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],b=l.p[2],c=l.p[3],t=l.p[4];
  return IMP(FULL(g,a,b,t),IMP(EQN(g,b,c),FULL(g,a,c,t)));
}
/* Congruence of application, and of abstraction and product over the domain. */
static Symbol app_e(DefinitionState *s) { /* G, f, f', a, a' */
  L l=start(s,5); Symbol g=l.p[0],f=l.p[1],f2=l.p[2],x=l.p[3],x2=l.p[4];
  return IMP(EQN(g,f,f2),IMP(EQN(g,x,x2),EQN(g,APP(f,x),APP(f2,x2))));
}
static Symbol lam_e(DefinitionState *s) { /* G, A, A', b, b' */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],a2=l.p[2],b=l.p[3],b2=l.p[4];
  Symbol r=ROUND(g);
  return IMP(EQN(r,a,a2),IMP(ALL(IMP(UNDER(g,a),EQ(b,b2))),EQN(r,LAM(a,b),LAM(a2,b2))));
}
static Symbol lam_r(DefinitionState *s) { /* G, A, A', b, b', B */
  L l=start(s,6); Symbol g=l.p[0],a=l.p[1],a2=l.p[2],b=l.p[3],b2=l.p[4],bt=l.p[5];
  Symbol r=ROUND(g);
  return IMP(EQN(r,a,a2),IMP(ALL(IMP(UNDER(g,a),AND(EQ(b,b2),IN(b,bt)))),FULL(r,LAM(a,b),LAM(a2,b2),PI(a,bt))));
}
static Symbol pi_e(DefinitionState *s) { /* G, A, A', B, B' */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],a2=l.p[2],b=l.p[3],b2=l.p[4];
  Symbol r=ROUND(g);
  return IMP(EQN(r,a,a2),IMP(ALL(IMP(UNDER(g,a),EQ(b,b2))),EQN(r,PI(a,b),PI(a2,b2))));
}
static Symbol pi_r_prop(DefinitionState *s) { /* G, A, A', B, B' */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],a2=l.p[2],b=l.p[3],b2=l.p[4];
  Symbol r=ROUND(g);
  return IMP(EQN(r,a,a2),IMP(ALL(IMP(UNDER(g,a),AND(EQ(b,b2),IN(b,TWO)))),FULL(r,PI(a,b),PI(a2,b2),TWO)));
}

/* Sorts above Prop. Sort 1 = next(two) contains Prop; a product whose
 * domain and fibres lie in a universe next(S) lies in it (under the binder
 * the universe is weakened, so that it is the same set); a member of T lies
 * in next(S) when T does. */

/* Inductive types without recursive arguments (Carneiro, The Type Theory of
 * Lean, section 5.1). A block's skeleton is the sum of its constructors'
 * telescopes, each a chain of dependent pairs ending in the unit type true;
 * the sum of no constructors is the empty type false. A proposition with
 * small elimination is the truncation of its skeleton. Its constructors and
 * recursor are proofs, so they denote false, and their typings say that
 * certain propositions hold. Eliminating into a proposition only needs the
 * motive at the proof false: c(false) below, with c the motive. */
static Symbol trunc_form(DefinitionState *s) { /* G, A */
  L l=start(s,2); Symbol g=l.p[0],a=l.p[1];
  return FULL(g,TRUNC(a),TRUNC(a),TWO);
}
static Symbol trunc_intro(DefinitionState *s) { /* G, e, A */
  L l=start(s,3); Symbol g=l.p[0],e=l.p[1],a=l.p[2];
  return IMP(FULL(g,e,e,a),HOLDS(g,TRUNC(a)));
}
static Symbol trunc_elim(DefinitionState *s) { /* G, A, c, t */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],c=l.p[2],t=l.p[3];
  return IMP(FULL(g,t,t,TRUNC(a)),IMP(HOLDS(g,PI(a,APP(LIFT(c),FALSE_))),HOLDS(g,APP(c,t))));
}
static Symbol sum_inl(DefinitionState *s) { /* G, e, A, B */
  L l=start(s,4); Symbol g=l.p[0],e=l.p[1],a=l.p[2],b=l.p[3];
  Symbol v=PAIR(FALSE_,e);
  return IMP(FULL(g,e,e,a),FULL(g,v,v,SUM(a,b)));
}
static Symbol sum_inr(DefinitionState *s) { /* G, e, A, B */
  L l=start(s,4); Symbol g=l.p[0],e=l.p[1],a=l.p[2],b=l.p[3];
  Symbol v=PAIR(TRUTH,e);
  return IMP(FULL(g,e,e,b),FULL(g,v,v,SUM(a,b)));
}
static Symbol sigma_pair(DefinitionState *s) { /* G, x, y, A, B */
  L l=start(s,5); Symbol g=l.p[0],x=l.p[1],y=l.p[2],a=l.p[3],b=l.p[4];
  Symbol v=PAIR(x,y);
  return IMP(FULL(g,x,x,a),IMP(FULL(g,y,y,LET(x,b)),FULL(g,v,v,SIGMA(a,b))));
}
static Symbol unit_intro(DefinitionState *s) { /* G */
  L l=start(s,1); Symbol g=l.p[0];
  return HOLDS(g,TRUTH);
}
static Symbol pi_sum(DefinitionState *s) { /* G, A, B, c */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],c=l.p[3];
  Symbol q=APP(LIFT(c),FALSE_);
  return IMP(HOLDS(g,PI(a,q)),IMP(HOLDS(g,PI(b,q)),HOLDS(g,PI(SUM(a,b),q))));
}
static Symbol pi_sigma(DefinitionState *s) { /* G, A, B, c */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],c=l.p[3];
  return IMP(HOLDS(g,PI(a,PI(b,APP(LIFT(LIFT(c)),FALSE_)))),HOLDS(g,PI(SIGMA(a,b),APP(LIFT(c),FALSE_))));
}
static Symbol pi_const(DefinitionState *s) { /* G, A, c */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],c=l.p[2];
  return IMP(HOLDS(g,APP(c,FALSE_)),HOLDS(g,PI(a,APP(LIFT(c),FALSE_))));
}
static Symbol pi_empty(DefinitionState *s) { /* G, B */
  L l=start(s,2); Symbol g=l.p[0],b=l.p[1];
  return HOLDS(g,PI(FALSE_,b));
}
/* Abstraction of a proof: a product holds when its fibre holds under the
 * binder. */
static Symbol pi_false(DefinitionState *s) { /* G, A, B */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  Symbol body=ALL(IMP(UNDER(g,a),AND(EQ(FALSE_,FALSE_),IN(FALSE_,b))));
  return IMP(body,HOLDS(ROUND(g),PI(a,b)));
}
/* A proposition with a proof holds. */
static Symbol inhabited(DefinitionState *s) { /* G, P, h */
  L l=start(s,3); Symbol g=l.p[0],p=l.p[1],h=l.p[2];
  return IMP(FULL(g,p,p,TWO),IMP(FULL(g,h,h,p),HOLDS(g,p)));
}

/* Large elimination of a proposition with at most one constructor, whose
 * fields are propositions: a member of a truncation is false, and the
 * truncation then holds; a truncated sum whose right summand is empty holds
 * when its left summand does; a truncated dependent pair over a proposition
 * says that the proposition holds and that the family holds at false. */
static Symbol trunc_only_false(DefinitionState *s) { /* G, A, t */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],t=l.p[2];
  return IMP(FULL(g,t,t,TRUNC(a)),EQN(g,t,FALSE_));
}
static Symbol trunc_holds(DefinitionState *s) { /* G, A, t */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],t=l.p[2];
  return IMP(FULL(g,t,t,TRUNC(a)),HOLDS(g,TRUNC(a)));
}
static Symbol trunc_sum_false(DefinitionState *s) { /* G, A */
  L l=start(s,2); Symbol g=l.p[0],a=l.p[1];
  return IMP(HOLDS(g,TRUNC(SUM(a,FALSE_))),HOLDS(g,TRUNC(a)));
}
static Symbol trunc_sigma_prop(DefinitionState *s) { /* G, F, B */
  L l=start(s,3); Symbol g=l.p[0],f=l.p[1],b=l.p[2];
  return IMP(FULL(g,f,f,TWO),IMP(HOLDS(g,TRUNC(SIGMA(f,b))),HOLDS(g,f)));
}
/* The truncation of the empty type has no member: anything follows. */
static Symbol trunc_false_absurd(DefinitionState *s) { /* G, x, T */
  L l=start(s,3); Symbol g=l.p[0],x=l.p[1],t=l.p[2];
  return IMP(HOLDS(g,TRUNC(FALSE_)),FULL(g,x,x,t));
}
static Symbol trunc_sigma_next(DefinitionState *s) { /* G, F, B */
  L l=start(s,3); Symbol g=l.p[0],f=l.p[1],b=l.p[2];
  return IMP(FULL(g,f,f,TWO),IMP(HOLDS(g,TRUNC(SIGMA(f,b))),HOLDS(g,TRUNC(LET(FALSE_,b)))));
}

/* Equational laws, stated as truths of eq. */
static Symbol imp_true(DefinitionState *s) { /* a */
  L l=start(s,1); Symbol a=l.p[0];
  return EQ(IMP(TRUTH,a),a);
}
static Symbol all_true(DefinitionState *s) {
  L l=start(s,1); (void)l.p[0];
  return EQ(ALL(TRUTH),TRUTH);
}
static Symbol lift_true(DefinitionState *s) {
  L l=start(s,1); (void)l.p[0];
  return EQ(LIFT(TRUTH),TRUTH);
}
static Symbol lift_imp(DefinitionState *s) { /* a, b */
  L l=start(s,2); Symbol a=l.p[0],b=l.p[1];
  return EQ(LIFT(IMP(a,b)),IMP(LIFT(a),LIFT(b)));
}
/* Rounding: every context predicate is a proposition. */
static Symbol round_true(DefinitionState *s) {
  L l=start(s,1); (void)l.p[0];
  return EQ(ROUND(TRUTH),TRUTH);
}
static Symbol round_and(DefinitionState *s) { /* a, b */
  L l=start(s,2); Symbol a=l.p[0],b=l.p[1];
  return EQ(ROUND(AND(a,b)),AND(ROUND(a),ROUND(b)));
}
static Symbol round_in(DefinitionState *s) { /* a, b */
  L l=start(s,2); Symbol a=l.p[0],b=l.p[1];
  return EQ(ROUND(IN(a,b)),IN(a,b));
}
static Symbol round_lift(DefinitionState *s) { /* g */
  L l=start(s,1); Symbol g=l.p[0];
  return EQ(ROUND(LIFT(g)),LIFT(ROUND(g)));
}
/* Context substitution. A binding argument moves under pair(bvar0, lift S). */
static Symbol comp_two(DefinitionState *s) { /* S */
  L l=start(s,1); Symbol e=l.p[0];
  return EQ(COMP(TWO,e),TWO);
}
static Symbol comp_app(DefinitionState *s) { /* f, a, S */
  L l=start(s,3); Symbol f=l.p[0],a=l.p[1],e=l.p[2];
  return EQ(COMP(APP(f,a),e),APP(COMP(f,e),COMP(a,e)));
}
#define BINDER_LAW(name,OP) \
  static Symbol name(DefinitionState *s) { /* A, b, S */ \
    L l=start(s,3); Symbol a=l.p[0],b=l.p[1],e=l.p[2]; \
    return EQ(COMP(OP(a,b),e),OP(COMP(a,e),COMP(b,PAIR(BV,LIFT(e))))); \
  }
BINDER_LAW(comp_lam,LAM)
BINDER_LAW(comp_pi,PI)
static Symbol app_false(DefinitionState *s) { /* a: a proof applied is a proof */
  L l=start(s,1); Symbol a=l.p[0];
  return EQ(APP(FALSE_,a),FALSE_);
}
static Symbol comp_false(DefinitionState *s) { /* S */
  L l=start(s,1); Symbol e=l.p[0];
  return EQ(COMP(FALSE_,e),FALSE_);
}
static Symbol comp_true(DefinitionState *s) { /* S */
  L l=start(s,1); Symbol e=l.p[0];
  return EQ(COMP(TRUTH,e),TRUTH);
}
static Symbol comp_trunc(DefinitionState *s) { /* A, S */
  L l=start(s,2); Symbol a=l.p[0],e=l.p[1];
  return EQ(COMP(TRUNC(a),e),TRUNC(COMP(a,e)));
}
static Symbol comp_sum(DefinitionState *s) { /* A, B, S */
  L l=start(s,3); Symbol a=l.p[0],b=l.p[1],e=l.p[2];
  return EQ(COMP(SUM(a,b),e),SUM(COMP(a,e),COMP(b,e)));
}
BINDER_LAW(comp_sigma,SIGMA)

/* Levels (lean-levels.c): natural numbers. A level fact is read under a
 * guard G, the context predicate with the hypotheses of a case split on the
 * level parameters. Each law mirrors one rule of the level comparison of
 * LeanLogic (zero/successor case split, successor over max, the order, imax),
 * so a certificate of that comparison is compiled rule by rule. */
#define NAT(a) T1(&l,require_natural(l.s),a)
#define SUCC(a) T1(&l,require_successor(l.s),a)
#define JOIN(a,b) T2(&l,definition_symbol(l.s,"set.Union2"),a,b)
#define PRED(a) T1(&l,definition_symbol(l.s,"set.Bigunion"),a)
#define SUBSET(a,b) T2(&l,definition_symbol(l.s,"set.Subset"),a,b)
#define NOT(a) T1(&l,definition_symbol(l.s,"bool.Not"),a)
#define IMAX(a,b) T2(&l,require_lean_imax(l.s),a,b)
#define ZERO FALSE_
#define NONZERO(a) NOT(EQ(a,ZERO))
/* Sorts at a level: the recursion from Prop (needs the universe axioms). */
#define SORTOF(a) T1(&l,require_lean_sort_of(l.s),a)
#define CHAIN(a) T1(&l,require_lean_chain(l.s),a)

static Symbol and_head(DefinitionState *s) { /* H, G */
  L l=start(s,2); Symbol h=l.p[0],g=l.p[1];
  return IMP(AND(h,g),h);
}
static Symbol lvl_nat_zero(DefinitionState *s) { /* G */
  L l=start(s,1); Symbol g=l.p[0];
  return IMP(g,NAT(ZERO));
}
static Symbol lvl_nat_succ(DefinitionState *s) { /* G, a */
  L l=start(s,2); Symbol g=l.p[0],a=l.p[1];
  return IMP(IMP(g,NAT(a)),IMP(g,NAT(SUCC(a))));
}
static Symbol lvl_nat_join(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NAT(a)),IMP(IMP(g,NAT(b)),IMP(g,NAT(JOIN(a,b)))));
}
static Symbol lvl_nat_imax(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NAT(a)),IMP(IMP(g,NAT(b)),IMP(g,NAT(IMAX(a,b)))));
}
static Symbol lvl_nat_pred(DefinitionState *s) { /* G, a */
  L l=start(s,2); Symbol g=l.p[0],a=l.p[1];
  return IMP(IMP(g,NAT(a)),IMP(g,NAT(PRED(a))));
}
static Symbol lvl_fork(DefinitionState *s) { /* G, a, P: zero, or the successor of its predecessor */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],p=l.p[2];
  return IMP(IMP(g,NAT(a)),IMP(IMP(AND(EQ(a,ZERO),g),p),IMP(IMP(AND(EQ(a,SUCC(PRED(a))),g),p),IMP(g,p))));
}
static Symbol lvl_succ_ne(DefinitionState *s) { /* G, a */
  L l=start(s,2); Symbol g=l.p[0],a=l.p[1];
  return IMP(g,NONZERO(SUCC(a)));
}
static Symbol lvl_join_ne_l(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NONZERO(a)),IMP(g,NONZERO(JOIN(a,b))));
}
static Symbol lvl_join_ne_r(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NONZERO(b)),IMP(g,NONZERO(JOIN(a,b))));
}
static Symbol lvl_join_zero(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(EQN(g,a,ZERO),IMP(EQN(g,b,ZERO),EQN(g,JOIN(a,b),ZERO)));
}
static Symbol lvl_ne_rewrite(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(EQN(g,a,b),IMP(IMP(g,NONZERO(b)),IMP(g,NONZERO(a))));
}
static Symbol lvl_succ_join(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NAT(a)),IMP(IMP(g,NAT(b)),EQN(g,SUCC(JOIN(a,b)),JOIN(SUCC(a),SUCC(b)))));
}
static Symbol lvl_imax_zero(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(EQN(g,b,ZERO),EQN(g,IMAX(a,b),ZERO));
}
static Symbol lvl_imax_pos(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NONZERO(b)),EQN(g,IMAX(a,b),JOIN(a,b)));
}
static Symbol lvl_le_base(DefinitionState *s) { /* G, a */
  L l=start(s,2); Symbol g=l.p[0],a=l.p[1];
  return IMP(g,SUBSET(ZERO,a));
}
static Symbol lvl_le_refl(DefinitionState *s) { /* G, a */
  L l=start(s,2); Symbol g=l.p[0],a=l.p[1];
  return IMP(g,SUBSET(a,a));
}
static Symbol lvl_le_succ(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NAT(a)),IMP(IMP(g,NAT(b)),IMP(IMP(g,SUBSET(a,b)),IMP(g,SUBSET(SUCC(a),SUCC(b))))));
}
static Symbol lvl_le_raise(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,SUBSET(a,b)),IMP(g,SUBSET(a,SUCC(b))));
}
static Symbol lvl_le_join(DefinitionState *s) { /* G, a, b, c */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],c=l.p[3];
  return IMP(IMP(g,SUBSET(a,c)),IMP(IMP(g,SUBSET(b,c)),IMP(g,SUBSET(JOIN(a,b),c))));
}
static Symbol lvl_le_left(DefinitionState *s) { /* G, a, b, c */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],c=l.p[3];
  return IMP(IMP(g,SUBSET(a,b)),IMP(g,SUBSET(a,JOIN(b,c))));
}
static Symbol lvl_le_right(DefinitionState *s) { /* G, a, b, c */
  L l=start(s,4); Symbol g=l.p[0],a=l.p[1],b=l.p[2],c=l.p[3];
  return IMP(IMP(g,SUBSET(a,c)),IMP(g,SUBSET(a,JOIN(b,c))));
}
static Symbol lvl_antisym(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,SUBSET(a,b)),IMP(IMP(g,SUBSET(b,a)),EQN(g,a,b)));
}
static Symbol lvl_le_mem(DefinitionState *s) { /* G, a, b: a below b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NAT(a)),IMP(IMP(g,NAT(b)),IMP(IMP(g,SUBSET(SUCC(a),b)),IMP(g,IN(a,b)))));
}
static Symbol cong_succ(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(EQN(g,a,b),EQN(g,SUCC(a),SUCC(b)));
}
static Symbol cong_pred(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(EQN(g,a,b),EQN(g,PRED(a),PRED(b)));
}
static Symbol cong_join(DefinitionState *s) { /* G, a, a', b, b' */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],a2=l.p[2],b=l.p[3],b2=l.p[4];
  return IMP(EQN(g,a,a2),IMP(EQN(g,b,b2),EQN(g,JOIN(a,b),JOIN(a2,b2))));
}
static Symbol cong_imax(DefinitionState *s) { /* G, a, a', b, b' */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],a2=l.p[2],b=l.p[3],b2=l.p[4];
  return IMP(EQN(g,a,a2),IMP(EQN(g,b,b2),EQN(g,IMAX(a,b),IMAX(a2,b2))));
}

/* Sorts at a level. The chain bounds the levels: below it each sort lies in
 * the next one. */
static Symbol cong_sort(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(EQN(g,a,b),EQN(g,SORTOF(a),SORTOF(b)));
}
static Symbol sort_zero(DefinitionState *s) { /* G */
  L l=start(s,1); Symbol g=l.p[0];
  return EQN(g,SORTOF(ZERO),TWO);
}
static Symbol sort_succ(DefinitionState *s) { /* G, n */
  L l=start(s,2); Symbol g=l.p[0],n=l.p[1];
  return IMP(IMP(g,NAT(n)),EQN(g,SORTOF(SUCC(n)),NEXT(SORTOF(n))));
}
static Symbol chain_mono(DefinitionState *s) { /* G, a, b */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,CHAIN(b)),IMP(IMP(g,SUBSET(a,b)),IMP(g,CHAIN(a))));
}
static Symbol sort_mono(DefinitionState *s) { /* G, a, b: the sorts grow with the level below a chain */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,NAT(a)),IMP(IMP(g,NAT(b)),IMP(IMP(g,SUBSET(a,b)),IMP(IMP(g,CHAIN(b)),IMP(g,SUBSET(SORTOF(a),SORTOF(b)))))));
}
static Symbol sort_in_sort(DefinitionState *s) { /* G, a, N: Sort a : Sort (a+1) below the chain N */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],n=l.p[2];
  return IMP(IMP(g,CHAIN(n)),IMP(IMP(g,NAT(a)),IMP(IMP(g,IN(a,n)),FULL(g,SORTOF(a),SORTOF(a),SORTOF(SUCC(a))))));
}
static Symbol pi_r_sort(DefinitionState *s) { /* G, u, v, A, A', B, B' */
  L l=start(s,7); Symbol g=l.p[0],u=l.p[1],v=l.p[2],a=l.p[3],a2=l.p[4],b=l.p[5],b2=l.p[6];
  Symbol r=ROUND(g);
  return IMP(IMP(r,NAT(u)),IMP(IMP(r,NAT(v)),IMP(IMP(r,CHAIN(JOIN(u,v))),
    IMP(FULL(r,a,a2,SORTOF(u)),IMP(ALL(IMP(UNDER(g,a),AND(EQ(b,b2),IN(b,LIFT(SORTOF(v)))))),
      FULL(r,PI(a,b),PI(a2,b2),SORTOF(IMAX(u,v))))))));
}
/* Substitution through the level operations, and their truth values: each
 * is a pointwise operation of its arguments. */
#define COMP_LAW1(name,OP) \
  static Symbol name(DefinitionState *s) { /* a, S */ \
    L l=start(s,2); Symbol a=l.p[0],e=l.p[1]; \
    return EQ(COMP(OP(a),e),OP(COMP(a,e))); \
  }
#define COMP_LAW2(name,OP) \
  static Symbol name(DefinitionState *s) { /* a, b, S */ \
    L l=start(s,3); Symbol a=l.p[0],b=l.p[1],e=l.p[2]; \
    return EQ(COMP(OP(a,b),e),OP(COMP(a,e),COMP(b,e))); \
  }
COMP_LAW1(comp_succ,SUCC)
COMP_LAW2(comp_join,JOIN)
COMP_LAW2(comp_imax,IMAX)
COMP_LAW1(comp_nat,NAT)
COMP_LAW1(comp_sort,SORTOF)
COMP_LAW1(comp_chain,CHAIN)
static Symbol round_nat(DefinitionState *s) { /* a */
  L l=start(s,1); Symbol a=l.p[0];
  return EQ(ROUND(NAT(a)),NAT(a));
}
static Symbol round_chain(DefinitionState *s) { /* a */
  L l=start(s,1); Symbol a=l.p[0];
  return EQ(ROUND(CHAIN(a)),CHAIN(a));
}
static Symbol lvl_le_rewrite(DefinitionState *s) { /* G, a, a', b, b': the order along equations */
  L l=start(s,5); Symbol g=l.p[0],a=l.p[1],a2=l.p[2],b=l.p[3],b2=l.p[4];
  return IMP(EQN(g,a,a2),IMP(EQN(g,b,b2),IMP(IMP(g,SUBSET(a,b)),IMP(g,SUBSET(a2,b2)))));
}
static Symbol imp_refl(DefinitionState *s) { /* G: a guard gives itself */
  L l=start(s,1); Symbol g=l.p[0];
  return IMP(g,g);
}
static Symbol and_intro(DefinitionState *s) { /* G, a, b: both consequences of a guard */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,a),IMP(IMP(g,b),IMP(g,AND(a,b))));
}
static Symbol imp_trans(DefinitionState *s) { /* G, a, b: a consequence of a consequence */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],b=l.p[2];
  return IMP(IMP(g,a),IMP(IMP(a,b),IMP(g,b)));
}
static Symbol root_guard(DefinitionState *s) { /* G, a, T: a guarded reading gives the guarded typing */
  L l=start(s,3); Symbol g=l.p[0],a=l.p[1],t=l.p[2];
  return IMP(FULL(g,a,a,t),IMP(g,IN(a,t)));
}
static Symbol chain_one(DefinitionState *s) { /* G: Prop lies in the next sort */
  L l=start(s,1); Symbol g=l.p[0];
  return IMP(g,CHAIN(SUCC(ZERO)));
}
static Symbol comp_head(DefinitionState *s) { /* a, S */
  L l=start(s,2); Symbol a=l.p[0],e=l.p[1];
  return EQ(COMP(BV,PAIR(a,e)),a);
}
static Symbol comp_lift_cons(DefinitionState *s) { /* t, a, S */
  L l=start(s,3); Symbol t=l.p[0],a=l.p[1],e=l.p[2];
  return EQ(COMP(LIFT(t),PAIR(a,e)),COMP(t,e));
}
static Symbol comp_lift(DefinitionState *s) { /* t, S */
  L l=start(s,2); Symbol t=l.p[0],e=l.p[1];
  return EQ(COMP(t,LIFT(e)),LIFT(COMP(t,e)));
}
static Symbol comp_forget(DefinitionState *s) { /* t, S: under the constant false a term does not depend on the context */
  L l=start(s,2); Symbol t=l.p[0],e=l.p[1],u=COMP(t,FALSE_);
  return EQ(COMP(u,e),u);
}
static Symbol comp_up(DefinitionState *s) { /* t, S: a weakened term below one more binder */
  L l=start(s,2); Symbol t=l.p[0],e=l.p[1];
  return EQ(COMP(LIFT(t),PAIR(BV,LIFT(e))),LIFT(COMP(t,e)));
}

#define LAW(name,desc,build) {name,desc,{"lean.law." name ".v1",NULL,0,0,build,NULL}}
static const DefinitionChallenge laws[]={
  LAW("eq-refl","Equation reading of a reflexive judgment",eq_refl),
  LAW("var-zero","The newest variable has the newest type",var_zero),
  LAW("weaken-guard","A stronger context predicate keeps a consequence",weaken_guard),
  LAW("weak-r","Weakening of a reading",weak_r),
  LAW("weak-e","Weakening of an equation reading",weak_e),
  LAW("lam-refl","Abstraction typing from its body",lam_refl),
  LAW("pi-refl-prop","A product into Prop is a proposition",pi_refl_prop),
  LAW("conv-full","Conversion along an equal type",conv_full),
  LAW("app-full","Application typing and congruence",app_full),
  LAW("cited","A closed typing holds under any context",cited),
  LAW("root","The empty-context reading gives the typing",root),
  LAW("beta-e","Beta reduction",beta_e),
  LAW("beta-step","Beta under a substitution, which takes the argument in",beta_step),
  LAW("beta-r","Beta reduction and the type of the reduct",beta_r),
  LAW("eta-e","Eta for functions",eta_e),
  LAW("eta-r","Eta for functions, with the type",eta_r),
  LAW("irrel-e","Proof irrelevance",irrel_e),
  LAW("irrel-r","Proof irrelevance, with the type",irrel_r),
  LAW("symm-e","Symmetry",symm_e),
  LAW("symm-r","Symmetry, with the type",symm_r),
  LAW("trans-e","Transitivity",trans_e),
  LAW("trans-r","Transitivity, with the type",trans_r),
  LAW("app-e","Congruence of application",app_e),
  LAW("lam-e","Congruence of abstraction over its domain",lam_e),
  LAW("lam-r","Abstraction typing with congruence over the domain",lam_r),
  LAW("pi-e","Congruence of a product over its domain",pi_e),
  LAW("pi-r-prop","A product into Prop, with congruence over the domain",pi_r_prop),
  LAW("imp-true","An implication from true is its conclusion",imp_true),
  LAW("all-true","Every extension satisfies true",all_true),
  LAW("lift-true","Weakening keeps true",lift_true),
  LAW("lift-imp","Weakening distributes over implication",lift_imp),
  LAW("round-true","true is rounded",round_true),
  LAW("round-and","Rounding distributes over conjunction",round_and),
  LAW("round-in","Membership is rounded",round_in),
  LAW("round-lift","Rounding commutes with weakening",round_lift),
  LAW("comp-two","Prop does not depend on the context",comp_two),
  LAW("comp-app","Substitution through application",comp_app),
  LAW("comp-lam","Substitution through abstraction",comp_lam),
  LAW("comp-pi","Substitution through a product",comp_pi),
  LAW("comp-head","The head of a cons substitution",comp_head),
  LAW("comp-lift-cons","A weakened term skips the head",comp_lift_cons),
  LAW("comp-lift","Substitution commutes with weakening",comp_lift),
  LAW("comp-forget","A term under a constant substitution does not depend on the context",comp_forget),
  LAW("comp-up","Substitution in a weakened term below one more binder",comp_up),
  /* The menagerie: proved only on a dump that defines it. */
  LAW("trunc-form","A truncation is a proposition",trunc_form),
  LAW("trunc-intro","A truncation of an inhabited type holds",trunc_intro),
  LAW("trunc-elim","Eliminating a truncation into a proposition",trunc_elim),
  LAW("sum-inl","The left injection into a sum",sum_inl),
  LAW("sum-inr","The right injection into a sum",sum_inr),
  LAW("sigma-pair","A dependent pair from its components",sigma_pair),
  LAW("unit-intro","The unit type holds",unit_intro),
  LAW("pi-sum","A proposition over a sum, from both summands",pi_sum),
  LAW("pi-sigma","A proposition over dependent pairs, curried",pi_sigma),
  LAW("pi-const","A proposition that holds holds over any type",pi_const),
  LAW("pi-empty","Every product over the empty type holds",pi_empty),
  LAW("pi-false","A product holds when its fibre holds under the binder",pi_false),
  LAW("inhabited","A proposition with a proof holds",inhabited),
  LAW("app-false","A proof applied to anything is the proof",app_false),
  LAW("comp-false","The empty set does not depend on the context",comp_false),
  LAW("comp-true","true does not depend on the context",comp_true),
  LAW("comp-trunc","Substitution through a truncation",comp_trunc),
  LAW("comp-sum","Substitution through a sum",comp_sum),
  LAW("comp-sigma","Substitution through dependent pairs",comp_sigma),
  /* Levels: proved only on a dump that defines them. */
  LAW("and-head","A conjunction gives its first part",and_head),
  LAW("lvl-nat-zero","Zero is a level",lvl_nat_zero),
  LAW("lvl-nat-succ","The successor of a level is a level",lvl_nat_succ),
  LAW("lvl-nat-join","The max of two levels is a level",lvl_nat_join),
  LAW("lvl-nat-imax","The imax of two levels is a level",lvl_nat_imax),
  LAW("lvl-nat-pred","The predecessor of a level is a level",lvl_nat_pred),
  LAW("lvl-fork","A level is zero or a successor",lvl_fork),
  LAW("lvl-succ-ne","A successor is not zero",lvl_succ_ne),
  LAW("lvl-join-ne-l","A max with a nonzero left side is nonzero",lvl_join_ne_l),
  LAW("lvl-join-ne-r","A max with a nonzero right side is nonzero",lvl_join_ne_r),
  LAW("lvl-join-zero","The max of zeros is zero",lvl_join_zero),
  LAW("lvl-ne-rewrite","Being nonzero along an equation",lvl_ne_rewrite),
  LAW("lvl-succ-join","The successor of a max is the max of the successors",lvl_succ_join),
  LAW("lvl-imax-zero","An imax into zero is zero",lvl_imax_zero),
  LAW("lvl-imax-pos","An imax into a nonzero level is the max",lvl_imax_pos),
  LAW("lvl-le-base","Zero is below every level",lvl_le_base),
  LAW("lvl-le-refl","A level is below itself",lvl_le_refl),
  LAW("lvl-le-succ","The successor is monotone",lvl_le_succ),
  LAW("lvl-le-raise","A level below another is below its successor",lvl_le_raise),
  LAW("lvl-le-join","A max below a bound",lvl_le_join),
  LAW("lvl-le-left","Below the left side of a max",lvl_le_left),
  LAW("lvl-le-right","Below the right side of a max",lvl_le_right),
  LAW("lvl-antisym","Levels below each other are equal",lvl_antisym),
  LAW("lvl-le-mem","A level whose successor is below another is a member of it",lvl_le_mem),
  LAW("cong-succ","Congruence of the successor",cong_succ),
  LAW("cong-pred","Congruence of the predecessor",cong_pred),
  LAW("cong-join","Congruence of the max",cong_join),
  LAW("cong-imax","Congruence of imax",cong_imax),
  /* Sorts at a level: also need the universe axioms. */
  LAW("cong-sort","Congruence of the sort of a level",cong_sort),
  LAW("sort-zero","The sort of level zero is Prop",sort_zero),
  LAW("sort-succ","The sort of a successor level is the next sort",sort_succ),
  LAW("chain-mono","A chain bounds every level below its bound",chain_mono),
  LAW("sort-mono","Below a chain, a lower level has a smaller sort",sort_mono),
  LAW("sort-in-sort","A sort below the chain lies in the next sort",sort_in_sort),
  LAW("pi-r-sort","A product at levels u and v lies in the sort of imax u v",pi_r_sort),
  /* Levels inside the readings of judgments. */
  LAW("root-guard","A guarded reading gives the guarded typing",root_guard),
  LAW("round-nat","Being a level is a proposition",round_nat),
  LAW("comp-succ","Substitution through the successor",comp_succ),
  LAW("comp-join","Substitution through the max",comp_join),
  LAW("comp-imax","Substitution through imax",comp_imax),
  LAW("comp-nat","Substitution through being a level",comp_nat),
  LAW("round-chain","A chain is a proposition",round_chain),
  LAW("comp-sort","Substitution through the sort of a level",comp_sort),
  LAW("comp-chain","Substitution through a chain",comp_chain),
  LAW("chain-one","Prop lies in the next sort: the chain up to one",chain_one),
  LAW("lvl-le-rewrite","The order along equations",lvl_le_rewrite),
  LAW("imp-refl","A guard gives itself",imp_refl),
  LAW("and-intro","Both consequences of a guard",and_intro),
  LAW("imp-trans","A consequence of a consequence",imp_trans),
  LAW("trunc-only-false","A member of a truncation is false",trunc_only_false),
  LAW("trunc-holds","A truncation with a member holds",trunc_holds),
  LAW("trunc-sum-false","A truncated sum with an empty right summand",trunc_sum_false),
  LAW("trunc-sigma-prop","A truncated dependent pair over a proposition: the proposition",trunc_sigma_prop),
  LAW("trunc-sigma-next","A truncated dependent pair over a proposition: the family at false",trunc_sigma_next),
  LAW("trunc-false-absurd","The truncation of the empty type does not hold",trunc_false_absurd),
};
const DefinitionChallenge *lean_law_catalog(size_t *count) {
  *count=sizeof(laws)/sizeof(*laws); return laws;
}

#ifdef LEAN_LAW_BUILDER
/* Each law as its own challenge, for checking a proof of one law. */
#include "definitions/challenge-cli.h"
int main(int argc,char **argv) { return definition_challenge_main(argc,argv,"Lean law",lean_law_catalog); }
#endif
