/* Lean's propositional function fragment as a set model inside Micromath, and tutorial 013.
 *
 * The model is the Aczel/Barras encoding over Micromath's own Booleans:
 * the proof object is false (the empty set) and Prop is two = {false,true}.
 *   leanApp f a       = { p1 z | z in f, p0 z = a }
 *   leanLam A (x. e)  = union over x in A of { (x,y) | y in e }
 *   leanPi  A (x. B)  = { f subset of union_x {x} x (bigunion B) |
 *                         all x in A. leanApp f x in B }
 * A Lean de Bruijn index i is ctxLift^i bvar0. Binders stay Micromath context
 * binders: no lambda lifting. Only definitions are added; no axiom. */
#include <string.h>
#include "definitions/definition.h"
#include "definitions/auxiliary.h"
#include "lean-model.h"
#include "symbols.h"

#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define E(x) definition_expression(s,(x))

typedef struct {
  Symbol in,eq,and_,pair,p0,p1,bvar,lift,tail,comp,all_impl,impl,iunion,image,bigunion,powerset,two,truth;
} Ops;
static Ops ops(DefinitionState *s) {
#define S(key) definition_symbol(s,key)
  return (Ops){S("set.In"),S("eq.Eq"),S("bool.And"),S("bool.Pair"),S("bool.P0"),S("bool.P1"),
    S("context.Bvar0"),S("context.Lift"),S("context.Tail"),S("context.Comp"),
    S("quant.AllImpl"),S("bool.Impl"),S("set.Iunion"),S("set.Image"),S("set.Bigunion"),
    S("set.Powerset"),S("set.Two"),S("bool.True")};
#undef S
}
#define B R(o.bvar)
#define L(x) U(o.lift,x)

/* leanApp X Y: the Aczel application of graph X at argument Y. */
static Symbol build_app(DefinitionState *s) {
  Ops o=ops(s); Symbol select=require_select(s);
  const DefinitionExpr *edges=A(select,R(X),A(o.eq,U(o.p0,B),L(R(Y))));
  return E(A(o.image,edges,U(o.p1,B)));
}
Symbol require_lean_app(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.App.v1","leanApp",2,0,build_app,NULL};
  return definition_require(s,&r);
}
/* leanLam X (b0. Y b0): Y is the body under the bound variable. */
static Symbol build_lam(DefinitionState *s) {
  Ops o=ops(s);
  return E(A(o.iunion,R(X),A(o.image,R(Y),A(o.pair,L(B),B))));
}
Symbol require_lean_lam(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.Lam.v1","leanLam",2,2,build_lam,NULL};
  return definition_require(s,&r);
}
/* leanPi X (b0. Y b0): all Aczel sections of the family Y over X. */
static Symbol build_pi(DefinitionState *s) {
  Ops o=ops(s); Symbol select=require_select(s), keep=require_ctx_keep(s), app=require_lean_app(s);
  const DefinitionExpr *carrier=A(o.iunion,R(X),A(o.image,U(o.bigunion,R(Y)),A(o.pair,L(B),B)));
  /* Under the candidate f and then x: f is lift(bvar0), x is bvar0, the family
   * is read at x only (ctxKeep ctxTail drops f), the domain is lifted twice. */
  const DefinitionExpr *fibre=A(o.comp,R(Y),U(keep,R(o.tail)));
  const DefinitionExpr *section=A(o.all_impl,A(o.in,B,L(L(R(X)))),A(o.in,A(app,L(B),B),fibre));
  return E(A(select,U(o.powerset,carrier),section));
}
Symbol require_lean_pi(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.model.Pi.v1","leanPi",2,2,build_pi,NULL};
  return definition_require(s,&r);
}

/* Tutorial 013, read off 013_thmProof.ndjson node by node.
 *   ie0 sort 0 = two          ie1 bvar 0 = b           ie2 bvar 1 = lift b
 *   ie3 forallE ie1 ie2       ie4 forallE ie0 ie3      ie5 lam ie1 ie1
 *   ie6 lam ie0 ie5           thm pImpliesP : ie4 := ie6
 *   ie7 bvar 2                ie8 forallE ie2 ie7      ie9 forallE ie3 ie8
 *   ie10 forallE ie0 ie9      ie11 const pImpliesP     ie12 app ie11 ie3
 *   ie13 lam ie0 ie12         thm thmProof : ie10 := ie13 */
typedef struct { Symbol two,b,lb,llb,ie3,ie4,ie5,ie6,ie8,ie9,ie10; } Nodes;
static Nodes nodes(DefinitionState *s) {
  Ops o=ops(s); Symbol pi=require_lean_pi(s), lam=require_lean_lam(s);
  Nodes n;
  n.two=o.two; n.b=o.bvar;
  n.lb=definition_term(s,o.lift,n.b,n.b);
  n.llb=definition_term(s,o.lift,n.lb,n.lb);
  n.ie3=definition_term(s,pi,n.b,n.lb);
  n.ie4=definition_term(s,pi,n.two,n.ie3);
  n.ie5=definition_term(s,lam,n.b,n.b);
  n.ie6=definition_term(s,lam,n.two,n.ie5);
  n.ie8=definition_term(s,pi,n.lb,n.llb);
  n.ie9=definition_term(s,pi,n.ie3,n.ie8);
  n.ie10=definition_term(s,pi,n.two,n.ie9);
  return n;
}
/* Declarations: a theorem's statement is its type; its value is kept as
 * the definition the Lean environment gives it (delta is the definition). */
static Symbol build_p_type(DefinitionState *s) { return nodes(s).ie4; }
static Symbol build_p_value(DefinitionState *s) { return nodes(s).ie6; }
static Symbol require_p_value(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.decl.pImpliesP.value.v1","pImpliesP",0,0,build_p_value,NULL};
  return definition_require(s,&r);
}
static Symbol require_p_type(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.decl.pImpliesP.type.v1","pImpliesP_type",0,0,build_p_type,NULL};
  return definition_require(s,&r);
}
static Symbol build_t_type(DefinitionState *s) { return nodes(s).ie10; }
static Symbol build_t_value(DefinitionState *s) {
  Nodes n=nodes(s);
  Symbol c=require_p_value(s);
  Symbol ie12=definition_term(s,require_lean_app(s),c,n.ie3);
  return definition_term(s,require_lean_lam(s),n.two,ie12);
}
static Symbol require_t_type(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.decl.thmProof.type.v1","thmProof_type",0,0,build_t_type,NULL};
  return definition_require(s,&r);
}
static Symbol require_t_value(DefinitionState *s) {
  static const DefinitionRecipe r={"lean.decl.thmProof.value.v1","thmProof",0,0,build_t_value,NULL};
  return definition_require(s,&r);
}

/* Challenges: the typing judgment of each declaration, the statement of
 * pImpliesP as a truth, and its reading in Micromath's own quantifier. */
static Symbol p_typing(DefinitionState *s) {
  Ops o=ops(s);
  return E(A(o.in,R(require_p_value(s)),R(require_p_type(s))));
}
static Symbol t_typing(DefinitionState *s) {
  Ops o=ops(s);
  return E(A(o.in,R(require_t_value(s)),R(require_t_type(s))));
}
static Symbol p_formation(DefinitionState *s) {
  return definition_term(s,definition_symbol(s,"set.In"),require_p_type(s),definition_symbol(s,"set.Two"));
}
static Symbol t_formation(DefinitionState *s) {
  return definition_term(s,definition_symbol(s,"set.In"),require_t_type(s),definition_symbol(s,"set.Two"));
}
static Symbol p_statement(DefinitionState *s) { return require_p_type(s); }
static Symbol p_reading(DefinitionState *s) {
  Ops o=ops(s);
  const DefinitionExpr *native=A(o.all_impl,A(o.in,B,L(R(o.two))),A(o.impl,B,B));
  return E(A(o.eq,R(require_p_type(s)),native));
}
/* Two model laws, as schemas in the second-order variables X and Y.
 * The domain is X0 = p0 X; the body X1 = p1 X and the family Y are read
 * under the bound variable. */
static Symbol aczel_beta(DefinitionState *s) {
  Ops o=ops(s); Symbol let=definition_symbol(s,"context.Let");
  const DefinitionExpr *dom=U(o.p0,R(X)), *body=U(o.p1,R(X));
  const DefinitionExpr *applied=A(require_lean_app(s),A(require_lean_lam(s),dom,body),R(Y));
  return E(A(o.impl,A(o.in,R(Y),dom),A(o.eq,applied,A(let,R(Y),body))));
}
static Symbol aczel_eta(DefinitionState *s) {
  Ops o=ops(s);
  const DefinitionExpr *f=U(o.p0,R(X)),*dom=U(o.p1,R(X)),*fam=R(Y);
  const DefinitionExpr *member=A(o.in,f,A(require_lean_pi(s),dom,fam));
  const DefinitionExpr *body=A(require_lean_app(s),L(f),B);
  return E(A(o.impl,member,A(o.eq,A(require_lean_lam(s),dom,body),f)));
}
static Symbol lam_rule(DefinitionState *s) {
  Ops o=ops(s);
  const DefinitionExpr *dom=U(o.p0,R(X)), *body=U(o.p1,R(X));
  const DefinitionExpr *premise=A(o.all_impl,A(o.in,B,L(dom)),A(o.in,body,R(Y)));
  const DefinitionExpr *conclusion=A(o.in,A(require_lean_lam(s),dom,body),A(require_lean_pi(s),dom,R(Y)));
  return E(A(o.impl,premise,conclusion));
}
static Symbol app_rule(DefinitionState *s) {
  Ops o=ops(s); Symbol let=definition_symbol(s,"context.Let");
  const DefinitionExpr *f=U(o.p0,R(X)), *dom=U(o.p1,R(X)), *fam=U(o.p0,R(Y)), *arg=U(o.p1,R(Y));
  const DefinitionExpr *premise=A(o.and_,A(o.in,f,A(require_lean_pi(s),dom,fam)),A(o.in,arg,dom));
  return E(A(o.impl,premise,A(o.in,A(require_lean_app(s),f,arg),A(let,arg,fam))));
}
/* Propositions are precisely the subsets of {the empty proof}. */
static Symbol prop_member(DefinitionState *s) {
  Ops o=ops(s);
  return E(A(o.impl,A(o.and_,A(o.in,R(X),R(o.two)),A(o.in,R(Y),R(X))),
    A(o.eq,R(Y),R(definition_symbol(s,"bool.False")))));
}
static Symbol prop_intro(DefinitionState *s) {
  Ops o=ops(s);
  return E(A(o.impl,A(definition_symbol(s,"set.Subset"),R(X),R(o.truth)),A(o.in,R(X),R(o.two))));
}
static Symbol pi_prop(DefinitionState *s) {
  Ops o=ops(s);
  const DefinitionExpr *fibres=A(o.all_impl,A(o.in,B,L(R(X))),A(o.in,R(Y),R(o.two)));
  return E(A(o.impl,fibres,A(o.in,A(require_lean_pi(s),R(X),R(Y)),R(o.two))));
}
static Symbol power_context(DefinitionState *s) {
  Ops o=ops(s);
  return E(A(o.eq,A(o.comp,U(o.powerset,R(X)),R(Y)),U(o.powerset,A(o.comp,R(X),R(Y)))));
}
static Symbol reindex(DefinitionState *s,Symbol op,bool binds) {
  Ops o=ops(s);
  const DefinitionExpr *a=U(o.p0,R(X)),*b=U(o.p1,R(X)),*env=R(Y);
  const DefinitionExpr *under=binds ? A(o.pair,B,L(env)) : env;
  return E(A(o.eq,A(o.comp,A(op,a,b),env),A(op,A(o.comp,a,env),A(o.comp,b,under))));
}
/* A capture control for the independent checker. The codomain here
 * incorrectly uses the outer map directly under the bound variable. */
static Symbol pi_unlifted(DefinitionState *s) { return reindex(s,require_lean_pi(s),false); }
static Symbol pi_context(DefinitionState *s) { return reindex(s,require_lean_pi(s),true); }
static Symbol app_context(DefinitionState *s) { return reindex(s,require_lean_app(s),false); }
static Symbol lam_context(DefinitionState *s) { return reindex(s,require_lean_lam(s),true); }

/* P in Prop and x in P imply P = true. Any two proofs of P are equal. */
static Symbol prop_truth(DefinitionState *s) {
  Ops o=ops(s);
  return E(A(o.impl,A(o.and_,A(o.in,R(X),R(o.two)),A(o.in,R(Y),R(X))),A(o.eq,R(X),R(o.truth))));
}
static Symbol proof_irrel(DefinitionState *s) {
  Ops o=ops(s);
  const DefinitionExpr *p=U(o.p0,R(X)),*a=U(o.p1,R(X)),*b=R(Y);
  const DefinitionExpr *hyp=A(o.and_,A(o.in,p,R(o.two)),A(o.and_,A(o.in,a,p),A(o.in,b,p)));
  return E(A(o.impl,hyp,A(o.eq,a,b)));
}
#define CHALLENGE(name,desc,build) {name,desc,{"challenge.lean." name ".v1",NULL,0,0,build,NULL}}
static const DefinitionChallenge challenges[]={
  {"aczel-eta","A section equals the abstraction of its applications",{"challenge.lean013.aczel-eta.v1",NULL,2,0,aczel_eta,NULL}},
  {"aczel-beta","Aczel application of an abstraction on its domain",{"challenge.lean013.aczel-beta.v1",NULL,2,0,aczel_beta,NULL}},
  {"app-rule","Lean's application rule in the Aczel model",{"challenge.lean013.app-rule.v1",NULL,2,0,app_rule,NULL}},
  {"lam-rule","Lean's abstraction rule in the Aczel model",{"challenge.lean013.lam-rule.v1",NULL,2,0,lam_rule,NULL}},
  {"power-context","Powerset commutes with context substitution",{"challenge.lean013.power-context.v1",NULL,2,0,power_context,NULL}},
  {"pi-unlifted","Unlifted substitution control",{"challenge.lean013.pi-unlifted.v1",NULL,2,0,pi_unlifted,NULL}},
  {"pi-context","Substitution through a product",{"challenge.lean013.pi-context.v1",NULL,2,0,pi_context,NULL}},
  {"app-context","Substitution through application",{"challenge.lean013.app-context.v1",NULL,2,0,app_context,NULL}},
  {"lam-context","Substitution through abstraction",{"challenge.lean013.lam-context.v1",NULL,2,0,lam_context,NULL}},
  {"prop-truth","An inhabited proposition is true",{"challenge.lean013.prop-truth.v1",NULL,2,0,prop_truth,NULL}},
  {"proof-irrel","Any two inhabitants of a proposition agree",{"challenge.lean013.proof-irrel.v1",NULL,2,0,proof_irrel,NULL}},
  {"prop-member","Any proof of a proposition is empty",{"challenge.lean013.prop-member.v1",NULL,2,0,prop_member,NULL}},
  {"prop-intro","Every subset of true is a proposition",{"challenge.lean013.prop-intro.v1",NULL,1,0,prop_intro,NULL}},
  {"pi-prop","A dependent product of propositions is a proposition",{"challenge.lean013.pi-prop.v1",NULL,2,2,pi_prop,NULL}},
  CHALLENGE("pImpliesP-formation","the type of pImpliesP belongs to Prop",p_formation),
  CHALLENGE("thmProof-formation","the type of thmProof belongs to Prop",t_formation),
  CHALLENGE("pImpliesP-typing","the value of pImpliesP belongs to its type",p_typing),
  CHALLENGE("pImpliesP-statement","the type of pImpliesP is true",p_statement),
  CHALLENGE("pImpliesP-reading","the type of pImpliesP is Micromath's all p in two. p => p",p_reading),
  CHALLENGE("thmProof-typing","the value of thmProof belongs to its type",t_typing),
};
const DefinitionChallenge *lean013_catalog(size_t *count) {
  *count=sizeof(challenges)/sizeof(*challenges); return challenges;
}
