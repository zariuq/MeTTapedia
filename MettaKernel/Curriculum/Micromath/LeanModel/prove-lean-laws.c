/* Proofs of the laws stated in lean-laws.c, as Micromath proof recipes.
 *
 * The set-theoretic lemmas (Aczel beta, application, abstraction, product
 * into Prop, substitution through the three operations) are the ones proved
 * in prove-lean013.c, which is compiled into this file unchanged. Each law
 * here combines them with guarded propositional reasoning.
 *
 * Two uses of one program:
 *   prove-laws INPUT.umd OUT.ump LAW...   prove the laws on any dump and end
 *       with their conjunction, so that every law is a fact of the exported
 *       proof. The compiler in Mettapedia.Languages.Micromath.LeanModel
 *       continues that proof with one law instance per inference. Laws about
 *       sorts above Prop need the universe axioms; on a foundation without
 *       them they are skipped. Laws about the menagerie of inductive types are
 *       skipped on a dump that does not define it.
 *   prove-laws --challenge INPUT.umd OUT.ump   prove the one law that the
 *       dump states as its challenge (built by lean-laws.c).
 * This program is untrusted: only its replayed kernel steps carry weight.
 *
 * Classification: untrusted source adapter, an untrusted proof producer whose
 * output the stock kernel checks. Acceptance by stock Micromath on each run
 * establishes that each emitted proof is valid. It does NOT establish that the
 * compiler is correct; that needs a theorem about the compiler. */
#define main lean013_prover_main
#include "prove-lean013.c"
#undef main
#include <inttypes.h>
#include "cli-file.h"
#include "proof-file.h"
#include "theorem-dump.h"
#include "prover/core/state.h"
#include "prover/core/load-axioms.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/logic/ctx.h"
#include "prover/logic/ite-rewrite.h"
#include "lean-laws.h"
#include "lean-universes.h"
#include "lean-levels.h"
#include "prover/sets/theorems.h"
#include "lean-menagerie.h"

/* Parameter i of n, in the prover's normal form of the projections. */
static Symbol pp(unsigned i,unsigned n) {
  Symbol t=X; unsigned lo=0,hi=n;
  while (hi-lo>1) {
    unsigned mid=lo+(hi-lo)/2;
    if (i<mid) { t=unary(boolean.P0,t); hi=mid; } else { t=unary(boolean.P1,t); lo=mid; }
  }
  return t;
}
static Symbol imp2(Symbol a,Symbol b) { return term(boolean.Impl,a,b); }
static Symbol full(Symbol g,Symbol a,Symbol b,Symbol t) { return imp2(g,and2(eq_value(a,b),set_in(a,t))); }
static Symbol eqn(Symbol g,Symbol a,Symbol b) { return imp2(g,eq_value(a,b)); }
static Symbol under(Symbol g,Symbol a) { return and2(set_in(B,ctx_lift(a)),ctx_lift(g)); }
static Symbol rounded(Symbol g) { return unary(conditional.RoundBool,g); }

#ifdef LEAN_LAW_DEBUG
static void show(Symbol s,int depth) {
  if (s==X) { fputs("X",stderr); return; }
  if (s==Y) { fputs("Y",stderr); return; }
  TheoryNode n=theory_node(s);
  if (n.name || !n.definition || depth<=0) { fprintf(stderr,"%s#%llu",n.name?n.name:"s",(unsigned long long)s); return; }
  ThmBody h=*get_thm(n.definition);
  fputc('(',stderr); show(h.f,depth-1); fputc(' ',stderr); show(h.x,depth-1);
  if (h.y!=h.x) { fputc(' ',stderr); show(h.y,depth-1); }
  fputc(')',stderr);
}
static void showln(const char *label,Symbol s) { fprintf(stderr,"%s: ",label); show(s,12); fputc('\n',stderr); }
#else
static void showln(const char *label,Symbol s) { (void)label; (void)s; }
#endif

/* q -> allImpl(in(B,lift a), member) from the conjunct
 * all(impl(under(g,a), and(eq(..), member))) of q, at the counterexample.
 * Evaluation rounds the guard, so q carries round(g) and the caller passes it. */
static Theorem fibres(Symbol q,Symbol premise,Symbol g,Symbol a,Symbol member) {
  ScratchMark mark=theory_scratch_mark();
  Symbol quantified=quant_all_implies(set_in(B,ctx_lift(a)),member);
  Symbol c=fol_witness(quantified,false),dom=set_in(c,a),local=and2(q,dom);
  Theorem at=fol_all_eliminate(logic_extract(local,premise),c);
  ThmBody inst=parts(get_thm(at)->y);
  showln("fibre at witness",get_thm(at)->y);
  theory_require(inst.f==boolean.Impl,"Lean law: evaluated fibre implication");
  /* q holds roundBool(g); evaluation states the same rounding as an ite. */
  Theorem guard=logic_rewrite(logic_extract(local,rounded(g)),ite_round_definition(g));
  Theorem hyp=shape(bool_implications_conjoin(logic_extract(local,dom),guard),inst.x);
  Theorem concl=logic_and_right(logic_apply(at,hyp));
  return theory_scratch_return(mark,fol_all_intro(quantified,logic_curry(concl)));
}

static Theorem law_eq_refl(void) { return refl(pp(0,2),pp(1,2)); }
static Theorem law_var_zero(void) {
  Symbol a=pp(0,2),g=pp(1,2),head=set_in(B,ctx_lift(a)),q=and2(head,g);
  return bool_implications_conjoin(refl(q,B),logic_extract(q,head));
}
static Theorem law_weaken_guard(void) {
  Symbol h=pp(0,3),g=pp(1,3),p=pp(2,3),gp=imp2(g,p),q=and2(gp,and2(h,g));
  return logic_curry(logic_apply(logic_extract(q,gp),logic_extract(q,g)));
}
static Theorem law_lam_refl(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),a=pp(1,4),b=pp(2,4),bt=pp(3,4);
  Symbol premise=quant_all(imp2(under(g,a),and2(eq_value(b,b),set_in(b,bt)))),q=and2(premise,rounded(g));
  Theorem f=fibres(q,premise,g,a,set_in(b,bt));
  Theorem typed=logic_apply(logic_from_truth(q,proof_equation(lam_rule(a,b,bt))),f);
  Theorem r=logic_curry(bool_implications_conjoin(refl(q,lam_e(a,b)),typed));
  return theory_scratch_return(mark,r);
}
static Theorem law_pi_refl_prop(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),bt=pp(2,3);
  Symbol premise=quant_all(imp2(under(g,a),and2(eq_value(bt,bt),set_in(bt,sets.Two)))),q=and2(premise,rounded(g));
  Theorem f=fibres(q,premise,g,a,set_in(bt,sets.Two));
  Theorem prop=logic_apply(logic_from_truth(q,proof_equation(pi_prop(a,bt))),f);
  Theorem r=logic_curry(bool_implications_conjoin(refl(q,pi_e(a,bt)),prop));
  return theory_scratch_return(mark,r);
}
static Theorem law_conv_full(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),a=pp(1,5),a2=pp(2,5),e=pp(3,5),e2=pp(4,5);
  Symbol h1=eqn(g,a,a2),h2=full(g,e,e2,a),q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(q,g);
  Theorem same=logic_apply(logic_extract(q,h1),gq),x=logic_apply(logic_extract(q,h2),gq);
  Theorem moved=logic_eq_rewrite(logic_and_right(x),logic_eq_argument(sets.In,same,e,true));
  Theorem r=logic_curry(logic_curry(bool_implications_conjoin(logic_and_left(x),moved)));
  return theory_scratch_return(mark,r);
}
static Theorem law_app_full(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,7),f=pp(1,7),f2=pp(2,7),a=pp(3,7),bt=pp(4,7),x=pp(5,7),x2=pp(6,7);
  Symbol h1=full(g,f,f2,pi_e(a,bt)),h2=full(g,x,x2,a),q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(q,g);
  Theorem p1=logic_apply(logic_extract(q,h1),gq),p2=logic_apply(logic_extract(q,h2),gq);
  Theorem member=logic_apply(logic_from_truth(q,proof_equation(app_rule(f,a,bt,x))),
    bool_implications_conjoin(logic_and_right(p1),logic_and_right(p2)));
  /* Leibniz in each argument: the hole is the bound variable of the body. */
  Theorem left=fol_object_congruence(logic_and_left(p1),app_e(B,ctx_lift(x)));
  Theorem right=fol_object_congruence(logic_and_left(p2),app_e(ctx_lift(f2),B));
  left=shape(left,eq_value(app_e(f,x),app_e(f2,x)));
  right=shape(right,eq_value(app_e(f2,x),app_e(f2,x2)));
  Theorem same=logic_eq_transitive(left,right);
  Theorem r=logic_curry(logic_curry(bool_implications_conjoin(same,member)));
  return theory_scratch_return(mark,r);
}
static Theorem law_cited(void) {
  Symbol g=pp(0,3),c=pp(1,3),t=pp(2,3),m=set_in(c,t),q=and2(m,g);
  return logic_curry(bool_implications_conjoin(refl(q,c),logic_extract(q,m)));
}
static Theorem law_root(void) {
  Symbol a=pp(0,2),t=pp(1,2),q=full(boolean.True,a,a,t);
  Theorem r=logic_apply(logic_assume(q),logic_from_truth(q,proof_refl(boolean.True)));
  return logic_and_right(r);
}
static Theorem law_imp_true(void) { return eq_introduce(bool_implies_true(pp(0,1))); }
static Theorem law_all_true(void) {
  return eq_introduce(proof_symm(all_of_truth(proof_refl(boolean.True))));
}
static Theorem weakening(Symbol a) { return proof_expand(context.Lift,a,a); } /* lift a = a * tail */
static Theorem law_lift_true(void) {
  return eq_introduce(proof_trans(weakening(boolean.True),ctx_true(context.Tail)));
}
/* f(a,b) * tail = f(a',b') from a * tail = a' and b * tail = b'. */
static Theorem moved(Symbol f,Symbol a,Symbol b,Theorem left,Theorem right) {
  return proof_trans(ctx_congruence(f,a,b,context.Tail),proof_congruence(f,left,right));
}
static Theorem lifted(Symbol a) { return proof_symm(weakening(a)); } /* a * tail = lift a */
static Theorem law_lift_imp(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=pp(0,2),b=pp(1,2);
  Theorem e=proof_trans(weakening(imp2(a,b)),moved(boolean.Impl,a,b,lifted(a),lifted(b)));
  return theory_scratch_return(mark,eq_introduce(e));
}
static Theorem law_weak(bool with_type) {
  ScratchMark mark=theory_scratch_mark();
  unsigned n=with_type ? 5 : 4;
  Symbol g=pp(0,n),a=pp(1,n),b=pp(2,n),t=with_type ? pp(3,n) : 0,h=pp(n-1,n);
  Symbol same=eq_value(a,b),typed=with_type ? and2(same,set_in(a,t)) : same,reading=imp2(g,typed);
  Symbol below=ctx_lift(reading),q=and2(below,and2(h,ctx_lift(g)));
  Theorem body=moved(equality_axioms.Eq,a,b,lifted(a),lifted(b));
  if (with_type) body=moved(boolean.And,same,set_in(a,t),body,moved(sets.In,a,t,lifted(a),lifted(t)));
  Theorem push=proof_trans(weakening(reading),moved(boolean.Impl,g,typed,lifted(g),body));
  Theorem r=logic_apply(logic_rewrite(logic_extract(q,below),push),logic_extract(q,ctx_lift(g)));
  return theory_scratch_return(mark,logic_curry(r));
}
static Theorem law_weak_r(void) { return law_weak(true); }
static Theorem law_weak_e(void) { return law_weak(false); }
/* roundBool(c) = ite(c, (true, false)), the form the rounding lemmas use. */
static Theorem unround(Symbol c) { return ite_round_definition(c); }
static Theorem law_round_true(void) {
  return eq_introduce(proof_trans(unround(boolean.True),ite_true(boolean.True,boolean.False)));
}
static Theorem law_round_and(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=pp(0,2),b=pp(1,2);
  Theorem t=proof_trans(unround(and2(a,b)),ite_round_and(a,b));
  t=proof_trans(t,proof_congruence(boolean.And,proof_symm(unround(a)),proof_symm(unround(b))));
  return theory_scratch_return(mark,eq_introduce(t));
}
static Theorem law_round_in(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol m=set_in(pp(0,2),pp(1,2));
  Theorem t=proof_trans(unround(m),proof_symm(logic_proposition(m)));
  return theory_scratch_return(mark,eq_introduce(t));
}
static Theorem law_round_lift(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,1),values=term(boolean.Pair,boolean.True,boolean.False);
  Theorem t=proof_trans(unround(ctx_lift(g)),
    proof_congruence(conditional.Ite,weakening(g),proof_refl(values)));   /* = ite(g*tail, v) */
  t=proof_trans(t,proof_symm(quant_round_compose(g,context.Tail)));      /* = ite(g, v)*tail */
  t=proof_trans(t,proof_symm(weakening(get_thm(unround(g))->f)));        /* = lift(ite(g, v)) */
  t=proof_trans(t,proof_diagonal_congruence(context.Lift,proof_symm(unround(g))));
  return theory_scratch_return(mark,eq_introduce(t));
}
static Theorem law_comp_two(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol e=pp(0,1);
  Theorem t=set_upair_context(boolean.False,boolean.True,e);
  t=proof_trans(t,proof_congruence(sets.Upair,ctx_false(e),ctx_true(e)));
  return theory_scratch_return(mark,eq_introduce(t));
}
static Theorem law_comp_head(void) {
  return eq_introduce(ctx_stack_projection(pp(0,2),pp(1,2),false));
}
static Theorem law_comp_lift_cons(void) {
  return eq_introduce(ctx_stack_lift(pp(0,3),pp(1,3),pp(2,3)));
}
static Theorem comp_lifted(Symbol t,Symbol e) {                            /* t*lift e = lift(t*e) */
  Theorem r=proof_congruence(context.Comp,proof_refl(t),weakening(e));      /* t*lift e = t*(e*tail) */
  r=proof_trans(r,proof_symm(ctx_associative(t,e,context.Tail)));          /* = (t*e)*tail */
  return proof_trans(r,lifted(ctx_comp(t,e)));                             /* = lift(t*e) */
}
static Theorem law_comp_lift(void) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,eq_introduce(comp_lifted(pp(0,2),pp(1,2))));
}
static Theorem law_comp_forget(void) {                                     /* (t*false)*e = t*(false*e) = t*false */
  ScratchMark mark=theory_scratch_mark();
  Symbol t=pp(0,2),e=pp(1,2),F=boolean.False;
  return theory_scratch_return(mark,eq_introduce(proof_trans(ctx_associative(t,F,e),
    proof_congruence(context.Comp,proof_refl(t),ctx_false(e)))));
}
static Theorem law_comp_up(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol t=pp(0,2),e=pp(1,2);                                              /* lift t*(x,lift e) = t*lift e */
  return theory_scratch_return(mark,eq_introduce(proof_trans(ctx_stack_lift(t,B,ctx_lift(e)),comp_lifted(t,e))));
}

/* The premise of a binder law at a point x of its domain:
 * guard -> E(x), where the premise conjunct is all(impl(under(g,a), E)). */
static Theorem body_at(Symbol local,Symbol premise,Symbol g,Theorem in_a,Symbol x) {
  Theorem at=fol_all_eliminate(logic_extract(local,premise),x);
  ThmBody inst=parts(get_thm(at)->y);
  theory_require(inst.f==boolean.Impl,"Lean law: evaluated body premise");
  Theorem guard=logic_rewrite(logic_extract(local,rounded(g)),ite_round_definition(g));
  return logic_apply(at,shape(bool_implications_conjoin(in_a,guard),inst.x));
}
static Theorem first_if(Theorem t,bool pair_premise) { return pair_premise ? logic_and_left(t) : t; }

/* beta */
static Theorem law_beta_e(void) {
  Symbol g=pp(0,4),a=pp(1,4),e=pp(2,4),x=pp(3,4),h=full(g,x,x,a),q=and2(h,g);
  Theorem in=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  return logic_curry(logic_apply(logic_from_truth(q,proof_equation(aczel_beta(a,e,x))),in));
}
/* f = (fun a => e)*s and x in a*s: f x = (fun a*s => e*up) x = let x (e*up) = e*(x,s), up = (bvar0,lift s). */
static Theorem law_beta_step(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,6),f=pp(1,6),a=pp(2,6),e=pp(3,6),s=pp(4,6),x=pp(5,6),Id=context.Id;
  Symbol fun=ctx_comp(lam_e(a,e),s),as=ctx_comp(a,s),up=term(boolean.Pair,B,ctx_lift(s)),es=ctx_comp(e,up);
  Symbol h1=eqn(g,f,fun),h2=full(g,x,x,as),q=and2(and2(h1,h2),g),at=app_e(B,ctx_lift(x));
  Theorem gq=logic_extract(q,g),in=logic_and_right(logic_apply(logic_extract(q,h2),gq));
  Theorem r=shape(fol_object_congruence(logic_apply(logic_extract(q,h1),gq),at),eq_value(app_e(f,x),app_e(fun,x)));
  Theorem push=logic_from_truth(q,proof_equation(eq_introduce(lam_context(a,e,s))));
  r=logic_eq_transitive(r,shape(fol_object_congruence(push,at),eq_value(app_e(fun,x),app_e(lam_e(as,es),x))));
  r=logic_eq_transitive(r,logic_apply(logic_from_truth(q,proof_equation(aczel_beta(as,es,x))),in));
  Theorem tail=proof_trans(ctx_stack_lift(s,x,Id),ctx_right_identity(s));  /* lift s*(x,id) = s */
  Theorem top=proof_trans(ctx_congruence(boolean.Pair,B,ctx_lift(s),ctx_extend(x)),
    proof_congruence(boolean.Pair,ctx_stack_projection(x,Id,false),tail)); /* up*(x,id) = (x,s) */
  Theorem put=proof_trans(proof_expand(context.Let,x,es),ctx_associative(e,up,ctx_extend(x)));
  put=proof_trans(put,proof_congruence(context.Comp,proof_refl(e),top));
  r=logic_eq_transitive(r,logic_from_truth(q,proof_equation(eq_introduce(put))));
  return theory_scratch_return(mark,logic_curry(logic_curry(r)));
}
static Theorem law_beta_r(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),a=pp(1,5),e=pp(2,5),bt=pp(3,5),x=pp(4,5),rg=rounded(g);
  Symbol premise=quant_all(imp2(under(g,a),and2(eq_value(e,e),set_in(e,bt))));
  Symbol h=full(rg,x,x,a),q=and2(and2(premise,h),rg);
  Theorem in=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,rg)));
  Theorem fibre=logic_and_right(body_at(q,premise,g,in,x));            /* q -> in(e_x, bt_x) */
  fibre=shape(fibre,set_in(ctx_let(x,e),ctx_let(x,bt)));
  Theorem beta=logic_apply(logic_from_truth(q,proof_equation(aczel_beta(a,e,x))),in);
  Theorem member=logic_eq_rewrite(fibre,logic_eq_argument(sets.In,logic_eq_symmetry(beta),ctx_let(x,bt),false));
  Theorem r=logic_curry(logic_curry(bool_implications_conjoin(beta,member)));
  return theory_scratch_return(mark,r);
}
/* eta */
static Theorem law_eta(bool with_type) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),f=pp(1,4),a=pp(2,4),bt=pp(3,4),P=pi_e(a,bt),h=full(g,f,f,P),q=and2(h,g);
  Theorem in=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  Theorem eq=logic_apply(logic_from_truth(q,proof_equation(aczel_eta(f,a,bt))),in);
  Theorem r=eq;
  if (with_type)
    r=bool_implications_conjoin(eq,logic_eq_rewrite(in,logic_eq_argument(sets.In,logic_eq_symmetry(eq),P,false)));
  return theory_scratch_return(mark,logic_curry(r));
}
static Theorem law_eta_e(void) { return law_eta(false); }
static Theorem law_eta_r(void) { return law_eta(true); }
/* proof irrelevance */
static Theorem law_irrel(bool with_type) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),p=pp(1,4),h=pp(2,4),k=pp(3,4);
  Symbol hp=full(g,p,p,sets.Two),hh=full(g,h,h,p),hk=full(g,k,k,p),q=and2(and2(and2(hp,hh),hk),g);
  Theorem gq=logic_extract(q,g);
  Theorem ip=logic_and_right(logic_apply(logic_extract(q,hp),gq));
  Theorem ih=logic_and_right(logic_apply(logic_extract(q,hh),gq));
  Theorem ik=logic_and_right(logic_apply(logic_extract(q,hk),gq));
  Theorem eh=logic_apply(logic_from_truth(q,proof_equation(prop_member(p,h))),bool_implications_conjoin(ip,ih));
  Theorem ek=logic_apply(logic_from_truth(q,proof_equation(prop_member(p,k))),bool_implications_conjoin(ip,ik));
  Theorem e=logic_eq_transitive(eh,logic_eq_symmetry(ek));
  Theorem r=with_type ? bool_implications_conjoin(e,ih) : e;
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(r))));
}
static Theorem law_irrel_e(void) { return law_irrel(false); }
static Theorem law_irrel_r(void) { return law_irrel(true); }
/* equality */
static Theorem law_symm_e(void) {
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h=eqn(g,a,b),q=and2(h,g);
  return logic_curry(logic_eq_symmetry(logic_apply(logic_extract(q,h),logic_extract(q,g))));
}
static Theorem law_symm_r(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),a=pp(1,4),b=pp(2,4),t=pp(3,4),h=full(g,a,b,t),q=and2(h,g);
  Theorem x=logic_apply(logic_extract(q,h),logic_extract(q,g));
  Theorem e=logic_and_left(x);
  Theorem moved=logic_eq_rewrite(logic_and_right(x),logic_eq_argument(sets.In,e,t,false));
  return theory_scratch_return(mark,logic_curry(bool_implications_conjoin(logic_eq_symmetry(e),moved)));
}
static Theorem law_trans_e(void) {
  Symbol g=pp(0,4),a=pp(1,4),b=pp(2,4),c=pp(3,4),h1=eqn(g,a,b),h2=eqn(g,b,c),q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(q,g);
  Theorem e=logic_eq_transitive(logic_apply(logic_extract(q,h1),gq),logic_apply(logic_extract(q,h2),gq));
  return logic_curry(logic_curry(e));
}
static Theorem law_trans_r(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),a=pp(1,5),b=pp(2,5),c=pp(3,5),t=pp(4,5),h1=full(g,a,b,t),h2=eqn(g,b,c),q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(q,g);
  Theorem x=logic_apply(logic_extract(q,h1),gq);
  Theorem e=logic_eq_transitive(logic_and_left(x),logic_apply(logic_extract(q,h2),gq));
  return theory_scratch_return(mark,logic_curry(logic_curry(bool_implications_conjoin(e,logic_and_right(x)))));
}
static Theorem law_app_e(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),f=pp(1,5),f2=pp(2,5),x=pp(3,5),x2=pp(4,5),h1=eqn(g,f,f2),h2=eqn(g,x,x2),q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(q,g);
  Theorem left=fol_object_congruence(logic_apply(logic_extract(q,h1),gq),app_e(B,ctx_lift(x)));
  Theorem right=fol_object_congruence(logic_apply(logic_extract(q,h2),gq),app_e(ctx_lift(f2),B));
  left=shape(left,eq_value(app_e(f,x),app_e(f2,x)));
  right=shape(right,eq_value(app_e(f2,x),app_e(f2,x2)));
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_eq_transitive(left,right))));
}

/* q -> subset(lam_e(A,b), lam_e(A2,b2)), or the reverse inclusion with swap.
 * Uses q -> eq(A,A2) and the premise eq(b,b2) at points of A. */
static Theorem lam_subset(Symbol q,Symbol premise,Symbol g,Symbol A,Symbol b,Symbol A2,Symbol b2,
                          Theorem eqA,bool swap,bool pair_premise) {
  ScratchMark mark=theory_scratch_mark();
  Symbol fa=swap?A2:A, fb=swap?b2:b, ta=swap?A:A2, tb=swap?b:b2;
  Symbol L1=lam_e(fa,fb),L2=lam_e(ta,tb);
  Symbol w=set_subset_witness(L1,L2),local=and2(q,set_in(w,L1));
  LamMember m=lam_member_elim(fa,fb,w,logic_extract(local,set_in(w,L1)));
  Theorem e=logic_weaken(local,eqA), ea=swap ? logic_eq_symmetry(e) : e;
  Theorem to_dom=logic_eq_rewrite(m.domain,logic_eq_argument(sets.In,ea,m.x,true));
  Theorem in_A=swap ? to_dom : m.domain;
  Theorem eb=first_if(body_at(local,premise,g,in_A,m.x),pair_premise);
  Symbol vf=get_thm(fol_value(m.x,fb))->f, vt=get_thm(fol_value(m.x,tb))->f;
  Theorem et=shape(swap ? logic_eq_symmetry(eb) : eb,eq_value(vf,vt));
  Theorem in_body=logic_eq_rewrite(m.body,logic_eq_argument(sets.In,et,m.y,true));
  Theorem into=lam_member_intro(ta,tb,m.x,m.y,to_dom,in_body);
  Theorem in_w=logic_eq_rewrite(into,logic_eq_argument(sets.In,logic_eq_symmetry(m.edge),L2,false));
  return theory_scratch_return(mark,set_subset_intro(L1,L2,logic_curry(in_w)));
}

/* q -> subset(pi_e(A,F), pi_e(A2,F2)), or the reverse inclusion with swap. */
static Theorem pi_subset(Symbol q,Symbol premise,Symbol g,Symbol A,Symbol F,Symbol A2,Symbol F2,
                         Theorem eqA,bool swap,bool pair_premise) {
  ScratchMark mark=theory_scratch_mark();
  Symbol fa=swap?A2:A, fF=swap?F2:F, ta=swap?A:A2, tF=swap?F:F2;
  Symbol P1=pi_e(fa,fF),P2=pi_e(ta,tF),C2=carrier_e(ta,tF),S1=section_e(fa,fF),S2=section_e(ta,tF);
  Symbol f=set_subset_witness(P1,P2),local=and2(q,set_in(f,P1));
  Theorem e=logic_weaken(local,eqA), ea=swap ? logic_eq_symmetry(e) : e, ae=swap ? e : logic_eq_symmetry(e);
  /* the entries of f lie in the other carrier */
  Symbol w=set_subset_witness(f,C2),l2=and2(local,set_in(w,f));
  LamMember m=section_edge(f,fa,fF,w,logic_extract(l2,set_in(f,P1)),logic_extract(l2,set_in(w,f)));
  Theorem to_dom=logic_eq_rewrite(m.domain,logic_eq_argument(sets.In,logic_weaken(l2,ea),m.x,true));
  Theorem in_A=swap ? to_dom : m.domain;
  Theorem eb=first_if(body_at(l2,premise,g,in_A,m.x),pair_premise);
  Symbol vf=get_thm(fol_value(m.x,fF))->f, vt=get_thm(fol_value(m.x,tF))->f;
  Theorem et=shape(swap ? logic_eq_symmetry(eb) : eb,eq_value(vf,vt));
  Theorem eu=fol_object_congruence(et,set_bigunion(B));
  Symbol uf=get_thm(fol_value(m.x,set_bigunion(fF)))->f, ut=get_thm(fol_value(m.x,set_bigunion(tF)))->f;
  eu=shape(eu,eq_value(uf,ut));
  Theorem in_body=logic_eq_rewrite(m.body,logic_eq_argument(sets.In,eu,m.y,true));
  Theorem into=lam_member_intro(ta,set_bigunion(tF),m.x,m.y,to_dom,in_body);
  Theorem in_w=logic_eq_rewrite(into,logic_eq_argument(sets.In,logic_eq_symmetry(m.edge),C2,false));
  Theorem in_pow=logic_rewrite(set_subset_intro(f,C2,logic_curry(in_w)),set_powerset_membership(f,C2));
  /* the section condition over the other domain */
  Theorem facts=logic_rewrite(logic_extract(local,set_in(f,P1)),select_member(f,set_powerset(carrier_e(fa,fF)),S1));
  Theorem evaluated=fol_evaluate(f,S2);
  Symbol every=get_thm(evaluated)->f,c=fol_witness(every,false),l3=and2(local,set_in(c,ta));
  Theorem c_to=logic_extract(l3,set_in(c,ta));
  Theorem c_from=logic_eq_rewrite(c_to,logic_eq_argument(sets.In,logic_weaken(l3,ae),c,true)); /* in(c,fa) */
  Theorem sec=fol_all_eliminate(logic_weaken(l3,logic_and_right(facts)),c);
  ThmBody si=parts(get_thm(sec)->y);
  Theorem hit=logic_apply(sec,shape(c_from,si.x));                    /* l3 -> in(app f c, fF_c) */
  Theorem c_A=swap ? c_to : c_from;
  Theorem ec=first_if(body_at(l3,premise,g,c_A,c),pair_premise);
  Symbol cf=get_thm(fol_value(c,fF))->f, ct=get_thm(fol_value(c,tF))->f;
  Theorem ect=shape(swap ? logic_eq_symmetry(ec) : ec,eq_value(cf,ct));
  ThmBody hv=parts(get_thm(hit)->y);
  hit=shape(hit,set_in(hv.x,cf));
  Theorem moved=logic_eq_rewrite(hit,logic_eq_argument(sets.In,ect,hv.x,true));
  Theorem all=logic_rewrite_reverse(fol_all_intro(every,logic_curry(moved)),evaluated);
  Theorem in_P2=logic_rewrite_reverse(bool_implications_conjoin(in_pow,all),set_select_membership(f,set_powerset(C2),S2));
  return theory_scratch_return(mark,set_subset_intro(P1,P2,logic_curry(in_P2)));
}

static Theorem law_lam_e(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),a=pp(1,5),a2=pp(2,5),b=pp(3,5),b2=pp(4,5),rg=rounded(g);
  Symbol h=eqn(rg,a,a2),premise=quant_all(imp2(under(g,a),eq_value(b,b2))),q=and2(and2(h,premise),rg);
  Theorem eqA=logic_apply(logic_extract(q,h),logic_extract(q,rg));
  Theorem fwd=lam_subset(q,premise,g,a,b,a2,b2,eqA,false,false);
  Theorem bwd=lam_subset(q,premise,g,a,b,a2,b2,eqA,true,false);
  Theorem same=logic_rewrite(bool_implications_conjoin(fwd,bwd),set_extensionality(lam_e(a,b),lam_e(a2,b2)));
  return theory_scratch_return(mark,logic_curry(logic_curry(same)));
}
static Theorem law_lam_r(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,6),a=pp(1,6),a2=pp(2,6),b=pp(3,6),b2=pp(4,6),bt=pp(5,6),rg=rounded(g);
  Symbol h=eqn(rg,a,a2),premise=quant_all(imp2(under(g,a),and2(eq_value(b,b2),set_in(b,bt))));
  Symbol q=and2(and2(h,premise),rg);
  Theorem eqA=logic_apply(logic_extract(q,h),logic_extract(q,rg));
  Theorem fwd=lam_subset(q,premise,g,a,b,a2,b2,eqA,false,true);
  Theorem bwd=lam_subset(q,premise,g,a,b,a2,b2,eqA,true,true);
  Theorem same=logic_rewrite(bool_implications_conjoin(fwd,bwd),set_extensionality(lam_e(a,b),lam_e(a2,b2)));
  Theorem typed=logic_apply(logic_from_truth(q,proof_equation(lam_rule(a,b,bt))),fibres(q,premise,g,a,set_in(b,bt)));
  return theory_scratch_return(mark,logic_curry(logic_curry(bool_implications_conjoin(same,typed))));
}
static Theorem law_pi_e(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),a=pp(1,5),a2=pp(2,5),b=pp(3,5),b2=pp(4,5),rg=rounded(g);
  Symbol h=eqn(rg,a,a2),premise=quant_all(imp2(under(g,a),eq_value(b,b2))),q=and2(and2(h,premise),rg);
  Theorem eqA=logic_apply(logic_extract(q,h),logic_extract(q,rg));
  Theorem fwd=pi_subset(q,premise,g,a,b,a2,b2,eqA,false,false);
  Theorem bwd=pi_subset(q,premise,g,a,b,a2,b2,eqA,true,false);
  Theorem same=logic_rewrite(bool_implications_conjoin(fwd,bwd),set_extensionality(pi_e(a,b),pi_e(a2,b2)));
  return theory_scratch_return(mark,logic_curry(logic_curry(same)));
}
static Theorem law_pi_r_prop(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),a=pp(1,5),a2=pp(2,5),b=pp(3,5),b2=pp(4,5),rg=rounded(g);
  Symbol h=eqn(rg,a,a2),premise=quant_all(imp2(under(g,a),and2(eq_value(b,b2),set_in(b,sets.Two))));
  Symbol q=and2(and2(h,premise),rg);
  Theorem eqA=logic_apply(logic_extract(q,h),logic_extract(q,rg));
  Theorem fwd=pi_subset(q,premise,g,a,b,a2,b2,eqA,false,true);
  Theorem bwd=pi_subset(q,premise,g,a,b,a2,b2,eqA,true,true);
  Theorem same=logic_rewrite(bool_implications_conjoin(fwd,bwd),set_extensionality(pi_e(a,b),pi_e(a2,b2)));
  Theorem prop=logic_apply(logic_from_truth(q,proof_equation(pi_prop(a,b))),fibres(q,premise,g,a,set_in(b,sets.Two)));
  return theory_scratch_return(mark,logic_curry(logic_curry(bool_implications_conjoin(same,prop))));
}

#include "prove-lean-universes.inc"
#include "prove-lean-menagerie.inc"
#include "prove-lean-levels.inc"

/* A law about sorts above Prop needs the universe axioms; a law about the
 * menagerie, or about levels, is proved only on a dump that defines them. */
typedef struct { const char *name; Theorem (*prove)(void); bool universes, menagerie, levels, ops; } LawProof;
static Theorem law_comp_app(void) { return eq_introduce(app_context(pp(0,3),pp(1,3),pp(2,3))); }
static Theorem law_comp_lam(void) { return eq_introduce(lam_context(pp(0,3),pp(1,3),pp(2,3))); }
static Theorem law_comp_pi(void) { return eq_introduce(pi_context(pp(0,3),pp(1,3),pp(2,3))); }
static const LawProof proofs[]={
  {"beta-e",law_beta_e},{"beta-step",law_beta_step},{"beta-r",law_beta_r},{"eta-e",law_eta_e},{"eta-r",law_eta_r},
  {"irrel-e",law_irrel_e},{"irrel-r",law_irrel_r},{"symm-e",law_symm_e},{"symm-r",law_symm_r},
  {"trans-e",law_trans_e},{"trans-r",law_trans_r},{"app-e",law_app_e},
  {"lam-e",law_lam_e},{"lam-r",law_lam_r},{"pi-e",law_pi_e},{"pi-r-prop",law_pi_r_prop},
  {"eq-refl",law_eq_refl},{"var-zero",law_var_zero},{"weaken-guard",law_weaken_guard},
  {"weak-r",law_weak_r},{"weak-e",law_weak_e},
  {"lam-refl",law_lam_refl},{"pi-refl-prop",law_pi_refl_prop},{"conv-full",law_conv_full},
  {"app-full",law_app_full},{"cited",law_cited},{"root",law_root},
  {"imp-true",law_imp_true},{"all-true",law_all_true},{"lift-true",law_lift_true},
  {"lift-imp",law_lift_imp},
  {"round-true",law_round_true},{"round-and",law_round_and},{"round-in",law_round_in},
  {"round-lift",law_round_lift},
  {"comp-two",law_comp_two},{"comp-app",law_comp_app},{"comp-lam",law_comp_lam},{"comp-pi",law_comp_pi},
  {"comp-head",law_comp_head},{"comp-lift-cons",law_comp_lift_cons},
  {"comp-lift",law_comp_lift},{"comp-forget",law_comp_forget},{"comp-up",law_comp_up},
  {"trunc-form",law_trunc_form,false,true},{"trunc-intro",law_trunc_intro,false,true},
  {"trunc-elim",law_trunc_elim,false,true},{"sum-inl",law_sum_inl,false,true},
  {"sum-inr",law_sum_inr,false,true},{"sigma-pair",law_sigma_pair,false,true},
  {"unit-intro",law_unit_intro,false,true},{"pi-sum",law_pi_sum,false,true},
  {"pi-sigma",law_pi_sigma,false,true},{"pi-const",law_pi_const,false,true},
  {"pi-empty",law_pi_empty,false,true},{"pi-false",law_pi_false,false,true},
  {"inhabited",law_inhabited,false,true},{"app-false",law_app_false,false,true},
  {"comp-false",law_comp_false,false,true,true},{"comp-true",law_comp_true,false,true},
  {"comp-trunc",law_comp_trunc,false,true},{"comp-sum",law_comp_sum,false,true},
  {"comp-sigma",law_comp_sigma,false,true},
  {"and-head",law_and_head,false,false,true},
  {"lvl-le-base",law_lvl_le_base,false,false,true},{"lvl-le-refl",law_lvl_le_refl,false,false,true},
  {"lvl-le-raise",law_lvl_le_raise,false,false,true},{"lvl-le-join",law_lvl_le_join,false,false,true},
  {"lvl-le-left",law_lvl_le_left,false,false,true},{"lvl-le-right",law_lvl_le_right,false,false,true},
  {"lvl-antisym",law_lvl_antisym,false,false,true},
  {"cong-succ",law_cong_succ,false,false,true},{"cong-pred",law_cong_pred,false,false,true},
  {"cong-join",law_cong_join,false,false,true},{"cong-imax",law_cong_imax,false,false,true},
  {"lvl-imax-zero",law_lvl_imax_zero,false,false,true},{"lvl-imax-pos",law_lvl_imax_pos,false,false,true},
  {"lvl-succ-ne",law_lvl_succ_ne,false,false,true},{"lvl-nat-zero",law_lvl_nat_zero,false,false,true},
  {"lvl-nat-succ",law_lvl_nat_succ,false,false,true},{"lvl-ne-rewrite",law_lvl_ne_rewrite,false,false,true},
  {"lvl-join-zero",law_lvl_join_zero,false,false,true},
  {"lvl-join-ne-l",law_lvl_join_ne_l,false,false,true},{"lvl-join-ne-r",law_lvl_join_ne_r,false,false,true},
  {"lvl-nat-pred",law_lvl_nat_pred,false,false,true},{"lvl-fork",law_lvl_fork,false,false,true},
  {"lvl-nat-join",law_lvl_nat_join,false,false,true},{"lvl-nat-imax",law_lvl_nat_imax,false,false,true},
  {"lvl-succ-join",law_lvl_succ_join,false,false,true},{"lvl-le-succ",law_lvl_le_succ,false,false,true},
  {"lvl-le-mem",law_lvl_le_mem,false,false,true},
  {"sort-zero",law_sort_zero,true,false,true},{"sort-succ",law_sort_succ,true,false,true},
  {"cong-sort",law_cong_sort,true,false,true},{"chain-mono",law_chain_mono,true,false,true},
  {"sort-in-sort",law_sort_in_sort,true,false,true},{"sort-mono",law_sort_mono,true,false,true},
  {"pi-r-sort",law_pi_r_sort,true,false,true},
  {"root-guard",law_root_guard,false,false,true},{"round-nat",law_round_nat,false,false,true,true},
  {"comp-succ",law_comp_succ,false,false,true,true},{"comp-join",law_comp_join,false,false,true,true},
  {"comp-imax",law_comp_imax,false,false,true,true},{"comp-nat",law_comp_nat,false,false,true,true},
  {"round-chain",law_round_chain,true,false,true,true},{"comp-sort",law_comp_sort,true,false,true,true},
  {"comp-chain",law_comp_chain,true,false,true,true},{"chain-one",law_chain_one,true,false,true},
  {"lvl-le-rewrite",law_lvl_le_rewrite,false,false,true},{"imp-refl",law_imp_refl,false,false,true},
  {"and-intro",law_and_intro,false,false,true},{"imp-trans",law_imp_trans,false,false,true},
  {"trunc-only-false",law_trunc_only_false,false,true},{"trunc-holds",law_trunc_holds,false,true},
  {"trunc-sum-false",law_trunc_sum_false,false,true},{"trunc-sigma-prop",law_trunc_sigma_prop,false,true},
  {"trunc-sigma-next",law_trunc_sigma_next,false,true},{"trunc-false-absurd",law_trunc_false_absurd,false,true},
};
static const LawProof *find_proof(const char *name) {
  for (size_t i=0;i<sizeof(proofs)/sizeof(*proofs);++i) if (!strcmp(proofs[i].name,name)) return proofs+i;
  return NULL;
}
static const DefinitionChallenge *find_law(const char *name) {
  size_t count; const DefinitionChallenge *list=lean_law_catalog(&count);
  for (size_t i=0;i<count;++i) if (!strcmp(list[i].name,name)) return list+i;
  return NULL;
}

/* The set library's normalization of a statement, which unfolds every library
 * definition, except that the opaque universe operations stay as they are. */
static bool lean_atomic(Symbol s) {
  const Symbol ops[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,boolean.True,boolean.False,
    boolean.Pair,boolean.P0,boolean.P1,context.Id,context.Comp,context.Let,context.Bvar0,context.Tail,context.Lift,
    conditional.Ite,conditional.RoundBool,equality_axioms.Eq,quantifiers.Choice,quantifiers.Exists,
    quantifiers.All,quantifiers.ExistsAnd,quantifiers.AllImpl,sets.In,sets.Upair,sets.Iunion,sets.Powerset,
    sets.Subset,sets.Singleton,sets.Bigunion,sets.Image,sets.Union2,sets.Two,sets.CartProd,
    universes.RawUniv,universes.IsUnivBase};
  if (s<=Y || prover_library_constructor(s)) return true;
  for (size_t i=0;i<sizeof(ops)/sizeof(*ops);++i) if (s==ops[i]) return true;
  return false;
}
static Theorem lean_normalize_at(Symbol s,Symbol x,Symbol y) {
  if (lean_atomic(s)) return proof_app(s,x,y);
  ScratchMark mark=theory_scratch_mark();
  Theorem d=theory_node(s).definition;
  theory_require(d!=0,"Lean law: library definition");
  ThmBody h=*get_thm(d);
  Theorem a=lean_normalize_at(h.x,x,y), b=h.x==h.y ? a : lean_normalize_at(h.y,x,y);
  Theorem applied=lean_atomic(h.f) ? proof_app(h.f,get_thm(a)->out,get_thm(b)->out) :
    lean_normalize_at(h.f,get_thm(a)->out,get_thm(b)->out);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(d,a,b,applied,result),"Lean law: definition normalization");
  Symbol out=get_thm(result)->out, values=term(boolean.Pair,boolean.True,boolean.False);
  Theorem outer=theory_node(out).definition;
  if (outer && get_thm(outer)->f==conditional.Ite && get_thm(outer)->y==values) {
    Theorem inner=theory_node(get_thm(outer)->x).definition;
    if (inner && get_thm(inner)->f==conditional.Ite && get_thm(inner)->y==values) {
      Theorem reduce=ite_round_idempotent(get_thm(inner)->x);
      result=proof_as_application(proof_trans(proof_symm(reduce),proof_equation(result)),s,x,y);
    }
  }
  return theory_scratch_return(mark,result);
}

/* The number of universes of the loaded foundation, as build-axioms spells
 * it (a decimal numeral, w or V), read off its base predicate; NULL without
 * the universe axioms. */
static const char *universe_spec(const TheoremMetadata *m) {
  static char decimal[1024];
  static unsigned char bits[3000];
  Symbol raw,base,ubd0,ubd1;
  if (!theorem_metadata_symbol_id(m,"universe.RawUniv",&raw)) return NULL;
  theory_require(theorem_metadata_symbol_id(m,"universe.IsUnivBase",&base),"Lean universes: base predicate");
  if (base==boolean.True) return "V";
  ThmBody d=*get_thm(theory_node(base).definition);
  if (d.f==boolean.Or) return "w";
  theory_require(d.f==sets.In && d.x==X,"Lean universes: finite base predicate");
  theory_require(theorem_metadata_symbol_id(m,"universe.UBD0",&ubd0) &&
                 theorem_metadata_symbol_id(m,"universe.UBD1",&ubd1),"Lean universes: base digits");
  size_t n=0;
  for (Symbol t=d.y;t!=boolean.False;) {
    ThmBody h=*get_thm(theory_node(t).definition);
    theory_require(h.x==h.y && (h.f==ubd0 || h.f==ubd1) && n<sizeof(bits),"Lean universes: base digit");
    bits[n++]=h.f==ubd1; t=h.x;
  }
  /* The outermost digit is the least significant: Horner's rule in decimal. */
  size_t len=1; decimal[0]='0';
  for (size_t i=n;i-->0;) {
    unsigned carry=bits[i];
    for (size_t j=len;j-->0;) {
      unsigned v=(unsigned)(decimal[j]-'0')*2+carry;
      decimal[j]=(char)('0'+v%10); carry=v/10;
    }
    if (carry) {
      theory_require(len+2<sizeof(decimal),"Lean universes: count length");
      memmove(decimal+1,decimal,len); decimal[0]=(char)('0'+carry); ++len;
    }
  }
  decimal[len]=0;
  return decimal;
}

/* True = statement, for the statement exactly as lean-laws.c defines it. */
static Theorem prove_law(DefinitionState *s,const DefinitionChallenge *c) {
  axioms_prove_metadata();
  require_lean_app(s); require_lean_lam(s); require_lean_pi(s);
  const LawProof *p=find_proof(c->name);
  theory_require(p!=NULL,"Lean law: proof available");
  level_state=s;
  theory_require(!p->universes || universes.RawUniv,"Lean law: the universe axioms are loaded");
  Symbol statement=definition_require(s,&c->recipe);
  Theorem normalized=proof_symm(p->ops ? proof_equation_symm(ops_normalize_at(statement,X,Y)) :
    p->universes ? proof_equation_symm((p->levels ? level_normalize_at :
    lean_normalize_at)(statement,X,Y)) : set_theory_definition(statement,X,Y));   /* N = statement */
  Theorem equation=proof_equation(p->prove());
  theory_require(get_thm(equation)->f==get_thm(normalized)->out,"Lean law: proven statement matches the law");
  return proof_trans(equation,proof_equation(normalized));
}

/* Conjunction of proved truths: True = and(a,b) from True = a and True = b. */
static Theorem conjoin(Theorem first,Theorem second) {
  Theorem both=proof_congruence(boolean.And,first,second);       /* and(T,T) = and(a,b) */
  return proof_trans(proof_symm(bool_and_idempotent(boolean.True)),both);
}
static void usage(const char *program) {
  fprintf(stderr,"Usage: %s INPUT.umd LAWS.ump LAW... | --challenge INPUT.umd OUT.ump | --list\n"
    "Prove the named laws on INPUT.umd; the proof ends with their conjunction.\n"
    "With --challenge, prove the law that INPUT.umd states as its challenge.\n",program);
}
int main(int argc,char **argv) {
  if (argc==2 && !strcmp(argv[1],"--list")) {
    size_t count; const DefinitionChallenge *list=lean_law_catalog(&count);
    for (size_t i=0;i<count;++i) printf("%-16s %s\n",list[i].name,list[i].description);
    return 0;
  }
  bool challenge_mode=argc==4 && !strcmp(argv[1],"--challenge");
  if (!challenge_mode && argc<4) { usage(argv[0]); return EXIT_FAILURE; }
  const char *input_path=argv[challenge_mode ? 2 : 1],*output_path=argv[challenge_mode ? 3 : 2];
  if (!challenge_mode)
    for (int i=3;i<argc;++i)
      if (!find_law(argv[i]) || !find_proof(argv[i])) { fprintf(stderr,"Unknown law '%s'\n",argv[i]); return EXIT_FAILURE; }
  FILE *input=cli_fopen(input_path,"rb");
  if (!input) return EXIT_FAILURE;
  TheoremMetadata metadata={0};
  theory_require(prover_state_load(input,&metadata,AXIOMS_FINITARY),"load input dump");
  theory_require(fclose(input)==0,"close input dump");
  const char *spec=universe_spec(&metadata);
  Symbol trunc_symbol,imax_symbol;
  bool menagerie=theorem_metadata_symbol_id(&metadata,"lean.model.Trunc.v1",&trunc_symbol);
  bool levels=theorem_metadata_symbol_id(&metadata,"lean.model.Imax.v1",&imax_symbol);
  if (spec) {
    prover_load_universes(spec);
    theory_unary(universes.RawUniv,universes.unary);   /* rawUniv(X,Y) = rawUniv(X,X) */
  }
  /* The laws to prove, in order. */
  const char **names=calloc((size_t)argc,sizeof(*names));
  int count=0;
  Symbol challenge=0;
  if (challenge_mode) {
    theory_require(theorem_metadata_symbol(&metadata,"challenge",&challenge),"challenge role");
    size_t n; const DefinitionChallenge *list=lean_law_catalog(&n);
    for (size_t i=0;i<n;++i) {
      Symbol found;
      if (theorem_metadata_symbol_id(&metadata,list[i].recipe.key,&found) && found==challenge) names[count++]=list[i].name;
    }
    theory_require(count==1,"challenge is one Lean law");
    theory_require(find_proof(names[0])!=NULL,"Lean law: proof available");
  } else {
    for (int i=3;i<argc;++i) {
      if (find_proof(argv[i])->universes && !spec) {
        fprintf(stderr,"Skipping %s: the foundation has no universe axioms\n",argv[i]);
        continue;
      }
      /* A law of both the menagerie and the levels is proved for either. */
      const LawProof *lp=find_proof(argv[i]);
      if (lp->menagerie && !menagerie && !(lp->levels && levels)) {
        fprintf(stderr,"Skipping %s: the dump does not define the menagerie\n",argv[i]);
        continue;
      }
      if (lp->levels && !levels && !(lp->menagerie && menagerie)) {
        fprintf(stderr,"Skipping %s: the dump does not define levels\n",argv[i]);
        continue;
      }
      names[count++]=argv[i];
    }
    theory_require(count>0,"some law to prove");
  }
  DefinitionState *definitions=prover_definitions_begin(&metadata);
  ProofFile proof_file;
  FILE *out=proof_file_open(&proof_file,output_path,true);
  if (!out) return EXIT_FAILURE;
  setvbuf(out,NULL,_IOFBF,1024*1024);
  theory_require(record_proof_begin(out),"begin proof export");
  for (size_t i=0;i<metadata.name_count;++i) record_proof_preserve_symbol(metadata.names[i].symbol);
  for (size_t i=0;i<metadata.infix_count;++i) record_proof_preserve_symbol(metadata.infix[i].symbol);
  ScratchMark mark=theory_scratch_mark();
  proof_cache_begin(4096); proof_cache_identities(32768);
  proof_constants_begin(64);
  conditional_equations_use_ite(true);
  proof_recipes_begin_standard(256,true);
  Theorem result=0;
  for (int i=count-1;i>=0;--i) {
    Theorem law=theory_keep(prove_law(definitions,find_law(names[i])));
    result=result ? theory_keep(conjoin(law,result)) : law;
  }
  /* The conjunction is the last emitted step, so every law is exported. */
  Theorem final=theory_scratch_reserve(4);
  theory_require(rule_proj1(X,Y,final) && rule_proj2(X,Y,final+1) &&
                 rule_refl(boolean.True,final+2) &&
                 rule_substitute1(result,final,final+1,final+2,final+3),"final proof step");
  if (challenge_mode) {
    ThmBody h=*get_thm(final+3);
    theory_require(h.out==boolean.True && h.f==challenge && h.x==X && h.y==Y,"final challenge fact");
  }
  theory_require(record_proof_end() && proof_file_close(&proof_file),"finish proof export");
  fprintf(stderr,"Exported %" PRIu64 " of %" PRIu64 " kernel steps\n",record_proof_steps(),record_proof_input_steps());
  proof_recipes_end(); proof_constants_end(); proof_cache_end();
  theory_scratch_reset(mark);
  definitions_end(definitions);
  free(names);
  free_theorem_metadata(&metadata);
  return 0;
}
