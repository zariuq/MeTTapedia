/* Laws of the Aczel interpretation of a fragment of Lean, proved as
 * Micromath proof recipes, and both declarations of tutorial 013. This program is untrusted: only its
 * kernel instruction stream, replayed by check-solution, carries weight. */
#include <string.h>
#include <stdlib.h>
#include "prover/core/theory-cli.h"
#include "prover/core/library.h"
#include "prover/core/recipes.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/fol.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/basic.h"
#include "prover/sets/context.h"
#include "prover/sets/theorems.h"
#include "axiom-declarations.h"
#include "prover/core/setup.h"
#include "lean-model.h"

#include <stdio.h>
#include "prover/core/theory.h"
#define B context.Bvar0
static Symbol and2(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Symbol p0(Symbol a) { return unary(boolean.P0,a); }
static Symbol p1(Symbol a) { return unary(boolean.P1,a); }
static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Theorem refl(Symbol guard,Symbol value) {
  return logic_from_truth(guard,proof_equation(eq_reflexive(value)));
}
/* The expanded model operations, exactly as the definitions unfold. */
static Symbol lam_e(Symbol A,Symbol e) { return set_iunion(A,set_image(e,pair(ctx_lift(B),B))); }
static Symbol app_e(Symbol f,Symbol x) {
  return set_image(set_select(f,eq_value(p0(B),ctx_lift(x))),p1(B));
}
static Symbol carrier_e(Symbol A,Symbol F) {
  return set_iunion(A,set_image(set_bigunion(F),pair(ctx_lift(B),B)));
}
static Symbol section_e(Symbol A,Symbol F) {
  Symbol fibre=ctx_comp(F,ctx_keep(context.Tail));
  return quant_all_implies(set_in(B,ctx_lift(ctx_lift(A))),set_in(app_e(ctx_lift(B),B),fibre));
}
static Symbol pi_e(Symbol A,Symbol F) { return set_select(set_powerset(carrier_e(A,F)),section_e(A,F)); }
static ThmBody parts(Symbol s) {
  Theorem d=theory_node(s).definition;
  theory_require(d!=0,"Lean interpretation: compound claim");
  return *get_thm(d);
}
/* Rewrite a guarded claim into an expected shape, by bounded exact matching. */
static Theorem shape(Theorem guarded,Symbol expected) {
  if (get_thm(guarded)->y==expected) return guarded;
  Theorem same=fol_equal(get_thm(guarded)->y,expected);
  theory_require(same!=0,"Lean interpretation: expected claim shape");
  return logic_rewrite(guarded,same);
}
/* in(edge,select(set,predicate)) = and(in(edge,set),P(edge)), with the predicate evaluated. */
static Theorem select_member(Symbol edge,Symbol set,Symbol predicate) {
  ScratchMark mark=theory_scratch_mark();
  Theorem law=set_select_membership(edge,set,predicate);
  Theorem value=fol_evaluate(edge,predicate);
  Theorem result=proof_trans(law,proof_congruence(boolean.And,proof_refl(set_in(edge,set)),value));
  return theory_scratch_return(mark,result);
}
/* guard -> in(member,bigunion(family)), from guard -> in(set,family) and guard -> in(member,set). */
static Theorem union_intro(Symbol member,Symbol set,Symbol family,Theorem in_family,Theorem in_set) {
  ScratchMark mark=theory_scratch_mark();
  Theorem unfold=proof_congruence(sets.In,proof_refl(member),set_definition(sets.Bigunion,family,family));
  Theorem law=proof_trans(unfold,set_iunion_membership(member,family,B));
  Theorem result=fol_exists_intro(get_thm(law)->f,set,bool_implications_conjoin(in_family,in_set));
  return theory_scratch_return(mark,logic_rewrite_reverse(result,law));
}
/* guard -> in(pair(x,y),lam_e(A,e)), from guard -> in(x,A) and guard -> in(y,let(x,e)). */
static Theorem lam_member_intro(Symbol A,Symbol e,Symbol x,Symbol y,Theorem in_domain,Theorem in_body) {
  ScratchMark mark=theory_scratch_mark();
  Symbol guard=get_thm(in_domain)->x, edge=pair(x,y);
  Theorem outer=set_iunion_membership(edge,A,set_image(e,pair(ctx_lift(B),B)));
  /* The iunion body at x, as the evaluator states it: in(edge,image(V,M)). */
  ThmBody quantified=parts(get_thm(outer)->f);   /* existsAnd(in(b,lift A), body) */
  Symbol at=get_thm(fol_evaluate(x,quantified.y))->f;
  ThmBody inside=parts(at), image=parts(inside.y);
  theory_require(inside.f==sets.In && image.f==sets.Image,"Lean interpretation: evaluated iunion body");
  Theorem inner=set_image_membership(edge,image.x,image.y);
  Theorem at_y=fol_exists_intro(get_thm(inner)->f,y,bool_implications_conjoin(in_body,refl(guard,edge)));
  at_y=logic_rewrite_reverse(at_y,inner);
  Theorem at_x=fol_exists_intro(get_thm(outer)->f,x,bool_implications_conjoin(in_domain,at_y));
  return theory_scratch_return(mark,logic_rewrite_reverse(at_x,outer));
}
/* From guard -> in(w,lam_e(A,e)), choose x,y with in(x,A), in(y,let(x,e)), eq(w,pair(x,y)). */
typedef struct { Symbol x,y; Theorem domain,body,edge; } LamMember;
static LamMember lam_member_elim(Symbol A,Symbol e,Symbol w,Theorem member) {
  LamMember r;
  Theorem t=logic_rewrite(member,set_iunion_membership(w,A,set_image(e,pair(ctx_lift(B),B))));
  r.x=fol_witness(get_thm(t)->y,true);
  t=fol_exists_eliminate(t);
  ThmBody both=parts(get_thm(t)->y);              /* and(in(x,A), in(w,image(V,M))) */
  theory_require(both.f==boolean.And && both.x==set_in(r.x,A),"Lean interpretation: iunion witness");
  ThmBody inside=parts(both.y);                   /* in(w,image(V,M)) */
  ThmBody image=parts(inside.y);                  /* image(V,M) */
  theory_require(inside.f==sets.In && inside.x==w && image.f==sets.Image,"Lean interpretation: image membership");
  Symbol value=get_thm(fol_value(r.x,e))->f;
  r.domain=logic_and_left(t);
  Theorem u=logic_rewrite(logic_and_right(t),set_image_membership(w,image.x,image.y));
  r.y=fol_witness(get_thm(u)->y,true);
  u=fol_exists_eliminate(u);
  u=shape(u,and2(set_in(r.y,value),eq_value(w,pair(r.x,r.y))));
  r.body=logic_and_left(u); r.edge=logic_and_right(u);
  return r;
}
/* guard -> eq(projection(w),component), from guard -> eq(w,pair(x,y)). */
static Theorem projection(Theorem edge,Symbol w,bool second,Symbol component) {
  Theorem t=logic_eq_argument(second ? boolean.P1 : boolean.P0,edge,w,false);
  return shape(t,eq_value(second ? p1(w) : p0(w),component));
}

/* Independent controls on mathematical sharing. All variants must
 * establish the same judgment against the original challenge. */
static Theorem use_law(const ProofRecipe *recipe,const Symbol *args,const char *switch_name) {
  if (getenv(switch_name)) return recipe->derive_many(args);
  return proof_recipe_apply_many(recipe,args);
}

/* Aczel beta: in(x,A) -> eq(app_e(lam_e(A,e),x),let(x,e)). */
static Theorem beta_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol A=v[0],e=v[1],x=v[2],guard=set_in(x,A);
  Symbol L=lam_e(A,e),test=eq_value(p0(B),ctx_lift(x)),edges=set_select(L,test),F=set_image(edges,p1(B));
  Symbol value=get_thm(fol_value(x,e))->f;
  /* F is a subset of the value. */
  Symbol w=set_subset_witness(F,value), g1=and2(guard,set_in(w,F));
  Theorem m=logic_rewrite(logic_extract(g1,set_in(w,F)),set_image_membership(w,edges,p1(B)));
  Symbol edge=fol_witness(get_thm(m)->y,true);
  m=fol_exists_eliminate(m);
  m=shape(m,and2(set_in(edge,edges),eq_value(w,p1(edge))));
  Theorem selected=logic_rewrite(logic_and_left(m),select_member(edge,L,test));
  selected=shape(selected,and2(set_in(edge,L),eq_value(p0(edge),x)));
  LamMember lm=lam_member_elim(A,e,edge,logic_and_left(selected));
  Theorem x_same=logic_eq_transitive(logic_eq_symmetry(projection(lm.edge,edge,false,lm.x)),logic_and_right(selected));
  Theorem w_same=logic_eq_transitive(logic_and_right(m),projection(lm.edge,edge,true,lm.y));
  Theorem body_same=shape(fol_object_congruence(x_same,e),eq_value(get_thm(fol_value(lm.x,e))->f,value));
  Theorem in_value=logic_eq_rewrite(lm.body,logic_eq_argument(sets.In,body_same,lm.y,true));
  in_value=logic_eq_rewrite(in_value,logic_eq_argument(sets.In,logic_eq_symmetry(w_same),value,false));
  Theorem forward=set_subset_intro(F,value,logic_curry(in_value));
  /* The value is a subset of F. */
  Symbol z=set_subset_witness(value,F), g2=and2(guard,set_in(z,value));
  Symbol zedge=pair(x,z);
  Theorem in_L=lam_member_intro(A,e,x,z,logic_extract(g2,guard),logic_extract(g2,set_in(z,value)));
  Theorem member_law=select_member(zedge,L,test);
  Symbol evaluated_key=get_thm(get_thm(member_law)->f==0 ? 0 : theory_node(get_thm(member_law)->f).definition)->y;
  Theorem key=shape(refl(g2,x),evaluated_key);
  Theorem in_edges=logic_rewrite_reverse(bool_implications_conjoin(in_L,key),member_law);
  Theorem second=shape(refl(g2,z),eq_value(z,p1(zedge)));
  Theorem law=set_image_membership(z,edges,p1(B));
  Theorem in_F=fol_exists_intro(get_thm(law)->f,zedge,bool_implications_conjoin(in_edges,second));
  in_F=logic_rewrite_reverse(in_F,law);
  Theorem backward=set_subset_intro(value,F,logic_curry(in_F));
  Theorem both=bool_implications_conjoin(forward,backward);
  Theorem result=logic_rewrite(both,set_extensionality(F,value));
  /* State the value as let(x,e), keeping the parameter e uncomposed. */
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_refl(F),proof_symm(fol_value(x,e))));
  return theory_scratch_return(mark,result);
}
static Theorem aczel_beta(Symbol A,Symbol e,Symbol x) {
  static const ProofRecipe r={.name="lean model aczel beta.v1",.arity=3,.derive_many=beta_derive};
  const Symbol args[]={A,e,x}; return use_law(&r,args,"MICROMATH_INLINE_BETA");
}

/* Every member of a dependent section is a pair because its carrier
 * is a union of images of pairing. No global pair eta is required. */
static LamMember section_edge(Symbol f,Symbol A,Symbol F,Symbol edge,Theorem section,Theorem member) {
  Symbol C=carrier_e(A,F);
  Theorem facts=logic_rewrite(section,set_select_membership(f,set_powerset(C),section_e(A,F)));
  Theorem bound=logic_rewrite_reverse(logic_and_left(facts),set_powerset_membership(f,C));
  Theorem contains=bool_implication_transitive(bound,set_subset_eliminate(edge,f,C));
  return lam_member_elim(A,set_bigunion(F),edge,logic_apply(contains,member));
}

/* Eta first recovers the element of f selected by an application.
 * In the other direction the given element itself witnesses selection. */
static Theorem eta_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol f=args[0],A=args[1],F=args[2],section=set_in(f,pi_e(A,F));
  Symbol body=app_e(ctx_lift(f),B),L=lam_e(A,body);

  Symbol w=set_subset_witness(L,f),left=and2(section,set_in(w,L));
  LamMember m=lam_member_elim(A,body,w,logic_extract(left,set_in(w,L)));
  Symbol test=eq_value(p0(B),ctx_lift(m.x)),edges=set_select(f,test);
  Theorem y_in=shape(m.body,set_in(m.y,app_e(f,m.x)));
  Theorem selected=logic_rewrite(y_in,set_image_membership(m.y,edges,p1(B)));
  Symbol u=fol_witness(get_thm(selected)->y,true);
  Theorem pair_info=shape(fol_exists_eliminate(selected),and2(set_in(u,edges),eq_value(m.y,p1(u))));
  Theorem info=logic_rewrite(logic_and_left(pair_info),select_member(u,f,test));
  info=shape(info,and2(set_in(u,f),eq_value(p0(u),m.x)));
  Theorem element=logic_and_left(info);
  LamMember p=section_edge(f,A,F,u,logic_extract(left,section),element);
  Theorem xs=logic_eq_transitive(logic_eq_symmetry(logic_and_right(info)),projection(p.edge,u,false,p.x));
  Theorem ys=logic_eq_transitive(logic_and_right(pair_info),projection(p.edge,u,true,p.y));
  Theorem same=logic_eq_transitive(m.edge,logic_eq_congruence(boolean.Pair,xs,ys));
  same=logic_eq_transitive(p.edge,logic_eq_symmetry(same));
  Theorem in_f=logic_eq_rewrite(element,logic_eq_argument(sets.In,same,f,false));
  Theorem forward=set_subset_intro(L,f,logic_curry(in_f));

  Symbol v=set_subset_witness(f,L),right=and2(section,set_in(v,f));
  Theorem member=logic_extract(right,set_in(v,f));
  LamMember q=section_edge(f,A,F,v,logic_extract(right,section),member);
  test=eq_value(p0(B),ctx_lift(q.x));
  Theorem in_edges=logic_rewrite_reverse(bool_implications_conjoin(member,projection(q.edge,v,false,q.x)),
    select_member(v,f,test));
  Theorem image=set_image_membership(q.y,set_select(f,test),p1(B));
  Theorem hit=fol_exists_intro(get_thm(image)->f,v,bool_implications_conjoin(in_edges,
    logic_eq_symmetry(projection(q.edge,v,true,q.y))));
  Theorem y=logic_rewrite_reverse(hit,image);
  Theorem in_L=lam_member_intro(A,body,q.x,q.y,q.domain,y);
  in_L=logic_eq_rewrite(in_L,logic_eq_argument(sets.In,logic_eq_symmetry(q.edge),L,false));
  Theorem backward=set_subset_intro(f,L,logic_curry(in_L));
  return theory_scratch_return(mark,logic_rewrite(bool_implications_conjoin(forward,backward),
    set_extensionality(L,f)));
}

static Theorem aczel_eta(Symbol f,Symbol A,Symbol F) {
  static const ProofRecipe r={.name="lean model aczel eta.v1",.arity=3,.derive_many=eta_derive};
  const Symbol args[]={f,A,F}; return use_law(&r,args,"MICROMATH_INLINE_ETA");
}

/* Application: in(f,pi_e(A,F)) and in(a,A) -> in(app_e(f,a),let(a,F)). */
static Theorem app_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol f=v[0],A=v[1],F=v[2],a=v[3];
  Symbol C=carrier_e(A,F),S=section_e(A,F),P=set_select(set_powerset(C),S);
  Symbol guard=and2(set_in(f,P),set_in(a,A));
  Theorem m=logic_rewrite(logic_extract(guard,set_in(f,P)),select_member(f,set_powerset(C),S));
  Theorem inst=fol_all_eliminate(logic_and_right(m),a);
  Theorem result=logic_apply(inst,logic_extract(guard,set_in(a,A)));
  result=shape(result,set_in(app_e(f,a),get_thm(fol_value(a,F))->f));
  result=logic_rewrite(result,proof_congruence(sets.In,proof_refl(app_e(f,a)),proof_symm(fol_value(a,F))));
  return theory_scratch_return(mark,result);
}
static Theorem app_rule(Symbol f,Symbol A,Symbol F,Symbol a) {
  static const ProofRecipe r={.name="lean model application rule.v1",.arity=4,.derive_many=app_derive};
  const Symbol args[]={f,A,F,a}; return use_law(&r,args,"MICROMATH_INLINE_APP");
}
/* Abstraction: all x in A. in(e,F) -> in(lam_e(A,e),pi_e(A,F)). */
static Theorem lam_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol A=v[0],e=v[1],F=v[2];
  Symbol hyp=quant_all_implies(set_in(B,ctx_lift(A)),set_in(e,F));
  Symbol L=lam_e(A,e),C=carrier_e(A,F),S=section_e(A,F);
  /* L is a subset of the carrier. */
  Symbol w=set_subset_witness(L,C), g1=and2(hyp,set_in(w,L));
  LamMember lm=lam_member_elim(A,e,w,logic_extract(g1,set_in(w,L)));
  Theorem fibre=fol_all_eliminate(logic_extract(g1,hyp),lm.x);
  Symbol ex=get_thm(fol_value(lm.x,e))->f, fx=get_thm(fol_value(lm.x,F))->f;
  fibre=shape(fibre,term(boolean.Impl,set_in(lm.x,A),set_in(ex,fx)));
  Theorem e_in_F=logic_apply(fibre,lm.domain);
  Theorem y_in_union=union_intro(lm.y,ex,fx,e_in_F,lm.body);
  Theorem outer=set_iunion_membership(w,A,set_image(set_bigunion(F),pair(ctx_lift(B),B)));
  ThmBody quantified=parts(get_thm(outer)->f);
  Symbol at=get_thm(fol_evaluate(lm.x,quantified.y))->f;
  ThmBody inside=parts(at), image=parts(inside.y);
  theory_require(inside.f==sets.In && image.f==sets.Image,"Lean interpretation: evaluated carrier body");
  if (image.x!=set_bigunion(fx)) y_in_union=shape(y_in_union,set_in(lm.y,image.x));
  Theorem inner=set_image_membership(w,image.x,image.y);
  Theorem at_y=fol_exists_intro(get_thm(inner)->f,lm.y,bool_implications_conjoin(y_in_union,lm.edge));
  at_y=logic_rewrite_reverse(at_y,inner);
  Theorem at_x=fol_exists_intro(get_thm(outer)->f,lm.x,bool_implications_conjoin(lm.domain,at_y));
  at_x=logic_rewrite_reverse(at_x,outer);
  Theorem subset=set_subset_intro(L,C,logic_curry(at_x));
  /* Every application of L on A lands in the fibre. */
  Theorem evaluated=fol_evaluate(L,S);
  Symbol every=get_thm(evaluated)->f, c=fol_witness(every,false);
  Symbol local=and2(hyp,set_in(c,A));
  Theorem beta=logic_apply(logic_from_truth(local,proof_equation(aczel_beta(A,e,c))),logic_extract(local,set_in(c,A)));
  beta=logic_rewrite(beta,proof_congruence(equality_axioms.Eq,proof_refl(app_e(L,c)),fol_value(c,e)));
  Symbol ec=get_thm(fol_value(c,e))->f, fc=get_thm(fol_value(c,F))->f;
  Theorem fib=fol_all_eliminate(logic_extract(local,hyp),c);
  fib=shape(fib,term(boolean.Impl,set_in(c,A),set_in(ec,fc)));
  Theorem lands=logic_apply(fib,logic_extract(local,set_in(c,A)));
  lands=logic_eq_rewrite(lands,logic_eq_argument(sets.In,logic_eq_symmetry(beta),fc,false));
  Theorem all=fol_all_intro(every,logic_curry(lands));
  all=logic_rewrite_reverse(all,evaluated);
  Theorem both=bool_implications_conjoin(logic_rewrite(subset,set_powerset_membership(L,C)),all);
  return theory_scratch_return(mark,logic_rewrite_reverse(both,set_select_membership(L,set_powerset(C),S)));
}
static Theorem lam_rule(Symbol A,Symbol e,Symbol F) {
  static const ProofRecipe r={.name="lean model abstraction rule.v1",.arity=3,.derive_many=lam_derive};
  const Symbol args[]={A,e,F}; return use_law(&r,args,"MICROMATH_INLINE_LAM");
}

/* True = F(X,Y) gives True = all(F)(X,Y): F holds at every environment, in
 * particular at the counterexample that all's definition selects. */
static Theorem all_of_truth(Theorem f_true) {
  ScratchMark mark=theory_scratch_mark();
  Symbol F=get_thm(f_true)->f, c=quant_choice(unary(boolean.Not,F));
  Theorem definition=quant_all_counterexample(F);                 /* all(F) = round(let(c,F)) */
  Theorem lets=proof_congruence(context.Let,proof_refl(c),f_true); /* let(c,True) = let(c,F) */
  Theorem constant=ctx_assign(c,boolean.True);                     /* let(c,True) = True */
  Theorem body=proof_trans(proof_symm(lets),constant);             /* let(c,F) = True */
  Symbol values=term(boolean.Pair,boolean.True,boolean.False);
  Theorem rounded=proof_congruence(conditional.Ite,body,proof_refl(values)); /* ite(let(c,F),v) = ite(True,v) */
  Theorem truth=proof_symm(logic_proposition(boolean.True));      /* round(True) = True */
  Theorem result=proof_trans(proof_trans(definition,rounded),truth);
  return theory_scratch_return(mark,proof_symm(result));
}
/* True = Q(X,Y) gives True = allImpl(P,Q)(X,Y). */
static Theorem all_implies_of_truth(Symbol premise,Theorem q_true) {
  ScratchMark mark=theory_scratch_mark();
  Symbol Q=get_thm(q_true)->f, atoms[]={premise};
  Theorem lift=proof_congruence(boolean.Impl,proof_refl(premise),q_true); /* Impl(P,True) = Impl(P,Q) */
  Theorem constant=boolean_equation(term(boolean.Impl,premise,boolean.True),boolean.True,1,atoms);
  Theorem implication=proof_trans(proof_symm(constant),lift);              /* True = Impl(P,Q) */
  Theorem all=all_of_truth(implication);
  Theorem definition=quant_all_implies_definition(premise,Q);              /* allImpl(P,Q) = all(Impl(P,Q)) */
  return theory_scratch_return(mark,proof_trans(all,proof_symm(definition)));
}
static Symbol hypothesis(Symbol A,Symbol e,Symbol F) {
  return quant_all_implies(set_in(B,ctx_lift(A)),set_in(e,F));
}
/* pImpliesP : forall p : Prop, p -> p := fun p h => h. Two instances of the
 * abstraction law: the inner one in the context p, the outer one over two. */
static Theorem p_typing(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol two=sets.Two, lifted=ctx_lift(B);
  /* Inner premise: all h in p. h in p. */
  Symbol member=set_in(B,ctx_lift(B));
  Theorem reflexive=proof_symm(bool_implies_refl(member));                 /* True = Impl(m,m) */
  Theorem inner_premise=proof_trans(all_of_truth(reflexive),proof_symm(quant_all_implies_definition(member,member)));
  Theorem inner_law=lam_rule(B,B,lifted);                                   /* True = Impl(H,Q), application form */
  theory_require(get_thm(inner_law)->f==boolean.Impl && get_thm(inner_law)->x==hypothesis(B,B,lifted) &&
    get_thm(inner_law)->y==set_in(lam_e(B,B),pi_e(B,lifted)),"Lean interpretation: inner instance statement");
  Theorem inner=bool_apply_implication(inner_law,inner_premise);           /* True = in(lam(p,h.h),pi(p,h.p)) */
  Theorem outer_premise=all_implies_of_truth(set_in(B,ctx_lift(two)),inner);
  Theorem outer_law=lam_rule(two,lam_e(B,B),pi_e(B,lifted));
  theory_require(get_thm(outer_law)->x==get_thm(outer_premise)->f,"Lean interpretation: outer premise statement");
  Theorem outer=bool_apply_implication(outer_law,outer_premise);
  return theory_scratch_return(mark,outer);
}

/* In the Aczel interpretation, false is empty and true is its singleton. */
static Theorem truth_membership(Symbol x) {
  Theorem first=proof_congruence(sets.In,proof_refl(x),set_truth());
  return proof_trans(first,set_singleton_membership(x,boolean.False));
}
static Theorem two_membership(Symbol p) {
  Theorem two=proof_equation(theory_node(sets.Two).definition);
  return proof_trans(proof_congruence(sets.In,proof_refl(p),two),
                     set_upair_membership(p,boolean.False,boolean.True));
}
static Theorem impossible(Theorem empty,Symbol result) {
  Theorem not_false=proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)));
  return logic_contradiction(empty,logic_from_truth(get_thm(empty)->x,not_false),result);
}
/* Every inhabitant of a proposition is the empty set. */
static Theorem member_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol p=args[0],x=args[1],guard=and2(set_in(p,sets.Two),set_in(x,p));
  Theorem split=logic_rewrite(logic_extract(guard,set_in(p,sets.Two)),two_membership(p));
  Symbol no=and2(guard,eq_value(p,boolean.False)),yes=and2(guard,eq_value(p,boolean.True));
  Theorem absent=logic_eq_rewrite(logic_extract(no,set_in(x,p)),
    logic_eq_argument(sets.In,logic_extract(no,eq_value(p,boolean.False)),x,true));
  Theorem vacuous=impossible(logic_rewrite(absent,set_empty(x)),eq_value(x,boolean.False));
  Theorem present=logic_eq_rewrite(logic_extract(yes,set_in(x,p)),
    logic_eq_argument(sets.In,logic_extract(yes,eq_value(p,boolean.True)),x,true));
  return theory_scratch_return(mark,logic_or_cases(split,vacuous,logic_rewrite(present,truth_membership(x))));
}
static Theorem prop_member(Symbol p,Symbol x) {
  static const ProofRecipe r={.name="lean model proof value.v1",.arity=2,.derive_many=member_derive};
  const Symbol args[]={p,x}; return use_law(&r,args,"MICROMATH_INLINE_MEMBER");
}
static Theorem empty_subset(Symbol guard,Symbol p) {
  Symbol w=set_subset_witness(boolean.False,p), local=and2(guard,set_in(w,boolean.False));
  Theorem absurd=logic_rewrite(logic_extract(local,set_in(w,boolean.False)),set_empty(w));
  return set_subset_intro(boolean.False,p,logic_curry(impossible(absurd,set_in(w,p))));
}

/* A subset p of true is true if it contains the empty set, false otherwise. */
static Theorem prop_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol p=args[0],guard=set_subset(p,boolean.True),member=set_in(boolean.False,p);
  Theorem split=logic_from_truth(guard,proof_symm(bool_or_complement(member)));
  Symbol yes=and2(guard,member),no=and2(guard,unary(boolean.Not,member));
  Symbol w=set_subset_witness(boolean.True,p), local=and2(yes,set_in(w,boolean.True));
  Theorem only=logic_rewrite(logic_extract(local,set_in(w,boolean.True)),truth_membership(w));
  Theorem contains=logic_eq_rewrite(logic_extract(local,member),
    logic_eq_argument(sets.In,logic_eq_symmetry(only),p,false));
  Theorem reverse=set_subset_intro(boolean.True,p,logic_curry(contains));
  Theorem positive=logic_rewrite(bool_implications_conjoin(logic_extract(yes,guard),reverse),
    set_extensionality(p,boolean.True));

  Symbol v=set_subset_witness(p,boolean.False),failed=and2(no,set_in(v,p));
  Theorem elem=logic_extract(failed,set_in(v,p));
  Theorem bound=bool_implication_transitive(logic_extract(failed,guard),
    set_subset_eliminate(v,p,boolean.True));
  Theorem value=logic_rewrite(logic_apply(bound,elem),truth_membership(v));
  Theorem proof=logic_eq_rewrite(elem,logic_eq_argument(sets.In,value,p,false));
  Theorem absurd=logic_contradiction(proof,logic_extract(failed,unary(boolean.Not,member)),set_in(v,boolean.False));
  Theorem empty=set_subset_intro(p,boolean.False,logic_curry(absurd));
  Theorem negative=logic_rewrite(bool_implications_conjoin(empty,empty_subset(no,p)),
    set_extensionality(p,boolean.False));
  Theorem cases=logic_or_cases(split,logic_or_intro(positive,eq_value(p,boolean.False),true),
    logic_or_intro(negative,eq_value(p,boolean.True),false));
  return theory_scratch_return(mark,logic_rewrite_reverse(cases,two_membership(p)));
}
static Theorem prop_intro(Symbol p) {
  static const ProofRecipe r={.name="lean model subset proposition.v1",.arity=1,.derive_many=prop_derive};
  const Symbol args[]={p}; return use_law(&r,args,"MICROMATH_INLINE_INTRO");
}

/* Every possible graph entry has a second component belonging to a
 * member of a fibre. A propositional fibre makes this impossible. */
static Theorem empty_carrier(Symbol A,Symbol F,Symbol edge,Theorem family,Theorem present) {
  ScratchMark mark=theory_scratch_mark();
  Symbol guard=get_thm(family)->x;
  LamMember m=lam_member_elim(A,set_bigunion(F),edge,present);
  Symbol fibre=get_thm(fol_value(m.x,F))->f;
  Theorem body=shape(m.body,set_in(m.y,set_bigunion(fibre)));
  Theorem union_def=proof_congruence(sets.In,proof_refl(m.y),
                                    set_definition(sets.Bigunion,fibre,fibre));
  Theorem opened=logic_rewrite(body,proof_trans(union_def,set_iunion_membership(m.y,fibre,B)));
  Symbol z=fol_witness(get_thm(opened)->y,true);
  Theorem member=shape(fol_exists_eliminate(opened),and2(set_in(z,fibre),set_in(m.y,z)));
  Theorem at=shape(fol_all_eliminate(family,m.x),
                   term(boolean.Impl,set_in(m.x,A),set_in(fibre,sets.Two)));
  Theorem prop=logic_apply(at,m.domain);
  Theorem empty=logic_apply(logic_from_truth(guard,proof_equation(prop_member(fibre,z))),
    bool_implications_conjoin(prop,logic_and_left(member)));
  Theorem absurd=logic_eq_rewrite(logic_and_right(member),logic_eq_argument(sets.In,empty,m.y,true));
  return theory_scratch_return(mark,logic_rewrite(absurd,set_empty(m.y)));
}

/* Product formation into Prop, without any bound on the size of A. */
static Theorem pi_prop_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol A=args[0],F=args[1],C=carrier_e(A,F),S=section_e(A,F),P=pi_e(A,F);
  Symbol family=quant_all_implies(set_in(B,ctx_lift(A)),set_in(F,sets.Two));
  Symbol f=set_subset_witness(P,boolean.True),local=and2(family,set_in(f,P));
  Theorem selection=logic_rewrite(logic_extract(local,set_in(f,P)),
                                  set_select_membership(f,set_powerset(C),S));
  Theorem bounded=logic_rewrite_reverse(logic_and_left(selection),set_powerset_membership(f,C));
  Symbol w=set_subset_witness(f,boolean.False),failed=and2(local,set_in(w,f));
  Theorem inclusion=bool_implication_transitive(logic_weaken(failed,bounded),set_subset_eliminate(w,f,C));
  Theorem entry=logic_apply(inclusion,logic_extract(failed,set_in(w,f)));
  Theorem absurd=empty_carrier(A,F,w,logic_extract(failed,family),entry);
  Theorem empty=set_subset_intro(f,boolean.False,logic_curry(logic_rewrite_reverse(absurd,set_empty(w))));
  Theorem only=logic_rewrite(bool_implications_conjoin(empty,empty_subset(local,f)),
                             set_extensionality(f,boolean.False));
  Theorem subset=set_subset_intro(P,boolean.True,logic_curry(logic_rewrite_reverse(only,truth_membership(f))));
  return theory_scratch_return(mark,bool_implication_transitive(subset,prop_intro(P)));
}
static Theorem pi_prop(Symbol A,Symbol F) {
  static const ProofRecipe r={.name="lean model product into Prop.v1",.arity=2,.derive_many=pi_prop_derive};
  const Symbol args[]={A,F}; return use_law(&r,args,"MICROMATH_INLINE_PI");
}

/* Close z in P(A) iff z subset A over z before changing context.
 * No inverse of the substitution or extra powerset axiom is needed. */
typedef struct { Symbol a,env; Theorem all; } PowerContext;
static Theorem power_member(Symbol z,void *data) {
  PowerContext *p=data;
  Symbol target=ctx_comp(p->a,p->env);
  Symbol left=set_in(z,ctx_comp(set_powerset(p->a),p->env)),right=set_subset(z,target);
  Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,p->all),z);
  result=shape(result,eq_value(left,right));
  Theorem equal=eq_eliminate(proof_as_application(logic_close(result),equality_axioms.Eq,left,right));
  return proof_trans(equal,set_powerset_membership(z,target));
}
static Theorem power_context_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=args[0],env=args[1];
  Symbol pred=eq_value(set_in(B,ctx_lift(set_powerset(a))),set_subset(B,ctx_lift(a)));
  Symbol all=quant_all(pred),w=fol_witness(all,false);
  Theorem member=proof_symm(set_powerset_membership(w,a));
  Theorem instance=proof_equation(eq_introduce(member));
  Theorem law=logic_close(fol_all_intro(all,logic_from_truth(boolean.True,instance)));
  Theorem moved=proof_trans(ctx_transport(law,env),quant_all_context(pred,env));
  PowerContext data={a,env,moved};
  Theorem out=set_equal_membership(ctx_comp(set_powerset(a),env),set_powerset(ctx_comp(a,env)),
                                   power_member,&data);
  return theory_scratch_return(mark,out);
}
static Theorem power_context(Symbol a,Symbol env) {
  static const ProofRecipe r={.name="powerset context.v1",.arity=2,.equation=true,
                             .derive_many=power_context_derive};
  const Symbol args[]={a,env}; return use_law(&r,args,"MICROMATH_INLINE_POWER");
}

/* Changing the environment commutes with the product. The second
 * argument binds one variable, so it travels under the lifted map. */
static Theorem pi_context_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol A=args[0],F=args[1],env=args[2],C=carrier_e(A,F),S=section_e(A,F);
  Theorem move=set_select_context(set_powerset(C),S,env);
  Theorem power=power_context(C,env);
  Symbol domain=ctx_comp(A,env),fibre=quant_rebase(F,env);
  Theorem bound=proof_trans(power,fol_equal(get_thm(power)->f,set_powerset(carrier_e(domain,fibre))));
  /* Put the weakening of the ambient map in composition form before
   * comparing the two sections under their binders. */
  Theorem lift=proof_expand(context.Lift,env,env);
  Theorem base=proof_congruence(boolean.Pair,proof_refl(B),lift);
  Theorem next=proof_congruence(context.Comp,proof_refl(S),base);
  Theorem pose=fol_compose(S,get_thm(base)->f);
  Theorem same=fol_equal(get_thm(pose)->f,section_e(domain,fibre));
  Theorem section=proof_trans(next,proof_trans(pose,same));
  return theory_scratch_return(mark,proof_trans(move,proof_congruence(prover_select(),bound,section)));
}
static Theorem pi_context(Symbol A,Symbol F,Symbol env) {
  static const ProofRecipe r={.name="lean model product context.v1",.arity=3,.equation=true,
                             .derive_many=pi_context_derive};
  const Symbol args[]={A,F,env}; return use_law(&r,args,"MICROMATH_INLINE_CONTEXT");
}

/* Both other term constructors commute with context substitution.
 * Only abstraction transports the new variable unchanged. */
static Theorem lam_context(Symbol A,Symbol e,Symbol env) {
  Theorem move=set_iunion_context(A,set_image(e,pair(ctx_lift(B),B)),env);
  Symbol target=lam_e(ctx_comp(A,env),quant_rebase(e,env));
  return proof_trans(move,fol_equal(get_thm(move)->f,target));
}
static Theorem app_context(Symbol f,Symbol x,Symbol env) {
  Theorem move=fol_compose(app_e(f,x),env);
  Symbol target=app_e(ctx_comp(f,env),ctx_comp(x,env));
  return proof_trans(move,fol_equal(get_thm(move)->f,target));
}

static Theorem truth_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol p=args[0],x=args[1],guard=and2(set_in(p,sets.Two),set_in(x,p));
  Theorem split=logic_rewrite(logic_extract(guard,set_in(p,sets.Two)),two_membership(p));
  Symbol no=and2(guard,eq_value(p,boolean.False)),yes=and2(guard,eq_value(p,boolean.True));
  Theorem absent=logic_eq_rewrite(logic_extract(no,set_in(x,p)),
    logic_eq_argument(sets.In,logic_extract(no,eq_value(p,boolean.False)),x,true));
  Theorem vacuous=impossible(logic_rewrite(absent,set_empty(x)),eq_value(p,boolean.True));
  return theory_scratch_return(mark,logic_or_cases(split,vacuous,logic_extract(yes,eq_value(p,boolean.True))));
}
static Theorem prop_truth(Symbol p,Symbol x) {
  static const ProofRecipe r={.name="lean model inhabited proposition.v1",.arity=2,.derive_many=truth_derive};
  const Symbol args[]={p,x}; return use_law(&r,args,"MICROMATH_INLINE_TRUTH");
}
static Theorem proof_irrel(Symbol p,Symbol a,Symbol b) {
  Symbol guard=and2(set_in(p,sets.Two),and2(set_in(a,p),set_in(b,p)));
  Theorem prop=logic_extract(guard,set_in(p,sets.Two));
  Theorem left=logic_apply(logic_from_truth(guard,proof_equation(prop_member(p,a))),
    bool_implications_conjoin(prop,logic_extract(guard,set_in(a,p))));
  Theorem right=logic_apply(logic_from_truth(guard,proof_equation(prop_member(p,b))),
    bool_implications_conjoin(prop,logic_extract(guard,set_in(b,p))));
  return logic_eq_transitive(left,logic_eq_symmetry(right));
}

/* In context p in Prop the constant family with value p is propositional
 * on p. Product formation gives p -> p in Prop. */
static Theorem self_arrow_prop(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol two=sets.Two,lb=ctx_lift(B),guard=set_in(B,ctx_lift(two));
  Symbol fibre=quant_all_implies(set_in(B,lb),set_in(lb,two));
  Symbol w=fol_witness(fibre,false),local=and2(guard,set_in(w,B));
  Theorem domain=shape(logic_extract(local,guard),set_in(B,two));
  Theorem premises=fol_all_intro(fibre,logic_curry(domain));
  Theorem prop=logic_apply(logic_from_truth(guard,proof_equation(pi_prop(B,lb))),premises);
  return theory_scratch_return(mark,prop);
}

static Theorem generalize(Theorem guarded) {
  ThmBody g=*get_thm(guarded);
  Theorem all=all_of_truth(proof_equation(guarded));
  return proof_trans(all,proof_symm(quant_all_implies_definition(g.x,g.y)));
}

static Theorem p_formation(void) {
  Symbol arrow=pi_e(B,ctx_lift(B));
  return bool_apply_implication(pi_prop(sets.Two,arrow),generalize(self_arrow_prop()));
}

/* Under a binder, the body p -> p becomes the product of the
 * two lifted variables. Use the context law for the bound argument. */
static Theorem weakened_arrow(Symbol pi) {
  Symbol lb=ctx_lift(B),arrow=pi_e(B,lb);
  Theorem weaken=proof_trans(proof_expand(context.Lift,arrow,arrow),pi_context(B,lb,context.Tail));
  weaken=proof_trans(weaken,fol_equal(get_thm(weaken)->f,pi_e(lb,ctx_lift(lb))));
  Theorem inner=proof_congruence(pi,proof_refl(arrow),weaken);
  Theorem lhs=set_theory_definition(pi,arrow,ctx_lift(arrow));
  Theorem rhs=set_theory_definition(pi,arrow,pi_e(lb,ctx_lift(lb)));
  return proof_trans(proof_symm(lhs),proof_trans(inner,rhs));
}

static Theorem t_formation(Symbol pi) {
  ScratchMark mark=theory_scratch_mark();
  Symbol two=sets.Two,lb=ctx_lift(B),arrow=pi_e(B,lb),guard=set_in(B,ctx_lift(two));
  Symbol fibre=quant_all_implies(set_in(B,ctx_lift(arrow)),set_in(ctx_lift(arrow),two));
  Symbol w=fol_witness(fibre,false);
  Theorem premise=fol_all_intro(fibre,logic_curry(logic_under(set_in(w,arrow),self_arrow_prop())));
  Theorem closed=logic_apply(logic_from_truth(guard,proof_equation(pi_prop(arrow,ctx_lift(arrow)))),premise);
  Theorem body=logic_rewrite(closed,proof_congruence(sets.In,weakened_arrow(pi),proof_refl(two)));
  Symbol expected=pi_e(arrow,pi_e(lb,ctx_lift(lb)));
  body=shape(body,set_in(expected,two));
  return theory_scratch_return(mark,bool_apply_implication(pi_prop(two,expected),generalize(body)));
}

/* The truth of pImpliesP follows from the typing of its inhabitant and
 * the independent proof that its type belongs to Prop. */
static Theorem p_statement(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol arrow=pi_e(B,ctx_lift(B)),P=pi_e(sets.Two,arrow),id=lam_e(sets.Two,lam_e(B,B));
  Theorem prop=p_formation();
  Theorem both=bool_implications_conjoin(logic_from_truth(boolean.True,proof_equation(prop)),
    logic_from_truth(boolean.True,proof_equation(p_typing())));
  Theorem inhabitant=bool_apply_implication(prop_truth(P,id),logic_close(both));
  Theorem equation=eq_eliminate(proof_as_application(proof_equation(inhabitant),equality_axioms.Eq,P,boolean.True));
  return theory_scratch_return(mark,proof_symm(equation));
}
static Theorem p_reading(void) {
  Theorem native=all_implies_of_truth(set_in(B,ctx_lift(sets.Two)),proof_symm(bool_implies_refl(B)));
  return eq_introduce(proof_trans(proof_symm(p_statement()),native));
}

/* thmProof applies pImpliesP at the proposition p -> p. The universe
 * premise of this application is exactly the product-formation law. */
static Theorem thm_typing(Symbol pi) {
  ScratchMark mark=theory_scratch_mark();
  Symbol two=sets.Two,lb=ctx_lift(B),arrow=pi_e(B,lb);
  Symbol guard=set_in(B,ctx_lift(two));
  Theorem arrow_prop=self_arrow_prop();

  Symbol identity=lam_e(two,lam_e(B,B));
  Theorem typed=logic_from_truth(guard,proof_equation(p_typing()));
  Theorem application=logic_from_truth(guard,proof_equation(app_rule(identity,two,arrow,arrow)));
  Theorem result=logic_apply(application,bool_implications_conjoin(typed,arrow_prop));
  Symbol value=app_e(identity,arrow),expected=pi_e(arrow,pi_e(lb,ctx_lift(lb)));
  /* First instantiate the arrow at itself. Then align its weakened
   * copy under the second binder with the two lifted variables. */
  Theorem call=proof_trans(proof_expand(context.Let,arrow,arrow),pi_context(B,lb,ctx_extend(arrow)));
  call=proof_trans(call,fol_equal(get_thm(call)->f,pi_e(arrow,ctx_lift(arrow))));
  Theorem type=proof_trans(call,weakened_arrow(pi));
  Theorem body=logic_rewrite(result,proof_congruence(sets.In,proof_refl(value),type));
  body=shape(body,set_in(value,expected));
  Theorem hypothesis=generalize(body);
  return theory_scratch_return(mark,bool_apply_implication(lam_rule(two,value,expected),hypothesis));
}

static bool available(const DefinitionChallenge *c) {
  return strcmp(c->name,"pi-unlifted")!=0;
}
static Theorem prove(DefinitionState *s,const DefinitionChallenge *c) {
  axioms_prove_metadata();
  Symbol challenge=definition_require(s,&c->recipe);
  require_lean_app(s); require_lean_lam(s); require_lean_pi(s);
  Theorem normalized=proof_symm(set_theory_definition(challenge,X,Y)); /* N = challenge */
  Theorem proven;
  if (!strcmp(c->name,"aczel-beta")) proven=aczel_beta(p0(X),p1(X),Y);
  else if (!strcmp(c->name,"aczel-eta")) proven=aczel_eta(p0(X),p1(X),Y);
  else if (!strcmp(c->name,"lam-rule")) proven=lam_rule(p0(X),p1(X),Y);
  else if (!strcmp(c->name,"app-rule")) proven=app_rule(p0(X),p1(X),p0(Y),p1(Y));
  else if (!strcmp(c->name,"prop-member")) proven=prop_member(X,Y);
  else if (!strcmp(c->name,"prop-intro")) proven=prop_intro(X);
  else if (!strcmp(c->name,"pi-prop")) proven=pi_prop(X,Y);
  else if (!strcmp(c->name,"pImpliesP-formation")) proven=p_formation();
  else if (!strcmp(c->name,"thmProof-formation")) proven=t_formation(require_lean_pi(s));
  else if (!strcmp(c->name,"thmProof-typing")) proven=thm_typing(require_lean_pi(s));
  else if (!strcmp(c->name,"power-context")) proven=eq_introduce(power_context(X,Y));
  else if (!strcmp(c->name,"pi-context")) proven=eq_introduce(pi_context(p0(X),p1(X),Y));
  else if (!strcmp(c->name,"lam-context")) proven=eq_introduce(lam_context(p0(X),p1(X),Y));
  else if (!strcmp(c->name,"app-context")) proven=eq_introduce(app_context(p0(X),p1(X),Y));
  else if (!strcmp(c->name,"proof-irrel")) proven=proof_irrel(p0(X),p1(X),Y);
  else if (!strcmp(c->name,"prop-truth")) proven=prop_truth(X,Y);
  else if (!strcmp(c->name,"pImpliesP-statement")) proven=p_statement();
  else if (!strcmp(c->name,"pImpliesP-reading")) proven=p_reading();
  else {
    theory_require(!strcmp(c->name,"pImpliesP-typing"),"unknown interpretation theorem");
    proven=p_typing();
  }
  Theorem equation=proof_equation(proven);
  theory_require(get_thm(equation)->f==get_thm(normalized)->out,"Lean interpretation: proven statement matches the normalized challenge");
  return proof_trans(equation,proof_equation(normalized));
}
int main(int argc,char **argv) { return theory_prover_main(argc,argv,lean013_catalog,available,prove); }
