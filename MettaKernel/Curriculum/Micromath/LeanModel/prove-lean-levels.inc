/* Proofs of the level laws and the laws of sorts at a level (lean-laws.c,
 * lean-levels.c). Included by prove-lean-laws.c, whose helpers it uses.
 *
 * A level is a natural number of the set library: zero is the empty set,
 * the successor is a u {a}, the max is the union, the predecessor is the
 * union of the members. The facts about natural numbers come from the set
 * library's own theorems (nat-cases, nat-successor, ordinal-comparison and
 * the rest), instantiated and expanded into the vocabulary of the
 * statements. Each level law is read under a guard G. */

#include "prover/logic/boolean-prover.h"

/* The set library's theorem NAME at (a,b), expanded: True = statement. */
static DefinitionState *level_state;
static Theorem library_fact(const char *name,Symbol a,Symbol b) {
  const SetTheoryChallenge *c=set_theory_challenge(name);
  theory_require(c!=NULL,"Lean levels: a theorem of the set library");
  Theorem inst=proof_instantiate(require_set_theory_theorem(level_state,c),a,b);
  ThmBody h=*get_thm(inst);
  return proof_trans(proof_equation(inst),set_theory_definition(h.f,h.x,h.y));
}

/* The level operations as their definitions unfold. */
static Symbol lsucc(Symbol a) { return set_union2(a,set_singleton(a)); }
static Symbol lpred(Symbol a) { return set_bigunion(a); }
static Symbol lzero(Symbol a) { return eq_value(a,boolean.False); }
static Symbol lnonzero(Symbol a) { return unary(boolean.Not,lzero(a)); }
static Symbol limax(Symbol a,Symbol b) {
  return term(conditional.Ite,lzero(b),term(boolean.Pair,boolean.False,set_union2(a,b)));
}
/* natural(a), expanded, read off the library's successor theorem. */
static Symbol lnat(Symbol a) { return parts(get_thm(library_fact("nat-successor",a,a))->f).x; }

/* q -> h for every conjunct h of the guard q = and(and(h1,h2),g). */
static Theorem from_premise(Symbol q,Symbol h,Symbol g) {
  return logic_apply(logic_extract(q,h),logic_extract(q,g));
}

static Theorem law_and_head(void) {
  Symbol h=pp(0,2),g=pp(1,2);
  return logic_extract(and2(h,g),h);
}

/* ---- The order: inclusion of levels ---- */

/* q -> subset(false,a). */
static Theorem empty_below(Symbol q,Symbol a) {
  ScratchMark mark=theory_scratch_mark();
  Symbol w=set_subset_witness(boolean.False,a),local=and2(q,set_in(w,boolean.False));
  Theorem absurd=logic_rewrite(logic_extract(local,set_in(w,boolean.False)),set_empty(w));
  Theorem t=set_subset_intro(boolean.False,a,logic_curry(impossible(absurd,set_in(w,a))));
  return theory_scratch_return(mark,t);
}
static Theorem law_lvl_le_base(void) { return empty_below(pp(0,2),pp(1,2)); }
static Theorem law_lvl_le_refl(void) {
  Symbol g=pp(0,2),a=pp(1,2);
  return logic_from_truth(g,set_subset_reflexive(a));
}
/* q -> subset(a,c), from q -> subset(a,b) and q -> subset(b,c). */
static Theorem below_trans(Symbol q,Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc) {
  (void)q;
  return bool_implication_transitive(bool_implications_conjoin(ab,bc),set_subset_transitive(a,b,c));
}
/* q -> subset(a,union2(a,b)) and q -> subset(b,union2(a,b)). */
static Theorem below_join(Symbol q,Symbol a,Symbol b,bool right) {
  ScratchMark mark=theory_scratch_mark();
  Symbol part=right ? b : a,j=set_union2(a,b),w=set_subset_witness(part,j),local=and2(q,set_in(w,part));
  Theorem t=logic_or_intro(logic_extract(local,set_in(w,part)),set_in(w,right ? a : b),right);
  t=logic_rewrite_reverse(t,set_union2_membership(w,a,b));
  return theory_scratch_return(mark,set_subset_intro(part,j,logic_curry(t)));
}
static Theorem law_lvl_le_raise(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h=imp2(g,set_subset(a,b)),q=and2(h,g);
  Theorem ab=from_premise(q,h,g);
  Theorem t=below_trans(q,a,b,lsucc(b),ab,below_join(q,b,set_singleton(b),false));
  return theory_scratch_return(mark,logic_curry(t));
}
static Theorem law_lvl_le_join(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),a=pp(1,4),b=pp(2,4),c=pp(3,4);
  Symbol h1=imp2(g,set_subset(a,c)),h2=imp2(g,set_subset(b,c)),q=and2(and2(h1,h2),g);
  Theorem ac=from_premise(q,h1,g),bc=from_premise(q,h2,g);
  Symbol j=set_union2(a,b),w=set_subset_witness(j,c),local=and2(q,set_in(w,j));
  Theorem cases=logic_rewrite(logic_extract(local,set_in(w,j)),set_union2_membership(w,a,b));
  Symbol la=and2(local,set_in(w,a)),lb=and2(local,set_in(w,b));
  Theorem ina=bool_implication_transitive(logic_weaken(la,ac),set_subset_eliminate(w,a,c));
  ina=logic_apply(ina,logic_extract(la,set_in(w,a)));
  Theorem inb=bool_implication_transitive(logic_weaken(lb,bc),set_subset_eliminate(w,b,c));
  inb=logic_apply(inb,logic_extract(lb,set_in(w,b)));
  Theorem t=logic_or_cases(cases,ina,inb);
  t=set_subset_intro(j,c,logic_curry(t));
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}
static Theorem lvl_le_side(bool right) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),a=pp(1,4),b=pp(2,4),c=pp(3,4),bound=right ? c : b;
  Symbol h=imp2(g,set_subset(a,bound)),q=and2(h,g);
  Theorem t=below_trans(q,a,bound,set_union2(b,c),from_premise(q,h,g),below_join(q,b,c,right));
  return theory_scratch_return(mark,logic_curry(t));
}
static Theorem law_lvl_le_left(void) { return lvl_le_side(false); }
static Theorem law_lvl_le_right(void) { return lvl_le_side(true); }
static Theorem law_lvl_antisym(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,set_subset(a,b)),h2=imp2(g,set_subset(b,a));
  Symbol q=and2(and2(h1,h2),g);
  Theorem both=bool_implications_conjoin(from_premise(q,h1,g),from_premise(q,h2,g));
  Theorem e=logic_rewrite(both,set_extensionality(a,b));
  return theory_scratch_return(mark,logic_curry(logic_curry(e)));
}

/* ---- Congruences under a guard ---- */

/* q -> eq(body at a, body at b), from q -> eq(a,b); body has bvar0 at the
 * changing place and every fixed part lifted. */
static Theorem cong_at(Theorem e,Symbol body,Symbol a,Symbol b,Symbol (*at)(Symbol,Symbol),Symbol fixed) {
  return shape(fol_object_congruence(e,body),eq_value(at(a,fixed),at(b,fixed)));
}
static Symbol at_pred(Symbol a,Symbol unused) { (void)unused; return lpred(a); }
static Symbol at_succ(Symbol a,Symbol unused) { (void)unused; return lsucc(a); }
static Symbol at_join_l(Symbol a,Symbol b) { return set_union2(a,b); }
static Symbol at_join_r(Symbol b,Symbol a) { return set_union2(a,b); }
static Symbol at_imax_l(Symbol a,Symbol b) { return limax(a,b); }
static Symbol at_imax_r(Symbol b,Symbol a) { return limax(a,b); }
static Theorem cong_one(Symbol (*at)(Symbol,Symbol),Symbol body) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h=eqn(g,a,b),q=and2(h,g);
  Theorem t=cong_at(from_premise(q,h,g),body,a,b,at,a);
  return theory_scratch_return(mark,logic_curry(t));
}
static Theorem law_cong_pred(void) { return cong_one(at_pred,lpred(B)); }
static Theorem law_cong_succ(void) { return cong_one(at_succ,lsucc(B)); }
static Theorem cong_two(Symbol (*left)(Symbol,Symbol),Symbol (*right)(Symbol,Symbol),
                        Symbol (*whole)(Symbol,Symbol)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),a=pp(1,5),a2=pp(2,5),b=pp(3,5),b2=pp(4,5);
  Symbol h1=eqn(g,a,a2),h2=eqn(g,b,b2),q=and2(and2(h1,h2),g);
  Theorem first=cong_at(from_premise(q,h1,g),left(B,ctx_lift(b)),a,a2,left,b);
  Theorem second=cong_at(from_premise(q,h2,g),right(B,ctx_lift(a2)),b,b2,right,a2);
  (void)whole;
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_eq_transitive(first,second))));
}
static Theorem law_cong_join(void) { return cong_two(at_join_l,at_join_r,at_join_l); }
static Theorem law_cong_imax(void) { return cong_two(at_imax_l,at_imax_r,at_imax_l); }

/* ---- Zero, nonzero and imax ---- */

/* q -> eq(c,value) for a proposition c with q -> c (value true) or
 * q -> not(c) (value false). */
static Theorem condition_value(Symbol q,Symbol c,Theorem known,bool holds) {
  ScratchMark mark=theory_scratch_mark();
  Symbol value=holds ? boolean.True : boolean.False;
  Symbol lc=and2(q,c),lv=and2(q,value);
  Theorem forward,backward;
  if (holds) {
    forward=logic_curry(logic_from_truth(lc,proof_refl(boolean.True)));
    backward=logic_curry(logic_weaken(lv,known));
  } else {
    forward=logic_curry(logic_contradiction(logic_extract(lc,c),logic_weaken(lc,known),boolean.False));
    backward=logic_curry(impossible(logic_extract(lv,boolean.False),c));
  }
  return theory_scratch_return(mark,logic_equivalence(forward,backward));
}
/* q -> eq(imax(a,b),zero) or q -> eq(imax(a,b),union2(a,b)), from q -> eq(b,zero)
 * or q -> not(eq(b,zero)). */
static Theorem imax_value(Symbol q,Symbol a,Symbol b,Theorem known,bool zero) {
  ScratchMark mark=theory_scratch_mark();
  Symbol c=lzero(b),branches=term(boolean.Pair,boolean.False,set_union2(a,b));
  Theorem cv=condition_value(q,c,known,zero);
  Theorem moved=logic_eq_argument(conditional.Ite,cv,branches,false);
  Theorem pick=zero ? ite_true(boolean.False,set_union2(a,b)) : ite_false(boolean.False,set_union2(a,b));
  Theorem t=logic_eq_transitive(moved,logic_from_truth(q,proof_equation(eq_introduce(pick))));
  return theory_scratch_return(mark,t);
}
static Theorem law_lvl_imax_zero(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h=eqn(g,b,boolean.False),q=and2(h,g);
  return theory_scratch_return(mark,logic_curry(imax_value(q,a,b,from_premise(q,h,g),true)));
}
static Theorem law_lvl_imax_pos(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h=imp2(g,lnonzero(b)),q=and2(h,g);
  return theory_scratch_return(mark,logic_curry(imax_value(q,a,b,from_premise(q,h,g),false)));
}
static Theorem law_lvl_succ_ne(void) {
  Symbol g=pp(0,2),a=pp(1,2);
  return logic_from_truth(g,library_fact("successor-nonzero",a,a));
}
static Theorem law_lvl_nat_zero(void) {
  Symbol g=pp(0,1);
  return logic_from_truth(g,library_fact("nat-zero",X,Y));
}
static Theorem law_lvl_nat_succ(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,2),a=pp(1,2);
  Theorem law=library_fact("nat-successor",a,a);
  Symbol h=imp2(g,parts(get_thm(law)->f).x),q=and2(h,g);
  Theorem t=logic_apply(logic_from_truth(q,law),from_premise(q,h,g));
  return theory_scratch_return(mark,logic_curry(t));
}
/* q -> not(eq(a,zero)), from q -> eq(a,b) and q -> not(eq(b,zero)). */
static Theorem law_lvl_ne_rewrite(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=eqn(g,a,b),h2=imp2(g,lnonzero(b)),q=and2(and2(h1,h2),g);
  Theorem ba=logic_eq_symmetry(from_premise(q,h1,g));
  Theorem e=logic_eq_argument(equality_axioms.Eq,ba,boolean.False,false);
  Theorem ne=logic_eq_congruence(boolean.Not,e,e);
  Theorem t=logic_eq_rewrite(from_premise(q,h2,g),ne);
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}
/* q -> eq(union2(false,false),false). */
static Theorem empty_join(Symbol q) {
  ScratchMark mark=theory_scratch_mark();
  Symbol e=set_union2(boolean.False,boolean.False),w=set_subset_witness(e,boolean.False),local=and2(q,set_in(w,e));
  Theorem in=logic_rewrite(logic_extract(local,set_in(w,e)),
    proof_trans(set_union2_membership(w,boolean.False,boolean.False),bool_or_idempotent(set_in(w,boolean.False))));
  Theorem below=set_subset_intro(e,boolean.False,logic_curry(in));
  Theorem t=logic_rewrite(bool_implications_conjoin(below,empty_below(q,e)),set_extensionality(e,boolean.False));
  return theory_scratch_return(mark,t);
}
/* q -> eq(union2(a,b),zero), from q -> eq(a,zero) and q -> eq(b,zero). */
static Theorem law_lvl_join_zero(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=eqn(g,a,boolean.False),h2=eqn(g,b,boolean.False);
  Symbol q=and2(and2(h1,h2),g);
  Theorem first=cong_at(from_premise(q,h1,g),set_union2(B,ctx_lift(b)),a,boolean.False,at_join_l,b);
  Theorem second=cong_at(from_premise(q,h2,g),set_union2(ctx_lift(boolean.False),B),b,boolean.False,at_join_r,boolean.False);
  Theorem t=logic_eq_transitive(logic_eq_transitive(first,second),empty_join(q));
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}
/* q -> not(c), from (q and c) -> false. */
static Theorem not_intro(Symbol q,Symbol c,Theorem absurd) {
  ScratchMark mark=theory_scratch_mark();
  Symbol atoms[2]={q,c};
  Symbol premise=imp2(and2(q,c),boolean.False),goal=imp2(q,unary(boolean.Not,c));
  Theorem taut=proof_as_application(proof_equation(boolean_tautology(imp2(premise,goal),2,atoms)),
    boolean.Impl,premise,goal);
  Theorem r=bool_apply_implication(taut,proof_equation(absurd));
  r=proof_as_application(proof_equation(r),boolean.Impl,q,unary(boolean.Not,c));
  return theory_scratch_return(mark,r);
}
/* q -> not(eq(union2(a,b),zero)), from q -> not(eq(part,zero)). */
static Theorem join_nonzero(Symbol q,Symbol a,Symbol b,bool right,Theorem part_ne) {
  ScratchMark mark=theory_scratch_mark();
  Symbol part=right ? b : a,j=set_union2(a,b),zj=lzero(j),local=and2(q,zj);
  Theorem under=below_join(local,a,b,right);
  Theorem moved=shape(fol_predicate_congruence(logic_extract(local,zj),set_subset(ctx_lift(part),B)),
    eq_value(set_subset(part,j),set_subset(part,boolean.False)));
  Theorem to_zero=logic_eq_rewrite(under,moved);
  Theorem z=logic_rewrite(bool_implications_conjoin(to_zero,empty_below(local,part)),set_extensionality(part,boolean.False));
  Theorem bad=logic_contradiction(z,logic_weaken(local,part_ne),boolean.False);
  return theory_scratch_return(mark,not_intro(q,zj,bad));
}
static Theorem join_ne(bool right) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),part=right ? b : a;
  Symbol h=imp2(g,lnonzero(part)),q=and2(h,g);
  return theory_scratch_return(mark,logic_curry(join_nonzero(q,a,b,right,from_premise(q,h,g))));
}
static Theorem law_lvl_join_ne_l(void) { return join_ne(false); }
static Theorem law_lvl_join_ne_r(void) { return join_ne(true); }

/* ---- Natural numbers: cases, predecessor, comparison ---- */

/* q -> natural(x), from q -> eq(x,y) and q -> natural(y): x is a member of
 * the natural number succ(y), since x = y. */
static Theorem nat_by_eq(Symbol q,Symbol x,Symbol y,Theorem e,Theorem ny) {
  ScratchMark mark=theory_scratch_mark();
  Symbol sy=lsucc(y);
  Theorem nsy=logic_apply(logic_from_truth(q,library_fact("nat-successor",y,y)),ny);
  Theorem in_single=logic_rewrite_reverse(e,set_singleton_membership(x,y));
  Theorem in_succ=logic_or_intro(in_single,set_in(x,y),true);
  in_succ=logic_rewrite_reverse(in_succ,set_union2_membership(x,y,set_singleton(y)));
  Theorem t=logic_apply(logic_from_truth(q,library_fact("nat-member",sy,x)),bool_implications_conjoin(nsy,in_succ));
  return theory_scratch_return(mark,t);
}
/* q -> eq(bigunion(false),false). */
static Theorem empty_union(Symbol q) {
  ScratchMark mark=theory_scratch_mark();
  Symbol e=set_bigunion(boolean.False),w=set_subset_witness(e,boolean.False),local=and2(q,set_in(w,e));
  Theorem m=proof_congruence(sets.In,proof_refl(w),set_definition(sets.Bigunion,boolean.False,boolean.False));
  m=proof_trans(m,set_iunion_membership(w,boolean.False,B));
  Theorem some=logic_rewrite(logic_extract(local,set_in(w,e)),m);
  Theorem inside=fol_exists_eliminate(some);
  Symbol y=fol_witness(get_thm(some)->y,true);
  Theorem in_empty=logic_rewrite(shape(logic_and_left(inside),set_in(y,boolean.False)),set_empty(y));
  Theorem below=set_subset_intro(e,boolean.False,logic_curry(impossible(in_empty,set_in(w,boolean.False))));
  Theorem t=logic_rewrite(bool_implications_conjoin(below,empty_below(q,e)),set_extensionality(e,boolean.False));
  return theory_scratch_return(mark,t);
}
/* q -> or(c,not(c)). */
static Theorem excluded(Symbol q,Symbol c) {
  return logic_from_truth(q,proof_equation(proof_symm(bool_or_complement(c))));
}
static Theorem law_lvl_nat_pred(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,2),a=pp(1,2),h=imp2(g,lnat(a)),q=and2(h,g),c=lzero(a);
  Theorem na=from_premise(q,h,g);
  /* zero: the predecessor of zero is zero */
  Symbol l0=and2(q,c);
  Theorem p0=cong_at(logic_extract(l0,c),lpred(B),a,boolean.False,at_pred,a);
  p0=logic_eq_transitive(p0,empty_union(l0));
  Theorem zero_case=nat_by_eq(l0,lpred(a),boolean.False,p0,logic_from_truth(l0,library_fact("nat-zero",X,Y)));
  /* nonzero: the library's predecessor */
  Symbol l1=and2(q,unary(boolean.Not,c));
  Theorem pred=logic_apply(logic_from_truth(l1,library_fact("nat-predecessor",a,a)),
    bool_implications_conjoin(logic_weaken(l1,na),logic_extract(l1,unary(boolean.Not,c))));
  Theorem t=logic_or_cases(excluded(q,c),zero_case,logic_and_left(pred));
  return theory_scratch_return(mark,logic_curry(t));
}
static Theorem law_lvl_fork(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),p=pp(2,3),c=lzero(a),sp=lsucc(lpred(a));
  Symbol h0=imp2(g,lnat(a)),h1=imp2(and2(c,g),p),h2=imp2(and2(eq_value(a,sp),g),p);
  Symbol q=and2(and2(and2(h0,h1),h2),g);
  Symbol l0=and2(q,c),l1=and2(q,unary(boolean.Not,c));
  Theorem zero_case=logic_apply(logic_extract(l0,h1),bool_implications_conjoin(logic_extract(l0,c),logic_extract(l0,g)));
  Theorem na=logic_weaken(l1,from_premise(q,h0,g));
  Theorem pred=logic_apply(logic_from_truth(l1,library_fact("nat-predecessor",a,a)),
    bool_implications_conjoin(na,logic_extract(l1,unary(boolean.Not,c))));
  Theorem back=logic_eq_symmetry(logic_and_right(pred));
  Theorem succ_case=logic_apply(logic_extract(l1,h2),bool_implications_conjoin(back,logic_extract(l1,g)));
  Theorem t=logic_or_cases(excluded(q,c),zero_case,succ_case);
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(t))));
}

/* ---- Comparison of natural numbers ---- */

/* q -> subset(bigunion(a),a), the transitivity inside natural(a). */
static Theorem nat_transitive(Theorem na) { return logic_and_left(logic_and_left(na)); }
/* q -> or(in(a,b),or(eq(a,b),in(b,a))). */
static Theorem compare(Symbol q,Symbol a,Symbol b,Theorem na,Theorem nb) {
  return logic_apply(logic_from_truth(q,library_fact("ordinal-comparison",a,b)),
    bool_implications_conjoin(logic_and_left(na),logic_and_left(nb)));
}
/* q -> in(w,a) for the subset witness, under local = and(q,in(w,a)). */
/* q -> subset(a,b), from q -> in(a,b) and q -> natural(b). */
static Theorem member_below(Symbol q,Symbol a,Symbol b,Theorem in_ab,Theorem nb) {
  ScratchMark mark=theory_scratch_mark();
  Symbol w=set_subset_witness(a,b),local=and2(q,set_in(w,a));
  Theorem t=set_theory_transitive_member(b,a,w,logic_weaken(local,nat_transitive(nb)),logic_weaken(local,in_ab),
    logic_extract(local,set_in(w,a)));
  return theory_scratch_return(mark,set_subset_intro(a,b,logic_curry(t)));
}
/* q -> subset(union2(x,y),z), from q -> subset(x,z) and q -> subset(y,z). */
static Theorem join_below(Symbol q,Symbol x,Symbol y,Symbol z,Theorem xz,Theorem yz) {
  ScratchMark mark=theory_scratch_mark();
  Symbol j=set_union2(x,y),w=set_subset_witness(j,z),local=and2(q,set_in(w,j));
  Theorem cases=logic_rewrite(logic_extract(local,set_in(w,j)),set_union2_membership(w,x,y));
  Symbol lx=and2(local,set_in(w,x)),ly=and2(local,set_in(w,y));
  Theorem inx=logic_apply(bool_implication_transitive(logic_weaken(lx,xz),set_subset_eliminate(w,x,z)),
    logic_extract(lx,set_in(w,x)));
  Theorem iny=logic_apply(bool_implication_transitive(logic_weaken(ly,yz),set_subset_eliminate(w,y,z)),
    logic_extract(ly,set_in(w,y)));
  return theory_scratch_return(mark,set_subset_intro(j,z,logic_curry(logic_or_cases(cases,inx,iny))));
}
/* q -> eq(union2(x,y),y) from q -> subset(x,y), and q -> eq(union2(x,y),x) from q -> subset(y,x). */
static Theorem join_absorb(Symbol q,Symbol x,Symbol y,Theorem sub,bool keep_right) {
  ScratchMark mark=theory_scratch_mark();
  Symbol j=set_union2(x,y),big=keep_right ? y : x;
  Theorem refl_big=logic_from_truth(q,set_subset_reflexive(big));
  Theorem down=keep_right ? join_below(q,x,y,y,sub,refl_big) : join_below(q,x,y,x,refl_big,sub);
  Theorem up=below_join(q,x,y,keep_right);
  Theorem t=logic_rewrite(bool_implications_conjoin(down,up),set_extensionality(j,big));
  return theory_scratch_return(mark,t);
}
/* q -> subset(succ(a),b), from q -> in(a,b) and q -> natural(b). */
static Theorem succ_below(Symbol q,Symbol a,Symbol b,Theorem in_ab,Theorem nb) {
  ScratchMark mark=theory_scratch_mark();
  Symbol s=set_singleton(a),w=set_subset_witness(s,b),local=and2(q,set_in(w,s));
  Theorem eqw=logic_rewrite(logic_extract(local,set_in(w,s)),set_singleton_membership(w,a));
  Theorem inw=logic_eq_rewrite(logic_weaken(local,in_ab),
    shape(fol_predicate_congruence(logic_eq_symmetry(eqw),set_in(B,ctx_lift(b))),eq_value(set_in(a,b),set_in(w,b))));
  Theorem single=set_subset_intro(s,b,logic_curry(inw));
  Theorem t=join_below(q,a,s,b,member_below(q,a,b,in_ab,nb),single);
  return theory_scratch_return(mark,t);
}
/* q -> natural(union2(a,b)). */
static Theorem nat_join(Symbol q,Symbol a,Symbol b,Theorem na,Theorem nb) {
  ScratchMark mark=theory_scratch_mark();
  Symbol j=set_union2(a,b),ab=set_in(a,b),e=eq_value(a,b),ba=set_in(b,a),rest=term(boolean.Or,e,ba);
  Symbol l1=and2(q,ab),lr=and2(q,rest),l2=and2(lr,e),l3=and2(lr,ba);
  Theorem c1=nat_by_eq(l1,j,b,join_absorb(l1,a,b,member_below(l1,a,b,logic_extract(l1,ab),logic_weaken(l1,nb)),true),
    logic_weaken(l1,nb));
  Theorem eab=logic_extract(l2,e);
  Theorem jb=logic_eq_transitive(cong_at(eab,set_union2(B,ctx_lift(b)),a,b,at_join_l,b),
    join_absorb(l2,b,b,logic_from_truth(l2,set_subset_reflexive(b)),true));
  Theorem c2=nat_by_eq(l2,j,b,jb,logic_weaken(l2,nb));
  Theorem c3=nat_by_eq(l3,j,a,join_absorb(l3,a,b,member_below(l3,b,a,logic_extract(l3,ba),logic_weaken(l3,na)),false),
    logic_weaken(l3,na));
  Theorem t=logic_or_cases(compare(q,a,b,na,nb),c1,logic_or_cases(logic_extract(lr,rest),c2,c3));
  return theory_scratch_return(mark,t);
}
static Theorem law_lvl_nat_join(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,lnat(a)),h2=imp2(g,lnat(b)),q=and2(and2(h1,h2),g);
  Theorem t=nat_join(q,a,b,from_premise(q,h1,g),from_premise(q,h2,g));
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}
static Theorem law_lvl_nat_imax(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,lnat(a)),h2=imp2(g,lnat(b)),q=and2(and2(h1,h2),g);
  Symbol c=lzero(b),l0=and2(q,c),l1=and2(q,unary(boolean.Not,c)),m=limax(a,b);
  Theorem zero=nat_by_eq(l0,m,boolean.False,imax_value(l0,a,b,logic_extract(l0,c),true),
    logic_from_truth(l0,library_fact("nat-zero",X,Y)));
  Theorem pos=nat_by_eq(l1,m,set_union2(a,b),imax_value(l1,a,b,logic_extract(l1,unary(boolean.Not,c)),false),
    nat_join(l1,a,b,logic_weaken(l1,from_premise(q,h1,g)),logic_weaken(l1,from_premise(q,h2,g))));
  Theorem t=logic_or_cases(excluded(q,c),zero,pos);
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}

/* q -> in(a,succ(a)). */
static Theorem in_own_succ(Symbol q,Symbol a) {
  ScratchMark mark=theory_scratch_mark();
  Theorem single=logic_from_truth(q,proof_equation(proof_symm(set_singleton_contains(a))));
  Theorem t=logic_or_intro(shape(single,set_in(a,set_singleton(a))),set_in(a,a),true);
  t=logic_rewrite_reverse(t,set_union2_membership(a,a,set_singleton(a)));
  return theory_scratch_return(mark,t);
}
/* q -> subset(succ(a),succ(b)), from q -> in(a,b) and q -> natural(b). */
static Theorem succ_below_succ(Symbol q,Symbol a,Symbol b,Theorem in_ab,Theorem nb) {
  return below_trans(q,lsucc(a),b,lsucc(b),succ_below(q,a,b,in_ab,nb),below_join(q,b,set_singleton(b),false));
}
/* q -> eq(succ(union2(a,b)),union2(succ(a),succ(b))). */
static Theorem succ_join(Symbol q,Symbol a,Symbol b,Theorem na,Theorem nb) {
  ScratchMark mark=theory_scratch_mark();
  Symbol j=set_union2(a,b),sa=lsucc(a),sb=lsucc(b),sj=set_union2(sa,sb);
  Symbol ab=set_in(a,b),e=eq_value(a,b),ba=set_in(b,a),rest=term(boolean.Or,e,ba);
  Symbol l1=and2(q,ab),lr=and2(q,rest),l2=and2(lr,e),l3=and2(lr,ba);
  /* a in b: both sides are succ(b) */
  Theorem jb=join_absorb(l1,a,b,member_below(l1,a,b,logic_extract(l1,ab),logic_weaken(l1,nb)),true);
  Theorem left1=cong_at(jb,lsucc(B),j,b,at_succ,j);
  Theorem right1=join_absorb(l1,sa,sb,succ_below_succ(l1,a,b,logic_extract(l1,ab),logic_weaken(l1,nb)),true);
  Theorem c1=logic_eq_transitive(left1,logic_eq_symmetry(right1));
  /* a = b: both sides are succ(b) */
  Theorem eab=logic_extract(l2,e);
  Theorem jb2=logic_eq_transitive(cong_at(eab,set_union2(B,ctx_lift(b)),a,b,at_join_l,b),
    join_absorb(l2,b,b,logic_from_truth(l2,set_subset_reflexive(b)),true));
  Theorem left2=cong_at(jb2,lsucc(B),j,b,at_succ,j);
  Theorem sab=cong_at(eab,lsucc(B),a,b,at_succ,a);
  Theorem right2=logic_eq_transitive(cong_at(sab,set_union2(B,ctx_lift(sb)),sa,sb,at_join_l,sb),
    join_absorb(l2,sb,sb,logic_from_truth(l2,set_subset_reflexive(sb)),true));
  Theorem c2=logic_eq_transitive(left2,logic_eq_symmetry(right2));
  /* b in a: both sides are succ(a) */
  Theorem ja=join_absorb(l3,a,b,member_below(l3,b,a,logic_extract(l3,ba),logic_weaken(l3,na)),false);
  Theorem left3=cong_at(ja,lsucc(B),j,a,at_succ,j);
  Theorem right3=join_absorb(l3,sa,sb,succ_below_succ(l3,b,a,logic_extract(l3,ba),logic_weaken(l3,na)),false);
  Theorem c3=logic_eq_transitive(left3,logic_eq_symmetry(right3));
  Theorem t=logic_or_cases(compare(q,a,b,na,nb),c1,logic_or_cases(logic_extract(lr,rest),c2,c3));
  return theory_scratch_return(mark,t);
}
static Theorem law_lvl_succ_join(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,lnat(a)),h2=imp2(g,lnat(b)),q=and2(and2(h1,h2),g);
  Theorem t=succ_join(q,a,b,from_premise(q,h1,g),from_premise(q,h2,g));
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}
static Theorem law_lvl_le_succ(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,lnat(a)),h2=imp2(g,lnat(b)),h3=imp2(g,set_subset(a,b));
  Symbol q=and2(and2(and2(h1,h2),h3),g);
  Theorem na=from_premise(q,h1,g),nb=from_premise(q,h2,g),sub=from_premise(q,h3,g);
  Symbol sa=lsucc(a),sb=lsucc(b),ab=set_in(a,b),e=eq_value(a,b),ba=set_in(b,a),rest=term(boolean.Or,e,ba);
  Symbol l1=and2(q,ab),lr=and2(q,rest),l2=and2(lr,e),l3=and2(lr,ba);
  Theorem c1=succ_below_succ(l1,a,b,logic_extract(l1,ab),logic_weaken(l1,nb));
  Theorem sab=cong_at(logic_extract(l2,e),lsucc(B),a,b,at_succ,a);
  Theorem c2=logic_eq_rewrite(logic_from_truth(l2,set_subset_reflexive(sa)),
    shape(fol_predicate_congruence(sab,set_subset(ctx_lift(sa),B)),eq_value(set_subset(sa,sa),set_subset(sa,sb))));
  /* b in a, a below b: b in b, which no set is */
  Theorem bb=logic_apply(bool_implication_transitive(logic_weaken(l3,sub),set_subset_eliminate(b,a,b)),
    logic_extract(l3,ba));
  Theorem never=logic_from_truth(l3,library_fact("membership-irreflexive",b,b));
  Theorem c3=logic_contradiction(bb,never,set_subset(sa,sb));
  Theorem t=logic_or_cases(compare(q,a,b,na,nb),c1,logic_or_cases(logic_extract(lr,rest),c2,c3));
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(t))));
}
static Theorem law_lvl_le_mem(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,lnat(a)),h2=imp2(g,lnat(b)),h3=imp2(g,set_subset(lsucc(a),b));
  Symbol q=and2(and2(and2(h1,h2),h3),g);
  Theorem t=logic_apply(bool_implication_transitive(from_premise(q,h3,g),set_subset_eliminate(a,lsucc(a),b)),
    in_own_succ(q,a));
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(t))));
}

/* ---- Sorts at a level (with the universe axioms) ---- */

/* The sort laws are read with the next sort, the sort of a level and natural
 * recursion kept as operations: their proofs use the recursion's two
 * equations, never its expansion. Every other definition is expanded as for
 * the universe laws. */
static bool lean_atomic(Symbol s);
static Theorem lean_normalize_at(Symbol s,Symbol x,Symbol y);
static bool level_atomic(Symbol s) {
  return lean_atomic(s) || s==require_lean_next(level_state) || s==require_lean_sort_of(level_state) ||
    s==require_natural_recursion(level_state) || s==require_natural(level_state);
}
/* The substitution and rounding laws of the level operations read every level
 * and sort operation as an operation. */
static bool ops_atomic(Symbol s) {
  if (lean_atomic(s) || s==require_natural(level_state) || s==require_successor(level_state) ||
      s==require_lean_imax(level_state)) return true;
  return universes.RawUniv && (s==require_lean_next(level_state) || s==require_lean_sort_of(level_state) ||
    s==require_lean_chain(level_state) || s==require_natural_recursion(level_state));
}
static Theorem normalize_with(bool (*atomic)(Symbol),Symbol s,Symbol x,Symbol y) {
  if (s==sets.Two && (x!=X || y!=Y)) {                 /* Prop is the same set in every context */
    Theorem c=proof_constant_substitute(s,x,y);
    if (c) return c;
  }
  if (atomic(s)) return proof_app(s,x,y);
  ScratchMark mark=theory_scratch_mark();
  Theorem d=theory_node(s).definition;
  theory_require(d!=0,"Lean levels: library definition");
  ThmBody h=*get_thm(d);
  Theorem a=normalize_with(atomic,h.x,x,y), b=h.x==h.y ? a : normalize_with(atomic,h.y,x,y);
  Theorem applied=atomic(h.f) ? proof_app(h.f,get_thm(a)->out,get_thm(b)->out) :
    normalize_with(atomic,h.f,get_thm(a)->out,get_thm(b)->out);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(d,a,b,applied,result),"Lean levels: definition normalization");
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
static Theorem level_normalize_at(Symbol s,Symbol x,Symbol y) { return normalize_with(level_atomic,s,x,y); }
static Theorem ops_normalize_at(Symbol s,Symbol x,Symbol y) { return normalize_with(ops_atomic,s,x,y); }
/* The set library's theorem NAME at (a,b), read as the sort laws are. */
static Theorem library_fact_u(const char *name,Symbol a,Symbol b) {
  const SetTheoryChallenge *c=set_theory_challenge(name);
  theory_require(c!=NULL,"Lean levels: a theorem of the set library");
  Theorem inst=proof_instantiate(require_set_theory_theorem(level_state,c),a,b);
  ThmBody h=*get_thm(inst);
  return proof_trans(proof_equation(inst),proof_equation_symm(level_normalize_at(h.f,h.x,h.y)));
}
static Symbol sort_sym(void) { return require_lean_sort_of(level_state); }
static Symbol next_sym(void) { return require_lean_next(level_state); }
static Symbol sort_a(Symbol n) { return unary(sort_sym(),n); }
static Symbol next_a(Symbol s) { return unary(next_sym(),s); }
/* natural(n), kept as an operation in the sort laws. */
static Symbol nat_a(Symbol n) { return unary(require_natural(level_state),n); }
static Symbol chain_e(Symbol n) {
  return get_thm(level_normalize_at(require_lean_chain(level_state),n,n))->out;
}
/* The step of the recursion that defines the sorts: (p, v). next v. */
static Symbol sort_step(void) { return next_a(unary(boolean.P1,B)); }
/* sortOf(n) unfolded once, read as the sort laws read terms: out =
 * naturalRecursion(pair(two,n),step), f(x,y) = sortOf(n). */
static Theorem sort_unfold_raw(Symbol n) {
  ScratchMark mark=theory_scratch_mark();
  Symbol s=sort_sym();
  Theorem d=theory_node(s).definition;
  theory_require(d!=0,"Lean levels: the definition of the sort of a level");
  ThmBody h=*get_thm(d);
  Theorem a=level_normalize_at(h.x,n,n), b=h.x==h.y ? a : level_normalize_at(h.y,n,n);
  Theorem applied=level_atomic(h.f) ? proof_app(h.f,get_thm(a)->out,get_thm(b)->out) :
    level_normalize_at(h.f,get_thm(a)->out,get_thm(b)->out);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(d,a,b,applied,result),"Lean levels: the sort of a level unfolds");
  return theory_scratch_return(mark,result);
}
static Symbol rec_term(Symbol n) { return get_thm(sort_unfold_raw(n))->out; }
/* sortOf(n) = naturalRecursion(pair(two,n),step). */
static Theorem sort_unfold(Symbol n) { return proof_equation_symm(sort_unfold_raw(n)); }

static Theorem law_sort_zero(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,1);
  Theorem law=library_fact_u("nat-recursion-zero",sets.Two,sort_step());   /* eq(rec(pair(two,0),step),two) */
  Theorem t=logic_from_truth(g,law);
  t=logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_symm(sort_unfold(boolean.False)),proof_refl(sets.Two)));
  return theory_scratch_return(mark,t);
}
/* q -> eq(sortOf(succ n),next(sortOf n)), from q -> natural(n). */
static Theorem sort_succ(Symbol q,Symbol n,Theorem nn) {
  ScratchMark mark=theory_scratch_mark();
  Symbol step=sort_step(),x=pair(sets.Two,n),rn=rec_term(n),rsn=rec_term(lsucc(n));
  Theorem law=library_fact_u("nat-recursion-successor",x,step);
  ThmBody imp=parts(get_thm(law)->f);
  Theorem t=logic_apply(logic_from_truth(q,law),shape(nn,imp.x));
  ThmBody e=parts(get_thm(t)->y);
  FolFold fold; fol_fold_begin(&fold,next_sym());
  Theorem value=fol_value(pair(n,rn),parts(e.y).y);
  fol_fold_end(&fold);
  t=logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_refl(e.x),value));
  theory_require(e.x==rsn,"Lean levels: the recursion at a successor");
  t=logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_symm(sort_unfold(lsucc(n))),
    proof_diagonal_congruence(next_sym(),proof_symm(sort_unfold(n)))));
  return theory_scratch_return(mark,t);
}
static Theorem law_sort_succ(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,2),n=pp(1,2),h=imp2(g,nat_a(n)),q=and2(h,g);
  return theory_scratch_return(mark,logic_curry(sort_succ(q,n,from_premise(q,h,g))));
}
static Theorem law_cong_sort(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h=eqn(g,a,b),q=and2(h,g);
  FolFold fold; fol_fold_begin(&fold,sort_sym());
  Theorem t=shape(fol_object_congruence(from_premise(q,h,g),sort_a(B)),eq_value(sort_a(a),sort_a(b)));
  fol_fold_end(&fold);
  return theory_scratch_return(mark,logic_curry(t));
}
/* q -> (in(m,n) -> in(sortOf m,next(sortOf m))), from q -> chain(n); the
 * sort and the next sort stay operations. */
static Theorem chain_at(Theorem chain,Symbol m) {
  FolFold f1,f2; fol_fold_begin(&f1,sort_sym()); fol_fold_begin(&f2,next_sym());
  Theorem t=fol_all_eliminate(chain,m);
  fol_fold_end(&f2); fol_fold_end(&f1);
  return t;
}
static Theorem law_chain_mono(void) {
  ScratchMark mark=theory_scratch_mark();
  FolFold f1,f2; fol_fold_begin(&f1,sort_sym()); fol_fold_begin(&f2,next_sym());
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,chain_e(b)),h2=imp2(g,set_subset(a,b));
  Symbol q=and2(and2(h1,h2),g),every=chain_e(a),c=fol_witness(every,false),local=and2(q,set_in(c,a));
  Theorem in_b=logic_apply(bool_implication_transitive(logic_weaken(local,from_premise(q,h2,g)),set_subset_eliminate(c,a,b)),
    logic_extract(local,set_in(c,a)));
  Theorem lands=logic_apply(fol_all_eliminate(logic_weaken(local,from_premise(q,h1,g)),c),in_b);
  Theorem t=fol_all_intro(every,logic_curry(lands));
  fol_fold_end(&f2); fol_fold_end(&f1);
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}
static Theorem law_sort_in_sort(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),n=pp(2,3),h1=imp2(g,chain_e(n)),h2=imp2(g,nat_a(a)),h3=imp2(g,set_in(a,n));
  Symbol q=and2(and2(and2(h1,h2),h3),g),s=sort_a(a);
  Theorem at=chain_at(from_premise(q,h1,g),a);
  Theorem in_next=shape(logic_apply(at,from_premise(q,h3,g)),set_in(s,next_a(s)));
  Theorem up=sort_succ(q,a,from_premise(q,h2,g));
  Theorem in_succ=logic_eq_rewrite(in_next,logic_eq_argument(sets.In,logic_eq_symmetry(up),s,true));
  Theorem t=bool_implications_conjoin(refl(q,s),in_succ);
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(t))));
}

/* ---- Monotonicity of the sorts below a chain ---- */

/* The universe laws read the next sort expanded (next_e); here it is an
 * operation: next(S) = next_e(S). */
static Theorem next_unfold(Symbol s) { return proof_equation_symm(lean_normalize_at(next_sym(),s,s)); }
/* q -> subset(S,next(S)), from q -> in(S,next(S)): the next sort is transitive. */
static Theorem below_next(Symbol q,Symbol s,Theorem in_next) {
  ScratchMark mark=theory_scratch_mark();
  Theorem unfold=next_unfold(s);
  Theorem in_e=logic_rewrite(in_next,proof_congruence(sets.In,proof_refl(s),unfold));
  Symbol n=next_a(s),w=set_subset_witness(s,n),local=and2(q,set_in(w,s));
  Theorem t=next_trans(local,s,w,s,logic_extract(local,set_in(w,s)),logic_weaken(local,in_e));
  t=logic_rewrite(t,proof_congruence(sets.In,proof_refl(w),proof_symm(unfold)));
  return theory_scratch_return(mark,set_subset_intro(s,n,logic_curry(t)));
}
/* q -> eq(sortOf(a),sortOf(b)), from q -> eq(a,b). */
static Theorem sort_cong(Theorem e,Symbol a,Symbol b) {
  FolFold fold; fol_fold_begin(&fold,sort_sym());
  Theorem t=shape(fol_object_congruence(e,sort_a(B)),eq_value(sort_a(a),sort_a(b)));
  fol_fold_end(&fold);
  return t;
}
/* q -> subset(x,y), from q -> eq(x,y). */
static Theorem below_of_eq(Symbol q,Symbol x,Symbol y,Theorem e) {
  Theorem moved=shape(fol_predicate_congruence(e,set_subset(ctx_lift(x),B)),eq_value(set_subset(x,x),set_subset(x,y)));
  return logic_eq_rewrite(logic_from_truth(q,set_subset_reflexive(x)),moved);
}
/* guard -> target, from guard -> formula equal to target by evaluation. */
static Theorem lmatch(Theorem proof,Symbol target) {
  if (get_thm(proof)->y==target) return proof;
  Theorem e=fol_equal(get_thm(proof)->y,target);
  theory_require(e!=0,"Lean levels: matching an evaluated formula");
  return logic_rewrite(proof,e);
}
typedef struct { Symbol a,w; Theorem na,nw,chain; } MonoData;
/* q -> natural(a) expanded, from q -> natural(a) kept as an operation. */
static Theorem nat_open(Theorem t,Symbol a) {
  return logic_rewrite(t,set_theory_definition(require_natural(level_state),a,a));
}
/* The step of the induction at m, under local = and(guard,IH) where IH says
 * that every member of m satisfies the predicate. Proves
 * natural(m) -> a<=m -> m<=w -> sort(a)<=sort(m). */
static Theorem mono_step(Symbol local,Symbol m,Theorem ih,MonoData *d) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=d->a,w=d->w,nm=nat_a(m),am=set_subset(a,m),mw=set_subset(m,w);
  Symbol l3=and2(and2(and2(local,nm),am),mw);
  Symbol e=eq_value(a,m),ne=unary(boolean.Not,e),lsame=and2(l3,e),ldiff=and2(l3,ne);
  /* a = m */
  Theorem same=below_of_eq(lsame,sort_a(a),sort_a(m),sort_cong(logic_extract(lsame,e),a,m));
  /* a /= m: m is not zero */
  Theorem na=logic_weaken(ldiff,d->na),nw=logic_weaken(ldiff,d->nw),chain=logic_weaken(ldiff,d->chain);
  Theorem nmd=logic_extract(ldiff,nm),amd=logic_extract(ldiff,am),mwd=logic_extract(ldiff,mw);
  Symbol z=lzero(m),lz=and2(ldiff,z);
  Theorem a_below_zero=logic_eq_rewrite(logic_weaken(lz,amd),shape(fol_predicate_congruence(logic_extract(lz,z),
    set_subset(ctx_lift(a),B)),eq_value(set_subset(a,m),set_subset(a,boolean.False))));
  Theorem a_zero=logic_rewrite(bool_implications_conjoin(a_below_zero,empty_below(lz,a)),set_extensionality(a,boolean.False));
  Theorem a_is_m=logic_eq_transitive(a_zero,logic_eq_symmetry(logic_extract(lz,z)));
  Theorem nz=not_intro(ldiff,z,logic_contradiction(a_is_m,logic_extract(lz,ne),boolean.False));
  /* m = succ(p) with p natural */
  Symbol p=lpred(m);
  Theorem pred=logic_apply(logic_from_truth(ldiff,library_fact_u("nat-predecessor",m,m)),bool_implications_conjoin(nmd,nz));
  Theorem np=logic_and_left(pred),sp=logic_and_right(pred);
  Theorem nao=nat_open(na,a),npo=nat_open(np,p),nwo=nat_open(nw,w);
  /* a <= p */
  Symbol ap=set_in(a,p),eap=eq_value(a,p),pa=set_in(p,a),rest=term(boolean.Or,eap,pa);
  Symbol c1=and2(ldiff,ap),cr=and2(ldiff,rest),c2=and2(cr,eap),c3=and2(cr,pa);
  Theorem by1=member_below(c1,a,p,logic_extract(c1,ap),logic_weaken(c1,npo));
  Theorem by2=below_of_eq(c2,a,p,logic_extract(c2,eap));
  Theorem sm=logic_eq_rewrite(succ_below(c3,p,a,logic_extract(c3,pa),logic_weaken(c3,nao)),
    shape(fol_predicate_congruence(logic_weaken(c3,sp),set_subset(B,ctx_lift(a))),
      eq_value(set_subset(lsucc(p),a),set_subset(m,a))));
  Theorem eq_am=logic_rewrite(bool_implications_conjoin(logic_weaken(c3,amd),sm),set_extensionality(a,m));
  Theorem by3=logic_contradiction(eq_am,logic_extract(c3,ne),set_subset(a,p));
  Theorem a_below_p=logic_or_cases(compare(ldiff,a,p,nao,npo),by1,logic_or_cases(logic_extract(cr,rest),by2,by3));
  /* p in m, p in w, p <= w */
  Theorem p_in_m=logic_eq_rewrite(in_own_succ(ldiff,p),
    shape(fol_predicate_congruence(sp,set_in(ctx_lift(p),B)),eq_value(set_in(p,lsucc(p)),set_in(p,m))));
  Theorem p_in_w=logic_apply(bool_implication_transitive(mwd,set_subset_eliminate(p,m,w)),p_in_m);
  Theorem p_below_w=member_below(ldiff,p,w,p_in_w,nwo);
  /* the hypothesis at p: sort(a) <= sort(p) */
  Theorem at=logic_apply(fol_all_eliminate(logic_weaken(ldiff,ih),p),p_in_m);
  Symbol pp_=imp2(nat_a(p),imp2(set_subset(a,p),imp2(set_subset(p,w),set_subset(sort_a(a),sort_a(p)))));
  at=lmatch(at,pp_);
  Theorem a_p=logic_apply(logic_apply(logic_apply(at,np),a_below_p),p_below_w);
  /* sort(p) <= next(sort(p)) = sort(m) */
  Theorem in_next=shape(logic_apply(chain_at(chain,p),p_in_w),set_in(sort_a(p),next_a(sort_a(p))));
  Theorem p_next=below_next(ldiff,sort_a(p),in_next);
  Theorem up=logic_eq_transitive(logic_eq_symmetry(sort_succ(ldiff,p,np)),sort_cong(sp,lsucc(p),m));   /* next(sort p) = sort m */
  Theorem p_m=logic_eq_rewrite(p_next,shape(fol_predicate_congruence(up,set_subset(ctx_lift(sort_a(p)),B)),
    eq_value(set_subset(sort_a(p),next_a(sort_a(p))),set_subset(sort_a(p),sort_a(m)))));
  Theorem diff=below_trans(ldiff,sort_a(a),sort_a(p),sort_a(m),a_p,p_m);
  Theorem t=logic_or_cases(excluded(l3,e),same,diff);
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(t))));
}
/* guard -> subset(sortOf(a),sortOf(w)), from guard -> natural(a), natural(w),
 * subset(a,w) and chain(w), by membership induction. */
static Theorem sort_mono(Symbol guard,Symbol a,Symbol w,Theorem na,Theorem nw,Theorem aw,Theorem chain) {
  ScratchMark mark=theory_scratch_mark();
  FolFold f1,f2,f3; fol_fold_begin(&f1,sort_sym()); fol_fold_begin(&f2,next_sym());
  fol_fold_begin(&f3,require_natural(level_state));
  Symbol la=ctx_lift(a),lw=ctx_lift(w);
  Symbol pred=imp2(nat_a(B),imp2(set_subset(la,B),imp2(set_subset(B,lw),set_subset(sort_a(la),sort_a(B)))));
  Theorem law=library_fact_u("membership-induction",pred,pred);
  ThmBody schema=parts(get_thm(law)->f);
  Symbol value=fol_witness(schema.x,false);
  ThmBody step=parts(get_thm(fol_evaluate(value,fol_body(schema.x,false)))->f);
  Symbol local=and2(guard,step.x);
  MonoData d={a,w,na,nw,chain};
  Theorem result=lmatch(mono_step(local,value,logic_extract(local,step.x),&d),step.y);
  Theorem progressive=fol_all_intro(schema.x,logic_curry(result));
  Theorem all=logic_apply(logic_from_truth(guard,law),progressive);
  Symbol pw=imp2(nat_a(w),imp2(set_subset(a,w),imp2(set_subset(w,w),set_subset(sort_a(a),sort_a(w)))));
  Theorem at=lmatch(fol_all_eliminate(all,w),pw);
  Theorem t=logic_apply(logic_apply(logic_apply(at,nw),aw),logic_from_truth(guard,set_subset_reflexive(w)));
  fol_fold_end(&f3); fol_fold_end(&f2); fol_fold_end(&f1);
  return theory_scratch_return(mark,t);
}

static Theorem law_sort_mono(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3);
  Symbol h1=imp2(g,nat_a(a)),h2=imp2(g,nat_a(b)),h3=imp2(g,set_subset(a,b)),h4=imp2(g,chain_e(b));
  Symbol q=and2(and2(and2(and2(h1,h2),h3),h4),g);
  Theorem t=sort_mono(q,a,b,from_premise(q,h1,g),from_premise(q,h2,g),from_premise(q,h3,g),from_premise(q,h4,g));
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(logic_curry(t)))));
}

/* ---- Products at levels u and v ---- */

/* q -> natural(a) kept as an operation, from its expansion. */
static Theorem nat_close(Theorem t,Symbol a) {
  return logic_rewrite_reverse(t,set_theory_definition(require_natural(level_state),a,a));
}
/* q -> allImpl(in(B,lift a),in(b,lift target)), from
 * q -> allImpl(in(B,lift a),in(b,lift source)) and, at each fibre value y,
 * a proof of in(y,target) from in(y,source). */
typedef Theorem (*FibreMove)(Symbol local,Symbol y,Theorem in_source,void *data);
static Theorem move_fibres(Symbol q,Symbol a,Symbol b,Theorem fibre,Symbol target,FibreMove move,void *data) {
  ScratchMark mark=theory_scratch_mark();
  /* Prop is closed: its fibre statement is not weakened. */
  Symbol into=target==sets.Two ? target : ctx_lift(target);
  Symbol quantified=quant_all_implies(set_in(B,ctx_lift(a)),set_in(b,into));
  Symbol x=fol_witness(quantified,false),dom=set_in(x,a),local=and2(q,dom);
  Theorem at=fol_all_eliminate(logic_weaken(local,fibre),x);
  ThmBody inst=parts(get_thm(at)->y);
  Theorem fx=logic_apply(at,shape(logic_extract(local,dom),inst.x));
  ThmBody member=parts(inst.y);
  Theorem moved=move(local,member.x,fx,data);
  Theorem result=fol_all_intro(quantified,logic_curry(moved));
  return theory_scratch_return(mark,result);
}
typedef struct { Theorem eq; Symbol from,to; } RewriteSort;
/* in(y,from) to in(y,to), along q -> eq(from,to). */
static Theorem fibre_rewrite(Symbol local,Symbol y,Theorem in_source,void *data) {
  RewriteSort *r=data;
  Theorem e=logic_weaken(local,r->eq);
  return logic_eq_rewrite(shape(in_source,set_in(y,r->from)),logic_eq_argument(sets.In,e,y,true));
}
typedef struct { Theorem below; Symbol from,to; } BelowSort;
/* in(y,from) to in(y,to), along q -> subset(from,to). */
static Theorem fibre_below(Symbol local,Symbol y,Theorem in_source,void *data) {
  BelowSort *r=data;
  return logic_apply(bool_implication_transitive(logic_weaken(local,r->below),set_subset_eliminate(y,r->from,r->to)),
    shape(in_source,set_in(y,r->from)));
}
/* q -> eq(sortOf(zero),two). */
static Theorem sort_zero_at(Symbol q) {
  Theorem law=library_fact_u("nat-recursion-zero",sets.Two,sort_step());
  return logic_rewrite(logic_from_truth(q,law),
    proof_congruence(equality_axioms.Eq,proof_symm(sort_unfold(boolean.False)),proof_refl(sets.Two)));
}
static Theorem law_pi_r_sort(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,7),u=pp(1,7),v=pp(2,7),a=pp(3,7),a2=pp(4,7),b=pp(5,7),b2=pp(6,7),rg=rounded(g);
  Symbol w=set_union2(u,v),m=limax(u,v),su=sort_a(u),sv=sort_a(v);
  Symbol h1=imp2(rg,nat_a(u)),h2=imp2(rg,nat_a(v)),h3=imp2(rg,chain_e(w)),h4=full(rg,a,a2,su);
  Symbol premise=quant_all(imp2(under(g,a),and2(eq_value(b,b2),set_in(b,ctx_lift(sv)))));
  Symbol q=and2(and2(and2(and2(and2(h1,h2),h3),h4),premise),rg);
  Theorem nu=from_premise(q,h1,rg),nv=from_premise(q,h2,rg),chain=from_premise(q,h3,rg);
  Theorem dom=logic_apply(logic_extract(q,h4),logic_extract(q,rg));
  Theorem eqa=logic_and_left(dom),in_su=logic_and_right(dom);
  Theorem fwd=pi_subset(q,premise,g,a,b,a2,b2,eqa,false,true);
  Theorem bwd=pi_subset(q,premise,g,a,b,a2,b2,eqa,true,true);
  Theorem same=logic_rewrite(bool_implications_conjoin(fwd,bwd),set_extensionality(pi_e(a,b),pi_e(a2,b2)));
  Theorem fib=fibres(q,premise,g,a,set_in(b,ctx_lift(sv)));
  Symbol p=pi_e(a,b),zv=lzero(v),l0=and2(q,zv),l1=and2(q,unary(boolean.Not,zv));
  /* v = 0: an impredicative product into Prop */
  Theorem v0=sort_cong(logic_extract(l0,zv),v,boolean.False);
  Theorem sv_two=logic_eq_transitive(v0,sort_zero_at(l0));
  RewriteSort rs={sv_two,sv,sets.Two};
  Theorem fib_two=move_fibres(l0,a,b,logic_weaken(l0,fib),sets.Two,fibre_rewrite,&rs);
  Theorem in_two=logic_apply(logic_from_truth(l0,proof_equation(pi_prop(a,b))),fib_two);
  Theorem m0=sort_cong(imax_value(l0,u,v,logic_extract(l0,zv),true),m,boolean.False);
  Theorem m_two=logic_eq_transitive(m0,sort_zero_at(l0));
  Theorem case0=logic_eq_rewrite(in_two,logic_eq_argument(sets.In,logic_eq_symmetry(m_two),p,true));
  /* v /= 0: a predicative product in sortOf(u u v) = next(sortOf p) */
  Theorem nv1=logic_extract(l1,unary(boolean.Not,zv));
  Theorem nu1=logic_weaken(l1,nu),nvv=logic_weaken(l1,nv),chain1=logic_weaken(l1,chain);
  Theorem nw_open=nat_join(l1,u,v,nat_open(nu1,u),nat_open(nvv,v));
  Theorem nw=nat_close(nw_open,w);
  Theorem wne=join_nonzero(l1,u,v,true,nv1);
  Theorem pred=logic_apply(logic_from_truth(l1,library_fact_u("nat-predecessor",w,w)),bool_implications_conjoin(nw,wne));
  Symbol pw=lpred(w),S=sort_a(pw);
  Theorem npw=logic_and_left(pred),spw=logic_and_right(pred);
  Theorem sw_next=logic_eq_transitive(logic_eq_symmetry(sort_cong(spw,lsucc(pw),w)),sort_succ(l1,pw,npw)); /* sort w = next S */
  Theorem next_e_eq=logic_from_truth(l1,proof_equation(eq_introduce(next_unfold(S))));               /* next S = next_e S */
  Theorem sw_e=logic_eq_transitive(sw_next,next_e_eq);
  Theorem uw=sort_mono(l1,u,w,nu1,nw,below_join(l1,u,v,false),chain1);
  Theorem vw=sort_mono(l1,v,w,nvv,nw,below_join(l1,u,v,true),chain1);
  Theorem in_sw=logic_apply(bool_implication_transitive(uw,set_subset_eliminate(a,su,sort_a(w))),logic_weaken(l1,in_su));
  Theorem in_a=logic_eq_rewrite(in_sw,logic_eq_argument(sets.In,sw_e,a,true));
  BelowSort bs={vw,sv,sort_a(w)};
  Theorem fib_w=move_fibres(l1,a,b,logic_weaken(l1,fib),sort_a(w),fibre_below,&bs);
  RewriteSort re={sw_e,sort_a(w),next_e(S)};
  Theorem fib_e=move_fibres(l1,a,b,fib_w,next_e(S),fibre_rewrite,&re);
  Theorem in_e=next_pi(l1,S,a,b,in_a,fib_e);
  Theorem mw=sort_cong(imax_value(l1,u,v,nv1,false),m,w);
  Theorem case1=logic_eq_rewrite(in_e,logic_eq_argument(sets.In,logic_eq_symmetry(logic_eq_transitive(mw,sw_e)),p,true));
  Theorem member=logic_or_cases(excluded(q,zv),case0,case1);
  Theorem t=bool_implications_conjoin(same,member);
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(logic_curry(logic_curry(t))))));
}

/* ---- Level operations inside the readings of judgments ---- */

/* comp(op(a,b),e) = op(comp(a,e),comp(b,e)), for a defined pointwise operation. */
static Theorem comp_through(Symbol op,Symbol a,Symbol b,Symbol e) {
  ScratchMark mark=theory_scratch_mark();
  FolFold f; fol_fold_begin(&f,op);
  Theorem t=fol_fold_context(op,a,b,e);
  fol_fold_end(&f);
  return theory_scratch_return(mark,eq_introduce(t));
}
static Theorem law_comp_succ(void) { return comp_through(require_successor(level_state),pp(0,2),pp(0,2),pp(1,2)); }
static Theorem law_comp_join(void) { return comp_through(sets.Union2,pp(0,3),pp(1,3),pp(2,3)); }
static Theorem law_comp_imax(void) { return comp_through(require_lean_imax(level_state),pp(0,3),pp(1,3),pp(2,3)); }
static Theorem law_comp_nat(void) { return comp_through(require_natural(level_state),pp(0,2),pp(0,2),pp(1,2)); }
static Theorem law_comp_sort(void) { return comp_through(sort_sym(),pp(0,2),pp(0,2),pp(1,2)); }
static Theorem law_comp_chain(void) { return comp_through(require_lean_chain(level_state),pp(0,2),pp(0,2),pp(1,2)); }
/* round(op(a)) = op(a), for a defined predicate. */
static Theorem round_of(Symbol op,Symbol a) {
  ScratchMark mark=theory_scratch_mark();
  Theorem e=proof_expand_once(op,a,a);                     /* op(a) = body */
  Theorem r=logic_round_result(e);                         /* ite(op(a),values) = body */
  Theorem t=proof_trans(proof_trans(unround(unary(op,a)),r),proof_symm(e));
  return theory_scratch_return(mark,eq_introduce(t));
}
static Theorem law_round_nat(void) { return round_of(require_natural(level_state),pp(0,1)); }
static Theorem law_round_chain(void) { return round_of(require_lean_chain(level_state),pp(0,1)); }
static Theorem law_root_guard(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),t=pp(2,3),h=full(g,a,a,t),q=and2(h,g);
  Theorem both=logic_apply(logic_extract(q,h),logic_extract(q,g));
  return theory_scratch_return(mark,logic_curry(logic_and_right(both)));
}
static Theorem law_chain_one(void) {
  ScratchMark mark=theory_scratch_mark();
  FolFold f1,f2; fol_fold_begin(&f1,sort_sym()); fol_fold_begin(&f2,next_sym());
  Symbol g=pp(0,1),zero=boolean.False,one=lsucc(zero),every=chain_e(one);
  Symbol c=fol_witness(every,false),inc=set_in(c,one),local=and2(g,inc);
  /* c is a member of 0 u {0}: c = 0 */
  Theorem cases=logic_rewrite(logic_extract(local,inc),set_union2_membership(c,zero,set_singleton(zero)));
  Symbol in0=set_in(c,zero),in1=set_in(c,set_singleton(zero)),l0=and2(local,in0),l1=and2(local,in1);
  Theorem e0=impossible(logic_rewrite(logic_extract(l0,in0),set_empty(c)),eq_value(c,zero));
  Theorem e1=logic_rewrite(logic_extract(l1,in1),set_singleton_membership(c,zero));
  Theorem is_zero=logic_or_cases(cases,e0,e1);
  /* sortOf(c) = two, a member of next(two) */
  Theorem s=logic_eq_transitive(sort_cong(is_zero,c,zero),sort_zero_at(local));
  Theorem in_e=two_in_next(local);
  Theorem in_n=logic_rewrite(in_e,proof_congruence(sets.In,proof_refl(sets.Two),proof_symm(next_unfold(sets.Two))));
  Theorem moved=shape(fol_predicate_congruence(logic_eq_symmetry(s),set_in(B,next_a(B))),
    eq_value(set_in(sets.Two,next_a(sets.Two)),set_in(sort_a(c),next_a(sort_a(c)))));
  Theorem t=logic_eq_rewrite(in_n,moved);
  Theorem result=fol_all_intro(every,logic_curry(t));
  fol_fold_end(&f2); fol_fold_end(&f1);
  return theory_scratch_return(mark,result);
}

static Theorem law_lvl_le_rewrite(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),a=pp(1,5),a2=pp(2,5),b=pp(3,5),b2=pp(4,5);
  Symbol h1=eqn(g,a,a2),h2=eqn(g,b,b2),h3=imp2(g,set_subset(a,b)),q=and2(and2(and2(h1,h2),h3),g);
  Theorem e1=from_premise(q,h1,g),e2=from_premise(q,h2,g),s=from_premise(q,h3,g);
  Theorem m1=shape(fol_predicate_congruence(e1,set_subset(B,ctx_lift(b))),eq_value(set_subset(a,b),set_subset(a2,b)));
  Theorem m2=shape(fol_predicate_congruence(e2,set_subset(ctx_lift(a2),B)),eq_value(set_subset(a2,b),set_subset(a2,b2)));
  Theorem t=logic_eq_rewrite(logic_eq_rewrite(s,m1),m2);
  return theory_scratch_return(mark,logic_curry(logic_curry(logic_curry(t))));
}
static Theorem law_imp_refl(void) { return logic_extract(pp(0,1),pp(0,1)); }
static Theorem law_and_intro(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,a),h2=imp2(g,b),q=and2(and2(h1,h2),g);
  Theorem t=bool_implications_conjoin(from_premise(q,h1,g),from_premise(q,h2,g));
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}
static Theorem law_imp_trans(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),h1=imp2(g,a),h2=imp2(a,b),q=and2(and2(h1,h2),g);
  Theorem t=logic_apply(logic_extract(q,h2),from_premise(q,h1,g));
  return theory_scratch_return(mark,logic_curry(logic_curry(t)));
}
