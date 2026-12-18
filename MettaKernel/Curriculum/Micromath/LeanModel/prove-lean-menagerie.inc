/* Proofs of the menagerie laws of lean-laws.c: truncation, sum, dependent
 * pair, the unit type true and the empty type false. Included by
 * prove-lean-laws.c, whose helpers it uses.
 *
 * Every proof denotes false (the empty set), so a proposition P holds when
 * false is a member of P. A product holds when false is a member of it,
 * which says that P holds in every fibre: false is a subset of every
 * carrier, and false applied to anything is false. */

/* The menagerie, as its definitions unfold (lean-menagerie.c). */
static Symbol trunc_e(Symbol A) { return set_image(A,boolean.False); }
static Symbol sum_left(Symbol A) { return set_image(A,pair(boolean.False,B)); }
static Symbol sum_right(Symbol A) { return set_image(A,pair(boolean.True,B)); }
static Symbol sum_e(Symbol A,Symbol A2) { return set_union2(sum_left(A),sum_right(A2)); }
static Symbol holds(Symbol g,Symbol p) { return full(g,boolean.False,boolean.False,p); }

/* guard -> eq(app_e(false,x),false): the empty graph has no edges. */
static Theorem empty_app(Symbol guard,Symbol x) {
  ScratchMark mark=theory_scratch_mark();
  Symbol edges=set_select(boolean.False,eq_value(p0(B),ctx_lift(x))),a=app_e(boolean.False,x);
  Symbol w=set_subset_witness(a,boolean.False),local=and2(guard,set_in(w,a));
  Theorem t=logic_rewrite(logic_extract(local,set_in(w,a)),set_image_membership(w,edges,p1(B)));
  Symbol e=fol_witness(get_thm(t)->y,true);
  t=fol_exists_eliminate(t);
  ThmBody both=parts(get_thm(t)->y);
  theory_require(both.f==boolean.And,"Lean menagerie: image witness");
  Theorem in_edges=shape(logic_and_left(t),set_in(e,edges));
  Theorem in_empty=logic_and_left(logic_rewrite(in_edges,select_member(e,boolean.False,eq_value(p0(B),ctx_lift(x)))));
  Theorem absurd=logic_rewrite(in_empty,set_empty(e));
  Theorem sub=set_subset_intro(a,boolean.False,logic_curry(impossible(absurd,set_in(w,boolean.False))));
  Theorem eq=logic_rewrite(bool_implications_conjoin(sub,empty_subset(guard,a)),set_extensionality(a,boolean.False));
  return theory_scratch_return(mark,eq);
}

/* guard -> in(false,pi_e(A,F)), from local -> in(false,F at c) where local
 * is and(guard,in(c,A)) at the counterexample c of the section. */
typedef Theorem (*FibreHolds)(Symbol local,Symbol c,Symbol fibre,void *data);
static Theorem false_in_pi(Symbol guard,Symbol A,Symbol F,FibreHolds at,void *data) {
  ScratchMark mark=theory_scratch_mark();
  Symbol C=carrier_e(A,F),S=section_e(A,F);
  Theorem bounded=logic_rewrite(empty_subset(guard,C),set_powerset_membership(boolean.False,C));
  Theorem evaluated=fol_evaluate(boolean.False,S);
  Symbol every=get_thm(evaluated)->f,c=fol_witness(every,false),local=and2(guard,set_in(c,A));
  Symbol fc=get_thm(fol_value(c,F))->f;
  Theorem lands=at(local,c,fc,data);
  lands=logic_eq_rewrite(lands,logic_eq_argument(sets.In,logic_eq_symmetry(empty_app(local,c)),fc,false));
  Theorem all=logic_rewrite_reverse(fol_all_intro(every,logic_curry(lands)),evaluated);
  Theorem both=bool_implications_conjoin(bounded,all);
  return theory_scratch_return(mark,logic_rewrite_reverse(both,set_select_membership(boolean.False,set_powerset(C),S)));
}

/* guard -> in(false,fibre at x), from guard -> in(false,P) and guard -> in(x,domain),
 * for a product P = select(powerset(carrier),section) in whatever form the
 * evaluator left it; the fibre is the one its section names at x. */
static Theorem false_at_product(Theorem in_p,Symbol P,Symbol x,Theorem in_domain) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody selected=parts(P);
  Theorem m=logic_rewrite(in_p,select_member(boolean.False,selected.x,selected.y));
  Theorem inst=fol_all_eliminate(logic_and_right(m),x);
  Theorem result=logic_apply(inst,shape(in_domain,parts(get_thm(inst)->y).x));
  ThmBody member=parts(get_thm(result)->y);
  theory_require(member.f==sets.In,"Lean menagerie: section membership");
  Symbol fx=member.y;
  result=shape(result,set_in(app_e(boolean.False,x),fx));
  Theorem e=empty_app(get_thm(in_domain)->x,x);
  result=logic_eq_rewrite(result,logic_eq_argument(sets.In,e,fx,false));
  return theory_scratch_return(mark,result);
}
/* guard -> in(false,F at x), from guard -> in(false,pi_e(A,F)) and guard -> in(x,A). */
static Theorem false_at(Theorem in_pi,Symbol A,Symbol F,Symbol x,Theorem in_a) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=false_at_product(in_pi,pi_e(A,F),x,in_a);
  Symbol fx=get_thm(fol_value(x,F))->f;
  return theory_scratch_return(mark,shape(result,set_in(boolean.False,fx)));
}

static Theorem fibre_absurd(Symbol local,Symbol c,Symbol fibre,void *data) {
  (void)data;
  Theorem empty=logic_rewrite(logic_extract(local,set_in(c,boolean.False)),set_empty(c));
  return impossible(empty,set_in(boolean.False,fibre));
}
static Theorem fibre_given(Symbol local,Symbol c,Symbol fibre,void *data) {
  (void)c;
  return shape(logic_weaken(local,*(Theorem *)data),set_in(boolean.False,fibre));
}

static Theorem law_trunc_form(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,2),a=pp(1,2),t=trunc_e(a);
  Symbol w=set_subset_witness(t,boolean.True),local=and2(g,set_in(w,t));
  Theorem m=logic_rewrite(logic_extract(local,set_in(w,t)),set_image_membership(w,a,boolean.False));
  m=fol_exists_eliminate(m);
  Theorem is_false=shape(logic_and_right(m),eq_value(w,boolean.False));
  Theorem in_true=logic_rewrite_reverse(is_false,truth_membership(w));
  Theorem sub=set_subset_intro(t,boolean.True,logic_curry(in_true));
  Theorem prop=bool_implication_transitive(sub,prop_intro(t));
  return theory_scratch_return(mark,bool_implications_conjoin(refl(g,t),prop));
}
static Theorem law_trunc_intro(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),e=pp(1,3),a=pp(2,3),h=full(g,e,e,a),q=and2(h,g);
  Theorem in=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  Theorem law=set_image_membership(boolean.False,a,boolean.False);
  Theorem at=fol_exists_intro(get_thm(law)->f,e,bool_implications_conjoin(in,refl(q,boolean.False)));
  Theorem member=logic_rewrite_reverse(at,law);
  return theory_scratch_return(mark,logic_curry(bool_implications_conjoin(refl(q,boolean.False),member)));
}
static Theorem law_trunc_elim(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),a=pp(1,4),c=pp(2,4),t=pp(3,4),Q=app_e(ctx_lift(c),boolean.False);
  Symbol h1=full(g,t,t,trunc_e(a)),h2=holds(g,pi_e(a,Q)),q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(q,g);
  Theorem in_t=logic_and_right(logic_apply(logic_extract(q,h1),gq));
  Theorem in_pi=logic_and_right(logic_apply(logic_extract(q,h2),gq));
  Theorem m=logic_rewrite(in_t,set_image_membership(t,a,boolean.False));
  Symbol x=fol_witness(get_thm(m)->y,true);
  m=fol_exists_eliminate(m);
  Theorem in_a=shape(logic_and_left(m),set_in(x,a));
  Theorem t_false=shape(logic_and_right(m),eq_value(t,boolean.False));
  Theorem at_false=shape(false_at(in_pi,a,Q,x,in_a),set_in(boolean.False,app_e(c,boolean.False)));
  Theorem moved=fol_object_congruence(logic_eq_symmetry(t_false),app_e(ctx_lift(c),B));
  moved=shape(moved,eq_value(app_e(c,boolean.False),app_e(c,t)));
  Theorem member=logic_eq_rewrite(at_false,logic_eq_argument(sets.In,moved,boolean.False,true));
  Theorem r=bool_implications_conjoin(refl(q,boolean.False),member);
  return theory_scratch_return(mark,logic_curry(logic_curry(r)));
}
static Theorem sum_injection(bool right) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),e=pp(1,4),a=pp(2,4),a2=pp(3,4),v=pair(right?boolean.True:boolean.False,e);
  Symbol h=full(g,e,e,right?a2:a),q=and2(h,g);
  Theorem in=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  Theorem law=set_image_membership(v,right?a2:a,pair(right?boolean.True:boolean.False,B));
  Theorem at=fol_exists_intro(get_thm(law)->f,e,bool_implications_conjoin(in,refl(q,v)));
  Theorem part=logic_rewrite_reverse(at,law);
  Theorem either=logic_or_intro(part,set_in(v,right?sum_left(a):sum_right(a2)),right);
  Theorem member=logic_rewrite_reverse(either,set_union2_membership(v,sum_left(a),sum_right(a2)));
  return theory_scratch_return(mark,logic_curry(bool_implications_conjoin(refl(q,v),member)));
}
static Theorem law_sum_inl(void) { return sum_injection(false); }
static Theorem law_sum_inr(void) { return sum_injection(true); }
static Theorem law_sigma_pair(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,5),x=pp(1,5),y=pp(2,5),a=pp(3,5),b=pp(4,5),v=pair(x,y);
  Symbol h1=full(g,x,x,a),h2=full(g,y,y,ctx_let(x,b)),q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(q,g);
  Theorem in_x=logic_and_right(logic_apply(logic_extract(q,h1),gq));
  Theorem in_y=logic_and_right(logic_apply(logic_extract(q,h2),gq));
  Theorem member=lam_member_intro(a,b,x,y,in_x,in_y);
  return theory_scratch_return(mark,logic_curry(logic_curry(bool_implications_conjoin(refl(q,v),member))));
}
static Theorem law_unit_intro(void) {
  Symbol g=pp(0,1);
  Theorem r=refl(g,boolean.False);
  return bool_implications_conjoin(r,logic_rewrite_reverse(r,truth_membership(boolean.False)));
}

/* pi-sum: a member of the sum comes from one summand, whose product holds. */
typedef struct { Symbol a,a2,Q; Theorem left,right; } SumData;
static Theorem fibre_sum(Symbol local,Symbol w,Symbol fibre,void *data) {
  SumData *d=data;
  ScratchMark mark=theory_scratch_mark();
  Symbol L=sum_left(d->a),R=sum_right(d->a2);
  Theorem split=logic_rewrite(logic_extract(local,set_in(w,sum_e(d->a,d->a2))),set_union2_membership(w,L,R));
  Theorem cases[2];
  for (int side=0;side<2;++side) {
    Symbol part=side?R:L,dom=side?d->a2:d->a,l2=and2(local,set_in(w,part));
    Theorem m=logic_rewrite(logic_extract(l2,set_in(w,part)),set_image_membership(w,dom,pair(side?boolean.True:boolean.False,B)));
    Symbol x=fol_witness(get_thm(m)->y,true);
    m=fol_exists_eliminate(m);
    Theorem in_dom=shape(logic_and_left(m),set_in(x,dom));
    Theorem holds_pi=logic_weaken(l2,side?d->right:d->left);
    cases[side]=shape(false_at(holds_pi,dom,d->Q,x,in_dom),set_in(boolean.False,fibre));
  }
  return theory_scratch_return(mark,logic_or_cases(split,cases[0],cases[1]));
}
static Theorem law_pi_sum(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),a=pp(1,4),a2=pp(2,4),c=pp(3,4),Q=app_e(ctx_lift(c),boolean.False);
  Symbol h1=holds(g,pi_e(a,Q)),h2=holds(g,pi_e(a2,Q)),q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(q,g);
  SumData d={a,a2,Q,logic_and_right(logic_apply(logic_extract(q,h1),gq)),
                    logic_and_right(logic_apply(logic_extract(q,h2),gq))};
  Theorem member=false_in_pi(q,sum_e(a,a2),Q,fibre_sum,&d);
  Theorem r=bool_implications_conjoin(refl(q,boolean.False),member);
  return theory_scratch_return(mark,logic_curry(logic_curry(r)));
}

/* pi-sigma: a member of the dependent pairs is an edge (x,y); the curried
 * product holds at x, and then at y. */
typedef struct { Symbol a,b,c; Theorem curried; } SigmaData;
static Theorem fibre_sigma(Symbol local,Symbol w,Symbol fibre,void *data) {
  SigmaData *d=data;
  ScratchMark mark=theory_scratch_mark();
  Symbol Q2=app_e(ctx_lift(ctx_lift(d->c)),boolean.False);
  LamMember m=lam_member_elim(d->a,d->b,w,logic_extract(local,set_in(w,lam_e(d->a,d->b))));
  Theorem outer=false_at(logic_weaken(local,d->curried),d->a,pi_e(d->b,Q2),m.x,m.domain);
  Theorem inner=false_at_product(outer,parts(get_thm(outer)->y).y,m.y,m.body);
  return theory_scratch_return(mark,shape(inner,set_in(boolean.False,fibre)));
}
static Theorem law_pi_sigma(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,4),a=pp(1,4),b=pp(2,4),c=pp(3,4);
  Symbol Q=app_e(ctx_lift(c),boolean.False),Q2=app_e(ctx_lift(ctx_lift(c)),boolean.False);
  Symbol h=holds(g,pi_e(a,pi_e(b,Q2))),q=and2(h,g);
  SigmaData d={a,b,c,logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)))};
  Theorem member=false_in_pi(q,lam_e(a,b),Q,fibre_sigma,&d);
  return theory_scratch_return(mark,logic_curry(bool_implications_conjoin(refl(q,boolean.False),member)));
}
static Theorem law_pi_const(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),c=pp(2,3),Q=app_e(ctx_lift(c),boolean.False);
  Symbol h=holds(g,app_e(c,boolean.False)),q=and2(h,g);
  Theorem given=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  Theorem member=false_in_pi(q,a,Q,fibre_given,&given);
  return theory_scratch_return(mark,logic_curry(bool_implications_conjoin(refl(q,boolean.False),member)));
}
static Theorem law_pi_empty(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,2),b=pp(1,2);
  Theorem member=false_in_pi(g,boolean.False,b,fibre_absurd,NULL);
  return theory_scratch_return(mark,bool_implications_conjoin(refl(g,boolean.False),member));
}
typedef struct { Symbol premise,g,a,b; } PiFalseData;
static Theorem fibre_premise(Symbol local,Symbol c,Symbol fibre,void *data) {
  PiFalseData *d=data;
  Theorem in_a=logic_extract(local,set_in(c,d->a));
  Theorem e=logic_and_right(body_at(local,d->premise,d->g,in_a,c));
  return shape(e,set_in(boolean.False,fibre));
}
static Theorem law_pi_false(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),b=pp(2,3),rg=rounded(g);
  Symbol F=boolean.False;
  Symbol premise=quant_all(imp2(under(g,a),and2(eq_value(F,F),set_in(F,b)))),q=and2(premise,rg);
  PiFalseData d={premise,g,a,b};
  Theorem member=false_in_pi(q,a,b,fibre_premise,&d);
  return theory_scratch_return(mark,logic_curry(bool_implications_conjoin(refl(q,F),member)));
}
static Theorem law_inhabited(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),p=pp(1,3),h=pp(2,3);
  Symbol hp=full(g,p,p,sets.Two),hh=full(g,h,h,p),q=and2(and2(hp,hh),g);
  Theorem gq=logic_extract(q,g);
  Theorem ip=logic_and_right(logic_apply(logic_extract(q,hp),gq));
  Theorem ih=logic_and_right(logic_apply(logic_extract(q,hh),gq));
  Theorem empty=logic_apply(logic_from_truth(q,proof_equation(prop_member(p,h))),bool_implications_conjoin(ip,ih));
  Theorem member=logic_eq_rewrite(ih,logic_eq_argument(sets.In,empty,p,false));
  Theorem r=bool_implications_conjoin(refl(q,boolean.False),member);
  return theory_scratch_return(mark,logic_curry(logic_curry(r)));
}
/* Large elimination. A member t of a truncation is an image of false: t is
 * false, and the truncation holds. */
static Theorem trunc_member_false(Theorem in_t,Symbol t,Symbol a) {
  Theorem m=logic_rewrite(in_t,set_image_membership(t,a,boolean.False));
  (void)fol_witness(get_thm(m)->y,true);
  m=fol_exists_eliminate(m);
  return shape(logic_and_right(m),eq_value(t,boolean.False));
}
static Theorem law_trunc_only_false(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),t=pp(2,3),h=full(g,t,t,trunc_e(a)),q=and2(h,g);
  Theorem in_t=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  return theory_scratch_return(mark,logic_curry(trunc_member_false(in_t,t,a)));
}
static Theorem law_trunc_holds(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),a=pp(1,3),t=pp(2,3),h=full(g,t,t,trunc_e(a)),q=and2(h,g);
  Theorem in_t=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  Theorem t_false=trunc_member_false(in_t,t,a);
  Theorem member=logic_eq_rewrite(in_t,logic_eq_argument(sets.In,t_false,trunc_e(a),false));
  Theorem r=bool_implications_conjoin(refl(q,boolean.False),member);
  return theory_scratch_return(mark,logic_curry(r));
}
/* guard -> in(false,trunc(a)), from guard -> in(x,a). */
static Theorem trunc_from_member(Symbol guard,Symbol x,Symbol a,Theorem in_a) {
  Theorem law=set_image_membership(boolean.False,a,boolean.False);
  Theorem at=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(in_a,refl(guard,boolean.False)));
  return logic_rewrite_reverse(at,law);
}
static Theorem law_trunc_sum_false(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,2),a=pp(1,2),S=sum_e(a,boolean.False),Lp=sum_left(a),Rp=sum_right(boolean.False);
  Symbol h=holds(g,trunc_e(S)),q=and2(h,g);
  Theorem in=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  Theorem m=logic_rewrite(in,set_image_membership(boolean.False,S,boolean.False));
  Symbol w=fol_witness(get_thm(m)->y,true);
  m=fol_exists_eliminate(m);
  Theorem split=logic_rewrite(shape(logic_and_left(m),set_in(w,S)),set_union2_membership(w,Lp,Rp));
  Theorem cases[2];
  for (int side=0;side<2;++side) {
    Symbol part=side?Rp:Lp,dom=side?boolean.False:a,l2=and2(q,set_in(w,part));
    Theorem mm=logic_rewrite(logic_extract(l2,set_in(w,part)),
      set_image_membership(w,dom,pair(side?boolean.True:boolean.False,B)));
    Symbol x=fol_witness(get_thm(mm)->y,true);
    mm=fol_exists_eliminate(mm);
    Theorem in_dom=shape(logic_and_left(mm),set_in(x,dom));
    if (side) cases[1]=impossible(logic_rewrite(in_dom,set_empty(x)),set_in(boolean.False,trunc_e(a)));
    else cases[0]=trunc_from_member(l2,x,a,in_dom);
  }
  Theorem member=logic_or_cases(split,cases[0],cases[1]);
  Theorem r=bool_implications_conjoin(refl(q,boolean.False),member);
  return theory_scratch_return(mark,logic_curry(r));
}
/* From the truncated pairs over a proposition: the edge (x,y), with x false. */
typedef struct { Symbol q,x,y; Theorem in_x,x_false,in_y; } PropPair;
static PropPair prop_pair(Symbol g,Symbol f,Symbol b) {
  PropPair r;
  Symbol S=lam_e(f,b),h1=full(g,f,f,sets.Two),h2=holds(g,trunc_e(S));
  r.q=and2(and2(h1,h2),g);
  Theorem gq=logic_extract(r.q,g);
  Theorem ip=logic_and_right(logic_apply(logic_extract(r.q,h1),gq));
  Theorem in=logic_and_right(logic_apply(logic_extract(r.q,h2),gq));
  Theorem m=logic_rewrite(in,set_image_membership(boolean.False,S,boolean.False));
  Symbol w=fol_witness(get_thm(m)->y,true);
  m=fol_exists_eliminate(m);
  LamMember lm=lam_member_elim(f,b,w,shape(logic_and_left(m),set_in(w,S)));
  r.x=lm.x; r.y=lm.y; r.in_x=lm.domain; r.in_y=lm.body;
  r.x_false=logic_apply(logic_from_truth(r.q,proof_equation(prop_member(f,lm.x))),
    bool_implications_conjoin(ip,lm.domain));
  return r;
}
static Theorem law_trunc_sigma_prop(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),f=pp(1,3),b=pp(2,3);
  PropPair p=prop_pair(g,f,b);
  Theorem member=logic_eq_rewrite(p.in_x,logic_eq_argument(sets.In,p.x_false,f,false));
  Theorem r=bool_implications_conjoin(refl(p.q,boolean.False),member);
  return theory_scratch_return(mark,logic_curry(logic_curry(r)));
}
static Theorem law_trunc_sigma_next(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),f=pp(1,3),b=pp(2,3);
  PropPair p=prop_pair(g,f,b);
  Theorem at0=fol_value(boolean.False,b);   /* let(false,b) = its value */
  Symbol vx=get_thm(fol_value(p.x,b))->f,v0=get_thm(at0)->f,let0=ctx_let(boolean.False,b);
  Theorem moved=shape(fol_object_congruence(p.x_false,b),eq_value(vx,v0));
  Theorem in_v0=logic_eq_rewrite(p.in_y,logic_eq_argument(sets.In,moved,p.y,true));
  Theorem in_let=logic_rewrite_reverse(in_v0,proof_congruence(sets.In,proof_refl(p.y),at0));
  Theorem member=trunc_from_member(p.q,p.y,let0,shape(in_let,set_in(p.y,let0)));
  Theorem r=bool_implications_conjoin(refl(p.q,boolean.False),member);
  return theory_scratch_return(mark,logic_curry(logic_curry(r)));
}

static Theorem law_trunc_false_absurd(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=pp(0,3),x=pp(1,3),t=pp(2,3),h=holds(g,trunc_e(boolean.False)),q=and2(h,g);
  Theorem in=logic_and_right(logic_apply(logic_extract(q,h),logic_extract(q,g)));
  Theorem m=logic_rewrite(in,set_image_membership(boolean.False,boolean.False,boolean.False));
  Symbol w=fol_witness(get_thm(m)->y,true);
  m=fol_exists_eliminate(m);
  Theorem empty=logic_rewrite(shape(logic_and_left(m),set_in(w,boolean.False)),set_empty(w));
  Theorem r=impossible(empty,and2(eq_value(x,x),set_in(x,t)));
  return theory_scratch_return(mark,logic_curry(r));
}
static Theorem law_app_false(void) {
  return logic_close(empty_app(boolean.True,pp(0,1)));
}
static Theorem law_comp_false(void) { return eq_introduce(ctx_false(pp(0,1))); }
static Theorem law_comp_true(void) { return eq_introduce(ctx_true(pp(0,1))); }
static Theorem law_comp_trunc(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=pp(0,2),e=pp(1,2);
  Theorem move=fol_compose(trunc_e(a),e);
  Theorem r=proof_trans(move,fol_equal(get_thm(move)->f,trunc_e(ctx_comp(a,e))));
  return theory_scratch_return(mark,eq_introduce(r));
}
static Theorem law_comp_sum(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=pp(0,3),a2=pp(1,3),e=pp(2,3);
  Theorem move=fol_compose(sum_e(a,a2),e);
  Theorem r=proof_trans(move,fol_equal(get_thm(move)->f,sum_e(ctx_comp(a,e),ctx_comp(a2,e))));
  return theory_scratch_return(mark,eq_introduce(r));
}
static Theorem law_comp_sigma(void) { return eq_introduce(lam_context(pp(0,3),pp(1,3),pp(2,3))); }
