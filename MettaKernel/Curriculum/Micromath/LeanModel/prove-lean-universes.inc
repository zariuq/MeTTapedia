/* Proofs of the universe laws of the Lean model (lean-universes.c), included
 * by prove-lean-laws.c after its helpers.
 *
 * Each raw universe is closed under the operations that build a product
 * (pairs, unordered pairs, powersets, indexed unions, and so singletons,
 * images, big unions and subsets), so it contains leanPi A F whenever it
 * contains A and every fibre. leanNext S is the intersection of such universes,
 * so it inherits each closure property, and it is transitive. Prop belongs to
 * leanNext two because a base exists and every nonempty universe contains
 * two; the base is read off the loaded axioms (a finite count, w or V).
 *
 * Classification: untrusted source adapter, part of the untrusted law prover
 * whose output the stock kernel checks. */

static Symbol univ(Symbol r) { return unary(universes.RawUniv,r); }
static Symbol is_base(Symbol r) { return unary(universes.IsUnivBase,r); }
/* leanNext S, exactly as its definition unfolds. */
static Symbol next_family(Symbol s) { return set_in(ctx_lift(s),univ(B)); }
static Symbol next_choice(Symbol s) { return quant_choice(next_family(s)); }
static Symbol next_every(Symbol s) {
  return quant_all_implies(set_in(ctx_lift(ctx_lift(s)),univ(B)),set_in(ctx_lift(B),univ(B)));
}
static Symbol next_e(Symbol s) { return set_select(univ(next_choice(s)),next_every(s)); }
/* in(y,next_e(S)) = and(in(y,ambient), all R. S in U(R) -> y in U(R)). */
static Theorem next_member(Symbol y,Symbol s) { return select_member(y,univ(next_choice(s)),next_every(s)); }
static Symbol next_every_at(Symbol y,Symbol s) { return parts(get_thm(next_member(y,s))->f).y; }
static Symbol base_fact(Symbol r,Symbol s) { return set_in(s,univ(r)); }

/* An instance of a universe axiom under a guard, in the expected shape. */
static Theorem univ_axiom(Symbol q,Theorem axiom,Symbol x,Symbol y,Symbol premise,Symbol conclusion) {
  ScratchMark mark=theory_scratch_mark();
  Theorem t=logic_from_truth(q,proof_equation(proof_instantiate(axiom,x,y)));
  return theory_scratch_return(mark,shape(t,imp2(premise,conclusion)));
}
/* q -> in(x,U(r)), from q -> in(x,y) and q -> in(y,U(r)). */
static Theorem univ_trans(Symbol q,Symbol r,Symbol x,Symbol y,Theorem inner,Theorem outer) {
  ScratchMark mark=theory_scratch_mark();
  Theorem t=logic_from_truth(q,proof_equation(proof_instantiate(universes.transitive,r,r)));
  t=shape(t,set_subset(set_bigunion(univ(r)),univ(r)));
  return theory_scratch_return(mark,set_theory_transitive_member(univ(r),y,x,t,outer,inner));
}
static Theorem univ_powerset(Symbol q,Symbol r,Symbol a,Theorem in_a) {
  Theorem law=univ_axiom(q,universes.powerset,r,a,set_in(a,univ(r)),set_in(set_powerset(a),univ(r)));
  return logic_apply(law,in_a);
}
static Theorem univ_upair(Symbol q,Symbol r,Symbol a,Symbol b,Theorem in_a,Theorem in_b) {
  Theorem law=univ_axiom(q,universes.upair,pair(a,b),r,and2(set_in(a,univ(r)),set_in(b,univ(r))),
    set_in(set_upair(a,b),univ(r)));
  return logic_apply(law,bool_implications_conjoin(in_a,in_b));
}
static Theorem univ_pair(Symbol q,Symbol r,Symbol a,Symbol b,Theorem in_a,Theorem in_b) {
  Theorem law=univ_axiom(q,universes.pair,pair(a,b),r,and2(set_in(a,univ(r)),set_in(b,univ(r))),
    set_in(pair(a,b),univ(r)));
  return logic_apply(law,bool_implications_conjoin(in_a,in_b));
}
/* q -> in(iunion(I,F),U(r)), from q -> in(I,U(r)) and
 * q -> allImpl(in(B,lift I),in(F,lift U(r))). */
static Theorem univ_iunion(Symbol q,Symbol r,Symbol i,Symbol f,Theorem in_i,Theorem family) {
  Symbol fam=quant_all_implies(set_in(B,ctx_lift(i)),set_in(f,ctx_lift(univ(r))));
  Theorem law=univ_axiom(q,universes.iunion,pair(i,f),r,and2(set_in(i,univ(r)),fam),set_in(set_iunion(i,f),univ(r)));
  return logic_apply(law,bool_implications_conjoin(in_i,family));
}
static Theorem univ_singleton(Symbol q,Symbol r,Symbol a,Theorem in_a) {
  Theorem unfold=proof_congruence(sets.In,set_definition(sets.Singleton,a,a),proof_refl(univ(r)));
  return logic_rewrite_reverse(univ_upair(q,r,a,a,in_a,in_a),unfold);
}
static Theorem univ_bigunion(Symbol q,Symbol r,Symbol z,Theorem in_z) {
  ScratchMark mark=theory_scratch_mark();
  Symbol quantified=quant_all_implies(set_in(B,ctx_lift(z)),set_in(B,ctx_lift(univ(r))));
  Symbol w=fol_witness(quantified,false),dom=set_in(w,z),local=and2(q,dom);
  Theorem in_w=univ_trans(local,r,w,z,logic_extract(local,dom),logic_weaken(local,in_z));
  Theorem t=univ_iunion(q,r,z,B,in_z,fol_all_intro(quantified,logic_curry(in_w)));
  Theorem unfold=proof_congruence(sets.In,set_definition(sets.Bigunion,z,z),proof_refl(univ(r)));
  return theory_scratch_return(mark,logic_rewrite_reverse(t,unfold));
}
/* q -> in(image(Z,f),U(r)), from q -> in(Z,U(r)) and
 * q -> allImpl(in(B,lift Z),in(f,lift U(r))). */
static Theorem univ_image(Symbol q,Symbol r,Symbol z,Symbol f,Theorem in_z,Theorem values) {
  ScratchMark mark=theory_scratch_mark();
  Symbol quantified=quant_all_implies(set_in(B,ctx_lift(z)),set_in(set_singleton(f),ctx_lift(univ(r))));
  Symbol y=fol_witness(quantified,false),dom=set_in(y,z),local=and2(q,dom);
  Theorem at=fol_all_eliminate(logic_weaken(local,values),y);
  ThmBody inst=parts(get_thm(at)->y);
  Theorem fy=logic_apply(at,shape(logic_extract(local,dom),inst.x));
  Theorem single=univ_singleton(local,r,parts(inst.y).x,fy);
  Theorem fam=fol_all_intro(quantified,logic_curry(single));
  Theorem t=univ_iunion(q,r,z,set_singleton(f),in_z,fam);
  Theorem unfold=proof_congruence(sets.In,set_definition(sets.Image,z,f),proof_refl(univ(r)));
  return theory_scratch_return(mark,logic_rewrite_reverse(t,unfold));
}
/* q -> in(pi_e(A,F),U(r)), from q -> in(A,U(r)) and
 * q -> allImpl(in(B,lift A),in(F,lift U(r))). Bodies are taken exactly as
 * evaluation states them, so that each binder check compares equal terms. */
static Theorem univ_pi(Symbol q,Symbol r,Symbol a,Symbol f,Theorem in_a,Theorem fibre) {
  ScratchMark mark=theory_scratch_mark();
  Symbol u=univ(r),body=set_image(set_bigunion(f),pair(ctx_lift(B),B));
  Symbol quantified=quant_all_implies(set_in(B,ctx_lift(a)),set_in(body,ctx_lift(u)));
  Symbol x=fol_witness(quantified,false),dom=set_in(x,a),local=and2(q,dom);
  Theorem in_x=logic_extract(local,dom);
  ThmBody image=parts(get_thm(fol_value(x,body))->f);       /* image(bigunion(F_x),(x,b)) */
  ThmBody bigunion=parts(image.x);
  Theorem at=fol_all_eliminate(logic_weaken(local,fibre),x);
  ThmBody inst=parts(get_thm(at)->y);
  Theorem fx=shape(logic_apply(at,shape(in_x,inst.x)),set_in(bigunion.x,u));
  Theorem big=univ_bigunion(local,r,bigunion.x,fx);
  Symbol vq=quant_all_implies(set_in(B,ctx_lift(image.x)),set_in(image.y,ctx_lift(u)));
  Symbol y=fol_witness(vq,false),ydom=set_in(y,image.x),l2=and2(local,ydom);
  ThmBody edge=parts(get_thm(fol_value(y,image.y))->f);     /* pair(x,y) */
  Theorem xu=univ_trans(l2,r,x,a,logic_weaken(l2,in_x),logic_weaken(l2,logic_weaken(local,in_a)));
  Theorem yu=univ_trans(l2,r,y,image.x,logic_extract(l2,ydom),logic_weaken(l2,big));
  Theorem pu=univ_pair(l2,r,edge.x,edge.y,shape(xu,set_in(edge.x,u)),shape(yu,set_in(edge.y,u)));
  Theorem values=fol_all_intro(vq,logic_curry(pu));
  Theorem img=univ_image(local,r,image.x,image.y,big,values);
  Theorem carrier=univ_iunion(q,r,a,body,in_a,fol_all_intro(quantified,logic_curry(img)));
  Symbol c=carrier_e(a,f),pc=set_powerset(c);
  carrier=shape(carrier,set_in(c,u));
  Theorem power=univ_powerset(q,r,pc,univ_powerset(q,r,c,carrier));
  Theorem sub=logic_from_truth(q,set_select_subset(pc,section_e(a,f)));
  Theorem in_power=logic_rewrite(shape(sub,set_subset(pi_e(a,f),pc)),set_powerset_membership(pi_e(a,f),pc));
  return theory_scratch_return(mark,univ_trans(q,r,pi_e(a,f),set_powerset(pc),in_power,power));
}

/* q -> in(y,U(R)), from q -> every_y (the second conjunct of next membership)
 * and q -> S in U(R). */
static Theorem into_base(Theorem every,Symbol r,Theorem fact) {
  Theorem at=fol_all_eliminate(every,r);
  ThmBody inst=parts(get_thm(at)->y);
  return logic_apply(at,shape(fact,inst.x));
}
/* q -> allImpl(in(B,lift A),in(F,lift U(r))), from
 * q -> allImpl(in(B,lift A),in(F,lift next_e(S))): for the ambient universe when
 * fact is zero, otherwise for a base r with q -> fact. */
static Theorem fibre_into(Symbol q,Symbol s,Symbol a,Symbol f,Theorem fibre,Symbol r,Theorem fact) {
  ScratchMark mark=theory_scratch_mark();
  Symbol quantified=quant_all_implies(set_in(B,ctx_lift(a)),set_in(f,ctx_lift(univ(r))));
  Symbol x=fol_witness(quantified,false),dom=set_in(x,a),local=and2(q,dom);
  Theorem at=fol_all_eliminate(logic_weaken(local,fibre),x);
  ThmBody inst=parts(get_thm(at)->y);
  Theorem fx=logic_apply(at,shape(logic_extract(local,dom),inst.x));
  Symbol value=parts(inst.y).x;
  Theorem split=logic_rewrite(shape(fx,set_in(value,next_e(s))),next_member(value,s));
  Theorem result=fact ? into_base(logic_and_right(split),r,logic_weaken(local,fact)) : logic_and_left(split);
  return theory_scratch_return(mark,fol_all_intro(quantified,logic_curry(result)));
}
/* q -> in(pi_e(A,F),next_e(S)), from q -> in(A,next_e(S)) and
 * q -> allImpl(in(B,lift A),in(F,lift next_e(S))). */
static Theorem next_pi(Symbol q,Symbol s,Symbol a,Symbol f,Theorem in_a,Theorem fibre) {
  ScratchMark mark=theory_scratch_mark();
  Symbol c=next_choice(s),p=pi_e(a,f);
  Theorem split=logic_rewrite(in_a,next_member(a,s));
  Theorem ambient=univ_pi(q,c,a,f,logic_and_left(split),fibre_into(q,s,a,f,fibre,c,0));
  Symbol every=next_every_at(p,s);
  Symbol r=fol_witness(every,false),fact=base_fact(r,s),local=and2(q,fact);
  Theorem has=logic_extract(local,fact);
  Theorem in_r=into_base(logic_weaken(local,logic_and_right(split)),r,has);
  Theorem pi_r=univ_pi(local,r,a,f,in_r,fibre_into(local,s,a,f,logic_weaken(local,fibre),r,has));
  Theorem all=fol_all_intro(every,logic_curry(pi_r));
  return theory_scratch_return(mark,logic_rewrite_reverse(bool_implications_conjoin(ambient,all),next_member(p,s)));
}
/* q -> in(x,next_e(S)), from q -> in(x,T) and q -> in(T,next_e(S)). */
static Theorem next_trans(Symbol q,Symbol s,Symbol x,Symbol t,Theorem in_x,Theorem in_t) {
  ScratchMark mark=theory_scratch_mark();
  Theorem split=logic_rewrite(in_t,next_member(t,s));
  Theorem ambient=univ_trans(q,next_choice(s),x,t,in_x,logic_and_left(split));
  Symbol every=next_every_at(x,s);
  Symbol r=fol_witness(every,false),fact=base_fact(r,s),local=and2(q,fact);
  Theorem t_r=into_base(logic_weaken(local,logic_and_right(split)),r,logic_extract(local,fact));
  Theorem x_r=univ_trans(local,r,x,t,logic_weaken(local,in_x),t_r);
  Theorem all=fol_all_intro(every,logic_curry(x_r));
  return theory_scratch_return(mark,logic_rewrite_reverse(bool_implications_conjoin(ambient,all),next_member(x,s)));
}

/* ---- A base, and Prop in its universe ---- */

static Theorem truth_in(Symbol q) { return logic_from_truth(q,proof_refl(boolean.True)); }
/* q -> in(false,two). */
static Theorem false_in_two(Symbol q) {
  Theorem t=logic_or_intro(refl(q,boolean.False),eq_value(boolean.False,boolean.True),false);
  t=logic_rewrite_reverse(t,set_upair_membership(boolean.False,boolean.False,boolean.True));
  return shape(t,set_in(boolean.False,sets.Two));
}
/* An element of a universe-base numeral (UBD digits over false), with
 * q -> in(element,set). The numeral must be nonzero. */
static Theorem numeral_member(Symbol q,Symbol set,Symbol *element) {
  theory_require(set!=boolean.False,"Lean universes: no universe base (zero universes)");
  ThmBody h=*get_thm(theory_node(set).definition);
  theory_require(h.x==h.y && (h.f==universes.UBD0 || h.f==universes.UBD1),"Lean universes: base numeral digit");
  if (h.f==universes.UBD1) {
    /* UBD1 X = UBD0 X ∪ {(two,false)} */
    Symbol b=pair(sets.Two,boolean.False),marker=set_singleton(b),even=unary(universes.UBD0,h.x);
    Theorem single=logic_rewrite_reverse(refl(q,b),set_singleton_membership(b,b));
    Theorem either=logic_or_intro(single,set_in(b,even),true);
    either=logic_rewrite_reverse(either,set_union2_membership(b,even,marker));
    *element=b;
    return shape(either,set_in(b,set));
  }
  /* UBD0 X = cartProd(two,X) = lam_e(two,lift X): (false,b') with b' in X. */
  Symbol inner;
  Theorem below=numeral_member(q,h.x,&inner);
  Theorem t=lam_member_intro(sets.Two,ctx_lift(h.x),boolean.False,inner,false_in_two(q),below);
  *element=pair(boolean.False,inner);
  return shape(t,set_in(*element,set));
}
/* An explicit base b of the loaded universe axioms, with q -> base(b). */
static Theorem base_witness(Symbol q,Symbol *b) {
  if (universes.IsUnivBase==boolean.True) {             /* V: every set is a base */
    *b=boolean.False;
    return shape(truth_in(q),is_base(*b));
  }
  ThmBody d=*get_thm(theory_node(universes.IsUnivBase).definition);
  if (d.f==boolean.Or) {                                /* w: false is a base */
    *b=boolean.False;
    Theorem t=logic_or_intro(refl(q,boolean.False),set_in(boolean.False,univ(boolean.False)),false);
    return shape(t,is_base(*b));
  }
  theory_require(d.f==sets.In && d.x==X,"Lean universes: finite base predicate");
  Theorem member=numeral_member(q,d.y,b);   /* sets *b before is_base reads it */
  return shape(member,is_base(*b));
}
/* q -> in(two,U(r)), from q -> base(r): a nonempty universe contains two. */
static Theorem two_in_universe(Symbol q,Symbol r,Theorem base) {
  ScratchMark mark=theory_scratch_mark();
  Symbol u=univ(r);
  Theorem nonempty=logic_apply(univ_axiom(q,universes.nonempty,r,r,is_base(r),
    unary(boolean.Not,eq_value(u,boolean.False))),base);
  Theorem some=logic_apply(shape(logic_from_truth(q,proof_equation(set_regularity(u))),
    imp2(unary(boolean.Not,eq_value(u,boolean.False)),get_thm(set_regularity(u))->y)),nonempty);
  Symbol w=fol_witness(get_thm(some)->y,true);
  Theorem in_w=logic_and_left(fol_exists_eliminate(some));
  in_w=shape(in_w,set_in(w,u));
  Theorem empty=logic_rewrite(empty_subset(q,w),set_powerset_membership(boolean.False,w));
  Theorem f=univ_trans(q,r,boolean.False,set_powerset(w),empty,univ_powerset(q,r,w,in_w));
  Theorem t=univ_singleton(q,r,boolean.False,f);
  t=logic_rewrite(t,proof_congruence(sets.In,proof_symm(set_truth()),proof_refl(u)));
  Theorem two=univ_upair(q,r,boolean.False,boolean.True,f,t);
  return theory_scratch_return(mark,shape(two,set_in(sets.Two,u)));
}
/* q -> in(two,next_e(two)). */
static Theorem two_in_next(Symbol q) {
  ScratchMark mark=theory_scratch_mark();
  Symbol b,s=sets.Two;
  Theorem base=base_witness(q,&b);
  Symbol family=next_family(s),exists=quant_exists(family);
  Theorem found=fol_exists_intro(exists,b,two_in_universe(q,b,base));
  Theorem chosen=fol_exists_eliminate(found);
  Theorem ambient=shape(chosen,set_in(s,univ(next_choice(s))));
  Symbol every=next_every_at(s,s);
  Symbol r=fol_witness(every,false),fact=base_fact(r,s),local=and2(q,fact);
  Theorem all=fol_all_intro(every,logic_curry(logic_extract(local,fact)));
  return theory_scratch_return(mark,logic_rewrite_reverse(bool_implications_conjoin(ambient,all),next_member(s,s)));
}

/* ---- The laws ---- */

/* A body under the select binder, moved by E: P * pair(bvar0,lift E). */
static Theorem rebase_body(Symbol p,Symbol e,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  Theorem lift=proof_expand(context.Lift,e,e);                          /* lift E = E * tail */
  Theorem base=proof_congruence(boolean.Pair,proof_refl(B),lift);
  Theorem moved=proof_congruence(context.Comp,proof_refl(p),base);
  Theorem pose=fol_compose(p,get_thm(base)->f);
  Theorem same=fol_equal(get_thm(pose)->f,target);
  theory_require(same!=0,"Lean universes: rebased body");
  return theory_scratch_return(mark,proof_trans(moved,proof_trans(pose,same)));
}
