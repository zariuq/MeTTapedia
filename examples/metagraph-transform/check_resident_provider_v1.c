/* Contract test for the optional v1 scoped provider candidate. */
#include "tcalc_core.h"
#include "tcalc_records.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    TcTerms *terms;
    TcTerm atoms[5], resident, observed[4], cell, a, b;
    TcStoreStatus prepare_status;
    TcCommitStatus result;
    size_t prepares, commits;
} Test;
static void require(bool b,int line) {
    if (!b) { fprintf(stderr,"scoped provider contract failed at line %d\n",line); exit(1); }
}
#define check(condition) require((condition),__LINE__)
static TcTerm sym(TcTerms *t,const char *s) { return tc_symbol(t,s,strlen(s)); }
static TcTerm app(TcTerms *t,TcTerm a,TcTerm b) { TcTerm xs[]={a,b}; return tc_expression(t,xs,2); }
static TcStoreStatus prepare(void *p,TcDecideScope *scope) {
    Test *s=p; ++s->prepares;
    if (s->prepare_status!=TC_STORE_READY) return s->prepare_status;
    s->resident=tc_decide_unknown(scope);
    return s->resident ? TC_STORE_READY : TC_STORE_NO_MEMORY;
}
static TcStoreStatus open_(void *p,const TcTerms *t,TcTerm pattern,void **c) {
    (void)p;(void)t;(void)pattern;
    *c=calloc(1,sizeof(size_t)); return *c ? TC_STORE_READY : TC_STORE_NO_MEMORY;
}
static TcStoreStatus next_(void *cursor,TcOccurrence *out) {
    size_t *i=cursor;
    if (*i==5) return TC_STORE_END;
    *out=(*i)++; return TC_STORE_READY;
}
static TcStoreStatus import_(void *p,TcDecideScope *scope,TcTerms *t,TcOccurrence i,TcTerm *out) {
    Test *s=p; (void)scope;
    if (i>=5 || !s->resident) return TC_STORE_INVALIDATED;
    *out=i<3 ? s->atoms[i] : app(t,i==3?s->cell:sym(t,"mirror"),s->resident);
    return *out ? TC_STORE_READY : TC_STORE_NO_MEMORY;
}
static TcCommitStatus commit(void *p,TcBindingView *view,
        const TcOccurrence *taken,size_t n,const TcTerm *made,size_t m) {
    Test *s=p; TcTerms *t=s->terms;
    check(n==1 && taken[0]==0 && m==1 && s->commits<4);
    check(tc_kind(t,made[0])==TC_UNKNOWN && made[0]!=s->resident);
    TcTerm image=0;
    check(tc_binding_image(NULL,s->a,&image)==TC_STORE_INVALIDATED && !image);
    check(tc_binding_image(view,s->a,NULL)==TC_STORE_INVALIDATED);
    check(tc_binding_image(view,made[0],&image)==TC_STORE_INVALIDATED && !image);
    check(tc_binding_image(view,s->a,&image)==TC_STORE_READY && image==s->a);
    check(tc_binding_image(view,s->resident,&image)==TC_STORE_READY);
    check(image==s->a || image==s->b);
    s->observed[s->commits++]=image;
    return s->result;
}
static TcCommitStatus empty_commit(void *env,TcBindingView *view,const TcOccurrence *taken,size_t n,
                                   const TcTerm *made,size_t m) {
    Test *s=env; (void)taken;
    check(view && n==0 && m==1 && made[0]==s->a);
    ++s->commits;
    return TC_COMMIT_DONE;
}
int main(void) {
    TcTerms *t=tc_terms_new(); check(t!=NULL);
    TcProgram *p=tc_program_new(t); check(p!=NULL);
    Test s={.terms=t,.prepare_status=TC_STORE_READY,.result=TC_COMMIT_DONE,.cell=sym(t,"cell"),.a=sym(t,"a"),.b=sym(t,"b")};
    TcTerm gate=sym(t,"gate"),opt=sym(t,"option"),v=tc_local(t,0),x=tc_local(t,1),fresh=tc_local(t,2);
    s.atoms[0]=gate; s.atoms[1]=app(t,opt,s.a); s.atoms[2]=app(t,opt,s.b);
    TcTerm read[]={app(t,opt,v),app(t,s.cell,x)},tell[]={x,v};
    TcRule r={.name="choose",.take=&gate,.takes=1,.read=read,.reads=2,.tell=tell,.tells=1,
              .make=&fresh,.makes=1,.locals=3};
    check(tc_program_add_ordered_rule(p,&r));
    TcInterpretation how={.step=TC_STEP_ONE,.store=TC_STORE_MULTISET,.ask=TC_ASK_AFTER_TELLS};
    TcStoreOps ops={.store=&s,.open=open_,.next=next_,.close=free,.import=import_};
    TcStoreBindings hook={.size=sizeof hook,.version=TC_STORE_BINDINGS_VERSION,.prepare=prepare,.commit=commit};
    uint64_t count=0;
    TcOccurrence picks[]={0,1,3};
    check(tc_decide_with_bindings(p,0,&how,&ops,NULL,picks,3,t)==TC_DECIDED_INVALIDATED);
    check(tc_find_firings_with_bindings(p,0,&how,&ops,NULL,&count)==TC_DECIDED_INVALIDATED && count==0);
    check(tc_find_firings_with_bindings(p,0,&how,&ops,NULL,NULL)==TC_DECIDED_DECLINED);
    check(tc_find_firings(p,0,&how,&ops,&count)==TC_DECIDED_DECLINED && s.prepares==0);
    for (unsigned i=0;i<4;i++) {
        TcStoreBindings bad=hook;
        if (i==0) bad.size=0;
        if (i==1) bad.version++;
        if (i==2) bad.prepare=NULL;
        if (i==3) bad.commit=NULL;
        check(tc_decide_with_bindings(p,0,&how,&ops,&bad,picks,3,t)==TC_DECIDED_INVALIDATED);
        check(tc_find_firings_with_bindings(p,0,&how,&ops,&bad,&count)==TC_DECIDED_INVALIDATED);
        check(tc_find_firings_with_bindings(p,0,&how,&ops,&bad,NULL)==TC_DECIDED_DECLINED);
        check(!s.prepares && !s.commits && !count);
    }
    check(tc_decide_with_bindings(p,0,&how,&ops,&hook,picks,3,t)==TC_DECIDED_ADMITTED);
    check(s.observed[0]==s.a && s.prepares==1);
    picks[1]=2;
    check(tc_decide_with_bindings(p,0,&how,&ops,&hook,picks,3,t)==TC_DECIDED_ADMITTED);
    check(s.observed[1]==s.b && s.prepares==2);
    s.commits=0;
    check(tc_find_firings_with_bindings(p,0,&how,&ops,&hook,&count)==TC_DECIDED_ADMITTED);
    check(s.prepares==3 && count==2 && s.commits==2 && s.observed[0]!=s.observed[1]);
    s.prepare_status=TC_STORE_INTERRUPTED;
    check(tc_find_firings_with_bindings(p,0,&how,&ops,&hook,&count)==TC_DECIDED_INTERRUPTED && count==0 && s.commits==2);
    check(tc_decide_with_bindings(p,0,&how,&ops,&hook,picks,3,t)==TC_DECIDED_INTERRUPTED);
    s.prepare_status=TC_STORE_READY; s.result=TC_COMMIT_REFUSED;
    /* A policy refusal skips that candidate in all-firings search, while
     * the selected call reports its single refusal to the caller. */
    s.commits=0;
    check(tc_find_firings_with_bindings(p,0,&how,&ops,&hook,&count)==TC_DECIDED_DECLINED && count==0 && s.commits==2);
    check(tc_decide_with_bindings(p,0,&how,&ops,&hook,picks,3,t)==TC_DECIDED_STORE_REFUSED);
    s.result=TC_COMMIT_HOST_ERROR; s.commits=0;
    check(tc_find_firings_with_bindings(p,0,&how,&ops,&hook,&count)==TC_DECIDED_HOST_ERROR && count==0 && s.commits==1);
    TcRule empty={.name="empty",.make=&s.a,.makes=1};
    check(tc_program_add_ordered_rule(p,&empty));
    s.commits=0; hook.commit=empty_commit;
    check(tc_decide_with_bindings(p,1,&how,&ops,&hook,NULL,1,t)==TC_DECIDED_DECLINED);
    check(tc_decide_with_bindings(p,1,&how,&ops,&hook,NULL,0,t)==TC_DECIDED_ADMITTED);
    check(s.commits==1);
    tc_program_free(p); tc_terms_free(t);
    puts("Scoped v1: selected and enumerated readback, stable resident, fresh rejection, interrupt and refusal passed");
    return 0;
}
