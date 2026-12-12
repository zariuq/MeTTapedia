/* Observe the public tcalc decision callback twice on one rule and one
 * store. The host retains its input; this probe records, but never applies,
 * the admitted commits. */
#include "tcalc_core.h"
#include "tcalc_records.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    TcTerm atoms[5], cell, mirror, unknown;
    TcTerm payload[2];
    TcOccurrence removed[2];
    size_t commits, occurrences;
    bool seeded;
#ifdef OPEN_BAG_SCOPED_PROBE
    void *resident, *live;
#endif
} Store;
#ifdef OPEN_BAG_SCOPED_PROBE
void *open_bag_resident_new(unsigned);
void open_bag_resident_begin(void *);
bool open_bag_resident_reserve(void *,TcDecideScope *);
TcTerm open_bag_resident_import(void *, TcDecideScope *, TcTerms *, TcOccurrence, TcTerm *);
void open_bag_resident_publish(void *, void *, TcTerms *, TcOccurrence, TcTerm);
void open_bag_resident_close(void *);
void *open_bag_test_decision(TcDecideScope *);
TcTerm open_bag_test_image(void *, TcTerm);
bool open_bag_probe_reserve(void *ptr,TcDecideScope *scope) {
    Store *s=ptr;
    return !s->seeded || open_bag_resident_reserve(s->resident,scope);
}
#endif
typedef struct { size_t pos,limit; } Cursor;

static void check(bool b) { if (!b) { fputs("invalid decision observation\n",stderr); exit(2); } }
static TcTerm sym(TcTerms *t,const char *s) { return tc_symbol(t,s,strlen(s)); }
static TcTerm term(TcTerms *t,TcTerm h,TcTerm x) {
    TcTerm children[]={h,x}; return tc_expression(t,children,x?2:1);
}
static TcStoreStatus open_(void *s,const TcTerms *t,TcTerm p,void **out) {
    (void)t;(void)p; *out=calloc(1,sizeof(Cursor));
    if (*out) ((Cursor *)*out)->limit=((Store *)s)->occurrences;
    return *out ? TC_STORE_READY : TC_STORE_NO_MEMORY;
}
static TcStoreStatus next_(void *ptr,TcOccurrence *out) {
    Cursor *c=ptr; if(c->pos==c->limit) return TC_STORE_END;
    *out=c->pos++; return TC_STORE_READY;
}
static TcStoreStatus import_(void *ptr,TcDecideScope *scope,TcTerms *t,TcOccurrence i,TcTerm *out) {
    Store *s=ptr;
#ifdef OPEN_BAG_SCOPED_PROBE
    s->live=open_bag_test_decision(scope);
    *out=open_bag_resident_import(s->resident,scope,t,i,&s->unknown);
#else
    if(i>=5) return TC_STORE_INVALIDATED;
    if(i<3) *out=s->atoms[i]; else {
        if(!s->unknown) s->unknown=tc_decide_unknown(scope);
        if(!s->unknown) return TC_STORE_NO_MEMORY;
        *out=term(t,i==3?s->cell:s->mirror,s->unknown);
    }
#endif
    return *out ? TC_STORE_READY : TC_STORE_NO_MEMORY;
}
static TcCommitStatus record(void *ptr,const TcTerms *t,const TcOccurrence *taken,size_t n,
                             const TcTerm *made,size_t m) {
    (void)t; Store *s=ptr;
    check(s->commits<2 && n==1 && m==1);
#ifdef OPEN_BAG_SCOPED_PROBE
    check(s->live && s->unknown);
    open_bag_resident_publish(s->resident,s->live,(TcTerms *)t,taken[0],made[0]);
    s->live=NULL;
#endif
    s->removed[s->commits]=taken[0]; s->payload[s->commits++]=made[0];
    return TC_COMMIT_DONE;
}
static void run(unsigned nested,bool enumerate) {
    TcTerms *t=tc_terms_new(); check(t!=NULL); TcProgram *p=tc_program_new(t); check(p!=NULL);
    TcTerm gate=term(t,sym(t,"gate"),0),done=term(t,sym(t,"done"),0),opt=sym(t,"option");
    Store s={.cell=sym(t,"cell"),.mirror=sym(t,"mirror"),.occurrences=nested?6:5,.seeded=enumerate};
#ifdef OPEN_BAG_SCOPED_PROBE
    s.resident=open_bag_resident_new(nested);
#endif
    s.atoms[0]=gate; s.atoms[1]=term(t,opt,sym(t,"a")); s.atoms[2]=term(t,opt,sym(t,"b"));
    TcTerm v=tc_local(t,0),x=tc_local(t,1),y=tc_local(t,2),z=tc_local(t,3);
    TcTerm reads[]={term(t,opt,v),term(t,s.cell,x),term(t,sym(t,"keep"),y)};
    TcTerm box[]={sym(t,"box"),v,y},output[]={sym(t,"new"),y,z,z};
    TcTerm tell[]={x,nested?tc_expression(t,box,3):v},make=nested?tc_expression(t,output,4):done;
    TcRule r={.name="choose",.take=&gate,.takes=1,.read=reads,.reads=nested?3:2,.tell=tell,.tells=1,
              .make=&make,.makes=1,.locals=nested?4:2};
    check(tc_program_add_ordered_rule(p,&r));
    TcStoreOps ops={.store=&s,.open=open_,.next=next_,.close=free,.import=import_,.commit=record};
    TcInterpretation how={.step=TC_STEP_ONE,.store=TC_STORE_MULTISET,.ask=TC_ASK_AFTER_TELLS};
    if(enumerate) {
#ifdef OPEN_BAG_SCOPED_PROBE
        uint64_t count=0;open_bag_resident_begin(s.resident);
        check(tc_find_firings(p,0,&how,&ops,&count)==TC_DECIDED_ADMITTED && count==2);
#else
        check(false);
#endif
    } else for(size_t i=0;i<2;i++) {
        const TcOccurrence pick[]={0,i+1,3,5}; const TcTerm *made=NULL;size_t nm=0;s.unknown=0;
#ifdef OPEN_BAG_SCOPED_PROBE
        open_bag_resident_begin(s.resident);
#endif
        check(tc_decide(p,0,&how,&ops,pick,nested?4:3,t,&made,&nm)==TC_DECIDED_ADMITTED);
        check(nm==1 && made[0]==s.payload[i] && s.unknown);
    }
    check(s.commits==2 && s.removed[0]==0 && s.removed[1]==0);
    if(!nested) {
        check(s.payload[0]==done && s.payload[1]==done);
        puts("two admitted selections; identical taken IDs and made term IDs");
    }
#ifdef OPEN_BAG_SCOPED_PROBE
    open_bag_resident_close(s.resident);
    if(enumerate) puts("all-firings search: reserved resident slots survive backtracking");
#endif
    tc_program_free(p); tc_terms_free(t);
}
/* No private access here. Issue one new imported unknown per distinct
 * resident identity in a single tc_find_firings call. Detect a recycled
 * coordinate before a host could mistake it for the old variable. */
typedef struct { Store store; TcTerm handles[2]; bool collision; } Rewind;
static TcStoreStatus rewind_import(void *ptr,TcDecideScope *scope,TcTerms *t,TcOccurrence i,TcTerm *out) {
    Rewind *r=ptr;check(i<2);
    if(!r->handles[i]) {
        r->handles[i]=tc_decide_unknown(scope);check(r->handles[i]!=0);
        if(r->handles[1-i]==r->handles[i]) { r->collision=true; return TC_STORE_INVALIDATED; }
    }
    *out=term(t,r->store.cell,r->handles[i]);return TC_STORE_READY;
}
static TcCommitStatus rewind_commit(void *ptr,const TcTerms *t,const TcOccurrence *taken,size_t n,
                                    const TcTerm *made,size_t m) {
    (void)t;(void)taken;(void)made;check(n==0 && m==1);((Rewind *)ptr)->store.commits++;return TC_COMMIT_DONE;
}
static void rewind_control(void) {
    TcTerms *t=tc_terms_new();check(t!=NULL);TcProgram *p=tc_program_new(t);check(p!=NULL);
    Rewind ctx={.store={.occurrences=2,.cell=sym(t,"cell")}};
    TcTerm pat=term(t,ctx.store.cell,tc_local(t,0)),made=term(t,sym(t,"ok"),0);
    TcRule r={.name="watch",.read=&pat,.reads=1,.make=&made,.makes=1,.locals=1};
    check(tc_program_add_ordered_rule(p,&r));
    TcStoreOps ops={.store=&ctx,.open=open_,.next=next_,.close=free,.import=rewind_import,.commit=rewind_commit};
    TcInterpretation how={.step=TC_STEP_ONE,.store=TC_STORE_MULTISET,.ask=TC_ASK_AFTER_TELLS};
    uint64_t count=0;TcDecision result=tc_find_firings(p,0,&how,&ops,&count);
    if(ctx.collision) {
        check(result==TC_DECIDED_INVALIDATED && count==1 && ctx.store.commits==1);
        puts("public fresh-unknown handle recycled after undo; declined before aliasing two residents");
    } else {
        check(result==TC_DECIDED_ADMITTED && count==2 && ctx.store.commits==2);
        puts("public import allocator kept both resident handles distinct");
    }
    tc_program_free(p);tc_terms_free(t);
}
int main(void) {
    run(0,false);
    rewind_control();
#ifdef OPEN_BAG_SCOPED_PROBE
    run(1,false);
    run(1,true);
#endif
    return 0;
}
