/* Observe the original two ask cuts and the store after a failed tell.
 * A later successful binding also probes whether a temporary watch leaked. */
#include "tcalc_ref.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "failed: %s\n", #test); exit(1); } } while (0)

static tr_term pair(tr_ctx *c, tr_term a, tr_term b) {
    tr_term args[] = {a,b};
    return tr_app(c,tr_symbol(c,"pair",2),args);
}

static void same(const tr_state *a, const tr_state *b, tr_occ through) {
    CHECK(tr_state_equal(a,b) && tr_state_revision(a)==tr_state_revision(b));
    CHECK(tr_state_grade(a)==tr_state_grade(b) && tr_diseq_raw_count(a)==tr_diseq_raw_count(b));
    for (tr_occ id=1; id<=through; ++id) {
        tr_term x=0,y=0;
        CHECK(tr_state_was_born(a,id)==tr_state_was_born(b,id));
        CHECK(tr_present(a,id,&x)==tr_present(b,id,&y) && x==y);
    }
}

static void trial(tr_backend be, tr_ask_cut cut) {
    tr_ctx *c=tr_ctx_new();
    tr_state *s=tr_state_new(c);
    tr_state_set_backend(s,be);
    tr_state_set_born_ledger(s,true);
    tr_term red=tr_const(c,"red"),blue=tr_const(c,"blue"),green=tr_const(c,"green");
    tr_term x=tr_var(c,0),y=tr_var(c,1),z=tr_var(c,2);
    tr_make seed={.label=pair(c,tr_local(c,0),pair(c,tr_local(c,1),tr_local(c,2)))};
    tr_occ id=0;
    tr_result res={.made=&id};
    tr_firing initial={.locals=3,.makes=&seed,.nmakes=1};
    CHECK(tr_fire(s,&initial,&res)==TR_ADMITTED && id==1);
    tr_eq apart={pair(c,x,y),pair(c,red,blue)};
    tr_firing retain={.apart=&apart,.napart=1};
    CHECK(tr_fire(s,&retain,&res)==TR_ADMITTED);
    tr_state *before_x=tr_state_clone(s);
    tr_eq first={x,red};
    tr_firing fix_x={.tells=&first,.ntells=1};
    CHECK(tr_fire(s,&fix_x,&res)==TR_ADMITTED);
    tr_state *entry=tr_state_clone(s);

    tr_eq second={y,blue}, temporary={z,green};
    tr_use take={seed.label,1};
    CHECK(tr_present(s,1,&take.pattern));
    tr_make product={.label=tr_const(c,"product")};
    tr_guard false_guard={.kind=TR_G_DIFFERENT,.a=x,.b=red};
    tr_firing clash={.takes=&take,.ntakes=1,.makes=&product,.nmakes=1,.tells=&second,.ntells=1,
                     .apart=&temporary,.napart=1,.guards=&false_guard,.nguards=1};
    tr_firing_ext ext={.ask_cut=cut};
    tr_reason expected=cut==TR_ASK_BEFORE_TELLS ? TR_GUARD : TR_UNSOLVABLE;
    CHECK(tr_admits_ext(s,&clash,&ext,&res)==TR_REFUSED && res.reason==expected);
    same(s,entry,3);
    CHECK(tr_fire_ext(s,&clash,&ext,&res)==TR_REFUSED && res.reason==expected);
    same(s,entry,3);

    tr_eq viable[]={{z,green},{y,green}};
    tr_firing sibling={.tells=viable,.ntells=2,.makes=&product,.nmakes=1};
    CHECK(tr_fire(s,&sibling,&res)==TR_ADMITTED && id==2);
    CHECK(tr_fire(entry,&sibling,&res)==TR_ADMITTED && id==2);
    same(s,entry,3);
    CHECK(tr_resolve(s,z)==green && tr_resolve(s,y)==green);

    /* Counterfactual from the actual earlier checkpoint, not from stale x=red. */
    tr_firing fix_y={.tells=&second,.ntells=1};
    CHECK(tr_fire(before_x,&fix_y,&res)==TR_ADMITTED);
    tr_guard exclusion={.kind=TR_G_DIFFERENT,.a=x,.b=red};
    tr_firing ask={.guards=&exclusion,.nguards=1};
    CHECK(tr_admits(before_x,&ask,&res)==TR_ADMITTED);
    CHECK(tr_fire(before_x,&fix_x,&res)==TR_REFUSED && res.reason==TR_UNSOLVABLE);

    tr_state_free(before_x); tr_state_free(entry); tr_state_free(s); tr_ctx_free(c);
}

int main(void) {
    const tr_backend backends[]={TR_BACKEND_C,TR_BACKEND_X86,TR_BACKEND_CHECKED,TR_BACKEND_VERICORE};
    for (size_t i=0;i<sizeof(backends)/sizeof(*backends);++i) {
        trial(backends[i],TR_ASK_BEFORE_TELLS);
        trial(backends[i],TR_ASK_AFTER_TELLS);
    }
    puts("eight original admission/commit/rollback checks across four native modes");
    return 0;
}
