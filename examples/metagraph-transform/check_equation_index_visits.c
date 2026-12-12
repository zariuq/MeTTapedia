/* Observe original candidates and emissions without choosing their order or
 * evaluating a body. In this fixture ONLY each declaration has a unique
 * literal RHS equal to its source rank: this is not an occurrence API. */
#include "space.h"
#include "space_match_backend.h"
#include "symbol.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { CAP = 256 };
typedef struct {
    size_t visited[CAP], nvis, offers[CAP], len, stop;
    bool stopped, without_plan;
    int deny;
} Trace;

static size_t literal(const Atom *a) {
    assert(a && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_INT);
    assert(a->ground.ival >= 0 && a->ground.ival < CAP);
    return (size_t)a->ground.ival;
}
static bool candidate(Atom *eq, void *ctx, QueryEquationPlan *plan) {
    Trace *trace=ctx;
    assert(!trace->stopped && trace->nvis<CAP && eq->kind==ATOM_EXPR && eq->expr.len==3);
    (void)plan;
    size_t rank=literal(eq->expr.elems[2]);
    trace->visited[trace->nvis++]=rank;
    return (int)rank != trace->deny;
}
static bool emitted(Atom *result, const Bindings *bindings, void *ctx) {
    Trace *trace=ctx;
    size_t rank=literal(result);
    (void)bindings;
    assert(!trace->stopped && trace->len<CAP);
    if (!trace->without_plan) assert(trace->nvis && trace->visited[trace->nvis-1]==rank);
    trace->offers[trace->len++]=rank;
    if (trace->len==trace->stop) trace->stopped=true;
    return !trace->stopped;
}
static Atom *app(Arena *a,Atom *head,Atom *x,Atom *y) {
    Atom *fields[]={head,x,y};
    return atom_expr(a,fields,3);
}
static void array(const size_t *xs,size_t len) {
    putchar('[');
    for (size_t i=0;i<len;i++) printf("%s%zu",i ? "," : "",xs[i]);
    putchar(']');
}
static void trial(const char *id,const char *pattern,size_t stop,int deny,bool indexed,bool wide) {
    Arena persistent,syntax,match;
    arena_init(&persistent); arena_init(&syntax); arena_init(&match);
    TermUniverse u;
    assert(term_universe_init_with_store_format(&u,wide ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&u,&persistent);
    Space s;
    space_init_with_universe(&s,&u);
    assert(space_match_backend_try_set(&s,indexed ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
    Atom *head=atom_symbol(&syntax,"visit-pick"), *wanted=atom_symbol(&syntax,"wanted");
    Atom *miss=atom_symbol(&syntax,"other"), *last=atom_symbol(&syntax,"end");
    Atom *eq=atom_symbol_id(&syntax,g_builtin_syms.equals);
    for (size_t i=0;pattern[i];i++) {
        Atom *lhs=NULL, *raw;
        switch (pattern[i]) {
        case '.': break;
        case 'W': lhs=app(&syntax,atom_var(&syntax,"H"),wanted,last); break;
        case 'O': lhs=app(&syntax,head,atom_var(&syntax,"X"),last); break;
        case 'E': lhs=app(&syntax,head,wanted,last); break;
        case 'M': lhs=app(&syntax,head,miss,last); break;
        default: abort();
        }
        raw=lhs ? app(&syntax,eq,lhs,atom_int(&syntax,(int64_t)i)) : atom_symbol(&syntax,"metadata");
        AtomId atom=term_universe_store_atom_id(&u,NULL,raw);
        assert(atom!=CETTA_ATOM_ID_NONE); space_add_atom_id(&s,atom);
    }
    Atom *query=app(&syntax,head,wanted,last);
    Trace seen={.stop=stop,.deny=deny};
    CettaCount count=query_equations_visit_planned(&s,query,&match,candidate,&seen,emitted,&seen);
    assert(count==seen.len);
    if (deny<0) {
        Trace ordinary={.stop=stop,.deny=-1,.without_plan=true};
        assert(query_equations_visit(&s,query,&match,emitted,&ordinary)==count);
        assert(ordinary.stopped==seen.stopped && !memcmp(ordinary.offers,seen.offers,count*sizeof(size_t)));
    }
    printf("{\"id\":\"%s\",\"wide\":%s,\"indexed\":%s,\"visits\":",id,wide?"true":"false",indexed?"true":"false");
    array(seen.visited,seen.nvis); fputs(",\"offeredRanks\":",stdout); array(seen.offers,seen.len);
    printf(",\"visitorStopped\":%s}\n",seen.stopped?"true":"false");
    space_free(&s); term_universe_free(&u); arena_free(&match); arena_free(&syntax); arena_free(&persistent);
}
static void members(bool wide,bool indexed) {
    Arena persistent,syntax;
    arena_init(&persistent); arena_init(&syntax);
    TermUniverse u;
    assert(term_universe_init_with_store_format(&u,wide ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&u,&persistent);
    Space stores[3];
    Atom *head=atom_symbol(&syntax,"member-pick"), *arg=atom_symbol(&syntax,"k");
    Atom *q=atom_expr2(&syntax,head,arg), *eq=atom_symbol_id(&syntax,g_builtin_syms.equals);
    Atom *shared=app(&syntax,eq,q,atom_int(&syntax,1));
    for (size_t j=0;j<3;j++) {
        space_init_with_universe(&stores[j],&u);
        assert(space_match_backend_try_set(&stores[j],indexed ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
        space_add(&stores[j],shared);
        space_add(&stores[j],app(&syntax,eq,q,atom_int(&syntax,(int64_t)(10+j))));
        if (j) assert(space_add_dependency(&stores[0],&stores[j]));
    }
    SpaceEquationOccurrenceId old={0};
    for (size_t pass=0;pass<2;pass++) {
        if (pass) {
            space_free(&stores[2]); /* the old member is unlinked; do not dereference it */
            space_init_with_universe(&stores[2],&u);
            assert(space_match_backend_try_set(&stores[2],indexed ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
            space_add(&stores[2],shared);
            space_add(&stores[2],app(&syntax,eq,q,atom_int(&syntax,12)));
            assert(space_add_dependency(&stores[0],&stores[2]));
            assert(!space_read_token_matches_live_space(old.read,&stores[2]));
        }
        Trace result={.without_plan=true,.deny=-1};
        assert(query_equations_visit(&stores[0],q,&syntax,emitted,&result)==6);
        SpaceEquationCursor cursor;
        assert(space_equation_cursor_init(&stores[0],symbol_intern_cstr(g_symbols,"member-pick"),&cursor));
        printf("{\"id\":\"member-local-ranks\",\"pass\":%zu,\"wide\":%s,\"indexed\":%s,\"word\":[",
               pass,wide?"true":"false",indexed?"true":"false");
        for (size_t n=0;n<6;n++) {
            SpaceEquationOccurrence occ;
            size_t j=n/2;
            assert(space_rule_cursor_read(&cursor,&occ)==SPACE_EQUATION_CURSOR_ITEM);
            assert(occ.id.read.space==&stores[j] && occ.id.logical_index==n%2);
            assert(literal(occ.rhs)==result.offers[n]);
            if (n==4 && !pass) old=occ.id;
            if (n==4 && pass) assert(old.equation_id==occ.id.equation_id && old.read.instance_id!=occ.id.read.instance_id);
            const char *member=j==0?"self":j==1?"first":pass?"replacement":"second";
            printf("%s[\"%s\",%zu,%zu]",n?",":"",member,(size_t)occ.id.logical_index,result.offers[n]);
        }
        SpaceEquationOccurrenceId end;
        assert(space_equation_cursor_next(&cursor,&end)==SPACE_EQUATION_CURSOR_END);
        puts("]}");
    }
    for (size_t i=3;i>0;i--) space_free(&stores[i-1]);
    term_universe_free(&u); arena_free(&syntax); arena_free(&persistent);
}
int main(int argc, char **argv) {
    if (argc==2 && !strcmp(argv[1],"--members")) {
        SymbolTable symbols;
        symbol_table_init(&symbols); symbol_table_init_builtins(&symbols,&g_builtin_syms); g_symbols=&symbols;
        for (int wide=0;wide<2;wide++) for (int ix=0;ix<2;ix++) members(wide,ix);
        symbol_table_free(&symbols); return 0;
    }
    if (argc!=6 || strcmp(argv[1],"--lookup") || !argv[2][0] ||
        strspn(argv[2],"abcdefghijklmnopqrstuvwxyz0123456789-")!=strlen(argv[2]) ||
        strlen(argv[3])>=CAP/2 || strspn(argv[3],".WOEM")!=strlen(argv[3])) return 2;
    char *end=NULL;
    long stop=strtol(argv[4],&end,10);
    if (!argv[4][0] || *end || stop<0 || stop>CAP) return 2;
    long deny=strtol(argv[5],&end,10);
    if (!argv[5][0] || *end || deny< -1 || deny>=(long)strlen(argv[3])) return 2;
    SymbolTable symbols;
    symbol_table_init(&symbols); symbol_table_init_builtins(&symbols,&g_builtin_syms); g_symbols=&symbols;
    for (int wide=0;wide<2;wide++) for (int ix=0;ix<2;ix++) {
        trial(argv[2],argv[3],(size_t)stop,(int)deny,ix,wide);
    }
    symbol_table_free(&symbols); return 0;
}
