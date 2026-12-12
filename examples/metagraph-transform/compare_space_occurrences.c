/* Use the store's own embedding fixture, allocator and lifetime discipline. */
#define main store_address_regression_main
#include "tests/support/test_store_addresses.c"
#undef main
#include <inttypes.h>

static void print_positions(const char *stage, Space *s, AtomId part, const CettaTermEquality *eq) {
    CettaIndex *out = NULL;
    CettaCount found = 0;
    bool ok = eq ? space_containing_equal(s,eq,part,&out,&found) : space_containing(s,part,&out,&found);
    if (!ok) abort();
    printf("%s %s",stage,eq ? eq->name : "physical");
    for (CettaCount n=0; n<found; ++n) printf(" %" PRIu64,(uint64_t)out[n]);
    puts("");
    free(out);
}

/* Compare two sound *literal variable* candidate filters on the same
 * production index. Neither the global variant key nor the runtime
 * comparator is changed. Counters are callback calls, not elapsed time. */
static uint64_t keys, tests;
static bool full_key(const TermUniverse *u, AtomId id, uint64_t *out) {
    ++keys;
    return cetta_term_equality_he.key(u,id,out);
}
static bool literal_var_key(const TermUniverse *u, AtomId id, uint64_t *out) {
    ++keys;
    if (tu_kind(u,id) != ATOM_VAR) return cetta_term_equality_he.key(u,id,out);
    *out = cetta_term_key_step(CETTA_TERM_KEY_VARIABLE,var_id_mix(tu_var_id(u,id)));
    return true;
}
static bool literal_test(const TermUniverse *u, AtomId a, AtomId b) {
    ++tests;
    if (tu_kind(u,a) == ATOM_VAR && tu_kind(u,b) == ATOM_VAR)
        return var_id_eq(tu_var_id(u,a),tu_var_id(u,b));
    return cetta_term_equality_he.equal(u,a,b);
}
static bool compare_candidates(const TermUniverse *u, AtomId id) {
    (void)u; (void)id; return false;
}
static void bucket_read(Space *s, AtomId id, const CettaTermEquality *eq,
                        const char *phase, unsigned width, bool found, bool extended) {
    keys = tests = 0;
    CettaCount size = 0; CettaIndex *out = NULL;
    if (!space_containing_equal(s,eq,id,&out,&size)) abort();
    if (found) {
        if (size != (extended ? 4u : 3u) || out[0] != 0u || out[1] != width ||
            out[2] != width+1u || (extended && out[3] != width+2u)) abort();
    } else if (size) abort();
    printf("%s %s %u %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",eq->name,phase,width,size,keys,tests);
    free(out);
}
static void bucket_trial(unsigned width, bool precise) {
    Trial t;
    trial_open(&t,"he");
    TermUniverse *u = t.universe; Space *s = trial_space(&t,SPACE_KIND_ATOM);
    CettaTermEquality eq = cetta_term_equality_he;
    eq.equal = literal_test; eq.identity = compare_candidates;
    eq.name = precise ? "varid" : "shared";
    eq.key = precise ? literal_var_key : full_key;
    SymbolId spelling = symbol_intern_cstr(g_symbols,"x");
    AtomId q = tu_intern_var(u,spelling,var_id_from_base(42u)), head = term(&t,"holds");
    for (unsigned i=0; i<width; ++i) {
        AtomId kids[] = {head,tu_intern_var(u,spelling,var_id_from_base(42u+i))};
        space_add_atom_id(s,tu_expr_from_ids(u,kids,2));
    }
    AtomId alias = tu_intern_named_var(u,term(&t,"one"),var_id_from_base(42u));
    AtomId kids[] = {head,alias}, termId = tu_expr_from_ids(u,kids,2);
    space_add_atom_id(s,termId); space_add_atom_id(s,termId);
    AtomId miss = tu_intern_var(u,spelling,var_id_from_base(43u+width));
    bucket_read(s,q,&eq,"cold",width,true,false);
    bucket_read(s,q,&eq,"warm",width,true,false);
    bucket_read(s,miss,&eq,"missing",width,false,false);
    kids[1] = tu_intern_named_var(u,term(&t,"two"),var_id_from_base(42u));
    space_add_atom_id(s,tu_expr_from_ids(u,kids,2));
    bucket_read(s,q,&eq,"updated",width,true,true);
    trial_close(&t);
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1],"--buckets")) {
        char *end = NULL; unsigned long width = strtoul(argv[2],&end,10);
        if (!argv[2][0] || *end || width<1 || width>65536) return 2;
        bucket_trial((unsigned)width,false); bucket_trial((unsigned)width,true);
        return 0;
    }
    if (argc > 1) return store_address_regression_main(argc,argv);
    Trial t;
    trial_open(&t,"he");
    TermUniverse *u = t.universe;
    Space *s = trial_space(&t,SPACE_KIND_ATOM);
    VarId v = var_id_from_base(42u);
    AtomId head = term(&t,"hold"), key = term(&t,"left");
    AtomId x = tu_intern_var(u,symbol_intern_cstr(g_symbols,"x"),v);
    AtomId alias = tu_intern_named_var(u,key,v);
    AtomId other = tu_intern_named_var(u,key,var_id_from_base(43u));
    AtomId aa[] = {head,x}, bb[] = {head,alias}, cc[] = {head,other}, dd[] = {x,head};
    AtomId plain = tu_expr_from_ids(u,aa,2), named = tu_expr_from_ids(u,bb,2);
    AtomId distinct = tu_expr_from_ids(u,cc,2), headOnly = tu_expr_from_ids(u,dd,2);
    if (plain == named || plain == CETTA_ATOM_ID_NONE || named == CETTA_ATOM_ID_NONE ||
        distinct == CETTA_ATOM_ID_NONE || headOnly == CETTA_ATOM_ID_NONE) abort();
    AtomId seeds[] = {plain,named,named,distinct,headOnly};
    const CettaTermEquality *modes[] = {NULL,&cetta_term_equality_he,&cetta_term_equality_petta,&cetta_term_equality_tcalc};
    space_add_atom_id(s,seeds[0]);
    for (unsigned j=0; j<4; ++j) print_positions("initial",s,x,modes[j]);
    for (size_t i=1; i<5; ++i) space_add_atom_id(s,seeds[i]);
    for (unsigned j=0; j<4; ++j) print_positions("extended",s,x,modes[j]);
    trial_close(&t);
    return 0;
}
