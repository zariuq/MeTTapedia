/* Check the interned-term and materialized-atom views of the same occurrences. */
#include "atom.h"
#include "symbol.h"
#include "term_equality.h"
#include "term_parts.h"
#include "tests/test_runtime_stats_stubs.h"
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
#include <inttypes.h>
#include <string.h>

static bool compat;
bool eval_current_uses_rust_he_compat_semantics(void) { return compat; }

static int compare(TermUniverse *u, const char *test, const CettaTermEquality *eq,
                   AtomId a, AtomId b) {
    Atom *x = term_universe_get_atom(u, a), *y = term_universe_get_atom(u, b);
    if (!x || !y) abort();
    bool by_atom = eq->equal_atoms(x, y), by_id = eq->equal(u, a, b);
    bool identity = eq->identity(u, a);
    uint64_t kx, ky;
    bool keys = eq->key(u, a, &kx) && eq->key(u, b, &ky);
    printf("%s %s: same-id=%d equal-atoms=%d equal-ids=%d identity=%d same-key=%d\n",
           test, eq->name, a == b, by_atom, by_id, identity, keys && kx == ky);
    return by_atom != by_id || (identity && by_atom != (a == b)) || (by_atom && keys && kx != ky);
}

static long long integer(const char *text) {
    char *end = NULL; errno = 0;
    long long n = strtoll(text, &end, 10);
    if (!text[0] || *end || errno) abort();
    return n;
}

static AtomId literal(TermUniverse *u, Arena *arena, StateCell cells[2], char *text, Atom **fallback) {
    char *sep = strchr(text, ':');
    if (!sep) abort();
    *sep++ = 0;
    if (!strcmp(text,"v") || !strcmp(text,"named")) {
        char *name = strchr(sep, ':');
        if (!name || !name[1]) abort();
        *name++ = 0;
        long long id = integer(sep);
        if (id < 0) abort();
        SymbolId sym = symbol_intern_cstr(g_symbols,name);
        VarId v = var_id_from_base((uint64_t)id);
        return !strcmp(text,"v") ? tu_intern_var(u,sym,v) : tu_intern_named_var(u,tu_intern_symbol(u,sym),v);
    }
    if (!strcmp(text,"i")) return tu_intern_int(u,integer(sep));
    if (!strcmp(text,"b")) return tu_intern_bigint(u,sep);
    if (!strcmp(text,"q")) return tu_intern_rational(u,sep);
    if (!strcmp(text,"f")) {
        if (strlen(sep) != 16 || strspn(sep,"0123456789abcdefABCDEF") != 16) abort();
        uint64_t bits = strtoull(sep,NULL,16); double v; memcpy(&v,&bits,sizeof v);
        return tu_intern_float(u,v);
    }
    if (!strcmp(text,"sym")) return tu_intern_symbol(u,symbol_intern_cstr(g_symbols,sep));
    if (!strcmp(text,"str")) return tu_intern_string(u,sep);
    if (!strcmp(text,"bool") && (!strcmp(sep,"true") || !strcmp(sep,"false")))
        return tu_intern_bool(u,!strcmp(sep,"true"));
    if (!strcmp(text,"cell")) {
        long long n = integer(sep); if (n != 0 && n != 1) abort();
        Atom *a = atom_state(arena,&cells[n]);
        *fallback = a;
        return term_universe_store_atom_id(u,arena,a);
    }
    abort();
}

/* Numeric output: observer, materialized comparison, ID comparison,
 * same handle, positive/negative identity certificate, key agreement. */
static void vector(TermUniverse *u, Arena *arena, char **args) {
    StateCell cells[2] = {{0}};
    cells[0].value = atom_int(arena,integer(args[4]));
    cells[1].value = atom_int(arena,integer(args[5]));
    Atom *x = NULL, *y = NULL, *s = NULL;
    AtomId a = literal(u,arena,cells,args[0],&x), b = literal(u,arena,cells,args[1],&y);
    AtomId side = literal(u,arena,cells,args[2],&s);
    if (!x) x = term_universe_get_atom(u,a);
    if (!y) y = term_universe_get_atom(u,b);
    if (!s) s = term_universe_get_atom(u,side);
    long long depth = integer(args[3]);
    if (depth < 0 || depth > 256 || !x || !y || !s) abort();
    for (long long i = 0; i < depth; ++i) {
        AtomId l[] = {a,side}, r[] = {b,side};
        a = a != CETTA_ATOM_ID_NONE && side != CETTA_ATOM_ID_NONE ? tu_expr_from_ids(u,l,2) : CETTA_ATOM_ID_NONE;
        b = b != CETTA_ATOM_ID_NONE && side != CETTA_ATOM_ID_NONE ? tu_expr_from_ids(u,r,2) : CETTA_ATOM_ID_NONE;
        Atom *lx[] = {x,s}, *ry[] = {y,s};
        x = atom_expr(arena,lx,2); y = atom_expr(arena,ry,2);
    }
    for (unsigned j=0; j<3; ++j) {
        compat = j == 1;
        const CettaTermEquality *eq = j == 2 ? &cetta_term_equality_petta : &cetta_term_equality_he;
        uint64_t ka,kb,kx,ky;
        if (!eq->key_atom(x,&kx) || !eq->key_atom(y,&ky)) abort();
        bool represented = a != CETTA_ATOM_ID_NONE && b != CETTA_ATOM_ID_NONE;
        if (represented && (!eq->key(u,a,&ka) || !eq->key(u,b,&kb) || ka != kx || kb != ky)) abort();
        printf("%u %d %d %d %d %d\n",j,eq->equal_atoms(x,y),represented ? eq->equal(u,a,b) : -1,
               represented ? (int)(a==b) : -1,represented ? eq->identity(u,a) : -1,kx==ky);
    }
}

/* Every wrapper shares its child twice. The exact-ID path count is not
 * the oracle for a dialect: count the logical variable occurrences at
 * the two base ports, then double that count at each additional level. */
static void path_case(TermUniverse *u, unsigned depth) {
    AtomId head = tu_intern_symbol(u,symbol_intern_cstr(g_symbols,"ports"));
    VarId id = var_id_from_base(42u);
    AtomId x = tu_intern_var(u,symbol_intern_cstr(g_symbols,"x"),id);
    AtomId named = tu_intern_named_var(u,head,id);
    AtomId base[] = {head,x,named};
    AtomId root = tu_expr_from_ids(u,base,3);
    if (depth > 60 || root == CETTA_ATOM_ID_NONE || x == named) abort();
    for (unsigned i=0; i<depth; ++i) {
        AtomId pair[] = {head,root,root};
        root = tu_expr_from_ids(u,pair,3);
        if (root == CETTA_ATOM_ID_NONE) abort();
    }
    const CettaTermEquality *modes[] = {&cetta_term_equality_he,&cetta_term_equality_petta,&cetta_term_equality_tcalc};
    CettaPartPathCount raw;
    if (!cetta_part_path_count(u,root,x,&raw) || raw.overflow) abort();
    printf("%" PRIu64,raw.paths);
    for (unsigned i=0; i<3; ++i) {
        CettaPartPathCount actual;
        if (!cetta_part_path_count_equal(u,modes[i],root,x,&actual) || actual.overflow) abort();
        printf(" %" PRIu64,actual.paths);
    }
    putchar('\n');
}

int main(int argc, char **argv) {
    SymbolTable symbols;
    VarInternTable vars;
    Arena arena;
    TermUniverse u;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    var_intern_init(&vars);
    g_var_intern = &vars;
    arena_init(&arena);
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &arena);
    int bad = 0;
    if (argc == 3 && !strcmp(argv[1],"--paths")) {
        long long d=integer(argv[2]); if (d < 0 || d > 60) abort();
        path_case(&u,(unsigned)d); goto finished;
    }
    if (argc == 7) { vector(&u,&arena,argv+1); goto finished; }
    if (argc != 1) abort();
    SymbolId spelling = symbol_intern_cstr(&symbols,"x");
    AtomId h = tu_intern_symbol(&u, symbol_intern_cstr(&symbols,"pair"));
    AtomId k1 = tu_intern_symbol(&u, symbol_intern_cstr(&symbols,"left"));
    AtomId k2 = tu_intern_symbol(&u, symbol_intern_cstr(&symbols,"right"));
    VarId v = var_id_from_base(42), w = var_id_from_base(43);
    AtomId plain = tu_intern_var(&u, spelling, v);
    AtomId otherSpelling = tu_intern_var(&u, symbol_intern_cstr(&symbols,"y"), v);
    AtomId named = tu_intern_named_var(&u,k1,v), alt = tu_intern_named_var(&u,k2,v);
    AtomId other = tu_intern_named_var(&u,k1,w);
    if (plain == CETTA_ATOM_ID_NONE || named == CETTA_ATOM_ID_NONE || alt == CETTA_ATOM_ID_NONE ||
        other == CETTA_ATOM_ID_NONE || otherSpelling == CETTA_ATOM_ID_NONE) abort();
    const CettaTermEquality *dialects[] = {&cetta_term_equality_he,&cetta_term_equality_petta};
    for (unsigned i = 0; i < 2; ++i) {
        const CettaTermEquality *eq = dialects[i];
        bad += compare(&u,"plain/same-identity-different-spelling",eq,plain,otherSpelling);
        bad += compare(&u,"plain/named",eq,plain,named);
        bad += compare(&u,"named/other-key",eq,named,alt);
        bad += compare(&u,"named/other-identity",eq,named,other);
        AtomId l[] = {h,plain,plain}, r[] = {h,plain,named};
        bad += compare(&u,"nested/shared",eq,tu_expr_from_ids(&u,l,3),tu_expr_from_ids(&u,r,3));
    }
finished:
    term_universe_free(&u); arena_free(&arena); var_intern_free(&vars); symbol_table_free(&symbols);
    return bad ? 1 : 0;
}
