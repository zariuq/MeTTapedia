/* Exact stored identity, independent of whether the native exact index admits that atom. */
#include "space.h"
#include "parser.h"
#include "symbol.h"
#include <stdio.h>
#include <stdlib.h>

static int compare(Space *s, AtomId id, bool expected, const char *point) {
    bool scan=space_contains_atom_id(s,id), probe=space_holds_atom_id_exact(s,id);
    if (scan!=expected || probe!=expected)
        fprintf(stderr,"%s: scan=%d exact=%d expected=%d\n",point,scan,probe,expected);
    return scan!=expected || probe!=expected;
}
int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols); symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols=&symbols; g_hashcons=NULL; g_var_intern=NULL;
    TermUniverse u; Arena a; arena_init(&a); term_universe_init(&u);
    term_universe_set_persistent_arena(&u,&a);
    Space s; space_init_with_universe(&s,&u);
    if (!space_match_backend_try_set(&s,SPACE_ENGINE_NATIVE)) return 2;
    size_t pos=0; AtomId root=parse_sexpr_to_id(&u,"((p a) (p $x) (p $y) $z)",&pos);
    if (root==CETTA_ATOM_ID_NONE || tu_arity(&u,root)!=4) return 2;
    AtomId g=tu_child(&u,root,0),x=tu_child(&u,root,1),y=tu_child(&u,root,2),z=tu_child(&u,root,3);
    if (x==y || !tu_has_vars(&u,x)) return 2;
    int bad=compare(&s,x,false,"before");
    space_add_atom_id(&s,g); space_add_atom_id(&s,x); space_add_atom_id(&s,x); space_add_atom_id(&s,z);
    if (space_length64(&s)!=4) return 2;
    bad+=compare(&s,g,true,"ground"); bad+=compare(&s,x,true,"open-expression");
    bad+=compare(&s,y,false,"same shape, different variable"); bad+=compare(&s,z,true,"bare unknown");
    if (!space_remove_atom_id(&s,x)) return 2;
    bad+=compare(&s,x,true,"one copy left");
    if (!space_remove_atom_id(&s,x)) return 2;
    bad+=compare(&s,x,false,"last copy gone");
    space_free(&s);
    space_init_with_universe(&s,&u);
    s.kind=SPACE_KIND_SET;
    if (!space_match_backend_try_set(&s,SPACE_ENGINE_NATIVE)) return 2;
    space_add_atom_id(&s,x); space_add_atom_id(&s,y); space_add_atom_id(&s,g);
    if (space_length64(&s)!=2) return 2;
    AtomId stored=space_get_atom_id_at64(&s,0);
    bad+=compare(&s,stored,true,"set: represented open atom");
    bad+=compare(&s,x,x==stored,"set: first source ID");
    bad+=compare(&s,y,y==stored,"set: variant source ID");
    bad+=compare(&s,g,true,"set: ground");
    if (!space_remove_atom_id(&s,stored)) return 2;
    bad+=compare(&s,stored,false,"set: removed");
    space_free(&s); term_universe_free(&u); arena_free(&a); g_symbols=NULL; symbol_table_free(&symbols);
    printf("12 checks, %d disagreements\n",bad);
    return bad!=0;
}
