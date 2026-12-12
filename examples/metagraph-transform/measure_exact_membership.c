/* Hot stored-ID membership only. Setup is outside the probes function. */
#include "space.h"
#include "symbol.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static __attribute__((noinline,noclone)) unsigned probes(Space *s,AtomId *ids) {
    unsigned yes=0;
    for (unsigned k=0;k<256;++k)
        for (unsigned i=0;i<256;++i) yes+=space_holds_atom_id_exact(s,ids[(i*17+k)&255]);
    return yes;
}
static __attribute__((noinline,noclone)) bool edits(Space *s,AtomId *ids,unsigned count) {
    for (unsigned i=0;i<count;++i) space_add_atom_id(s,ids[i]);
    if (space_length64(s)!=count+1) return false;
    for (unsigned i=0;i<count;i+=2)
        if (!space_remove_atom_id(s,ids[i])) return false;
    return space_length64(s)==1+count/2;
}
int main(int argc,char **argv) {
    bool write=argc==4 && !strcmp(argv[1],"edits") && (!strcmp(argv[2],"open") || !strcmp(argv[2],"closed"));
    if (!write && ((argc!=4 && argc!=5) || (argc==5 && strcmp(argv[4],"set")) ||
        (strcmp(argv[1],"hit") && strcmp(argv[1],"miss")) ||
        (strcmp(argv[2],"closed") && strcmp(argv[2],"mixed")) ||
        (strcmp(argv[3],"symbol") && strcmp(argv[3],"apply")))) return 2;
    bool hits=!strcmp(argv[1],"hit"),mixed=!strcmp(argv[2],"mixed"),app=!strcmp(argv[3],"apply");
    SymbolTable symbols; symbol_table_init(&symbols); symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols=&symbols; g_hashcons=NULL; g_var_intern=NULL;
    TermUniverse u; Arena a; arena_init(&a); term_universe_init(&u); term_universe_set_persistent_arena(&u,&a);
    Space s; space_init_with_universe(&s,&u);
    if (argc==5) s.kind=SPACE_KIND_SET;
    if (!space_match_backend_try_set(&s,SPACE_ENGINE_NATIVE)) return 2;
    AtomId offered[256],head=tu_intern_symbol(&u,symbol_intern_cstr(g_symbols,"member"));
    if (write) {
        unsigned n=(unsigned)strtoul(argv[3],NULL,10);
        if (!n || n>65536 || n%2) return 2;
        AtomId *ids=calloc(n,sizeof *ids); if (!ids) return 2;
        space_add_atom_id(&s,head);
        if (!space_holds_atom_id_exact(&s,head)) return 2;
        for (unsigned i=0;i<n;++i) {
            AtomId v=!strcmp(argv[2],"open") ? tu_intern_var(&u,symbol_intern_cstr(g_symbols,"x"),fresh_var_id()) : tu_intern_int(&u,i);
            AtomId pair[]={head,v}; ids[i]=tu_expr_from_ids(&u,pair,2);
        }
        bool ok=edits(&s,ids,n) && space_contains_atom_id(&s,ids[1]) && !space_contains_atom_id(&s,ids[0]);
        printf("live=%llu physical-postings=%zu table-capacity=%zu\n",
               (unsigned long long)space_length64(&s),s.native.exact_idx.used,s.native.exact_idx.mask+1);
        free(ids); space_free(&s); term_universe_free(&u); arena_free(&a); g_symbols=NULL; symbol_table_free(&symbols);
        return ok?0:1;
    }
    for (unsigned i=0;i<512;++i) {
        char label[32]; snprintf(label,sizeof label,"member-%u",i);
        AtomId id=tu_intern_symbol(&u,symbol_intern_cstr(g_symbols,label));
        if (app) { const AtomId pair[]={head,id}; id=tu_expr_from_ids(&u,pair,2); }
        if (i<256) space_add_atom_id(&s,id);
        if ((i<256)==hits) offered[i%256]=id;
    }
    if (mixed) space_add_atom_id(&s,tu_intern_var(&u,symbol_intern_cstr(g_symbols,"x"),fresh_var_id()));
    if (space_holds_atom_id_exact(&s,offered[0])!=hits) return 2;
    unsigned got=probes(&s,offered);
    printf("%u hits\n",got);
    space_free(&s); term_universe_free(&u); arena_free(&a); g_symbols=NULL; symbol_table_free(&symbols);
    return got!=(hits?65536u:0u);
}
