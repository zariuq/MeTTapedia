/* Conformance client: compare actual occurrences in two CeTTa bag spaces.
 * The test input is one parsed term so a variable can occur in several
 * roots and in a caller interface. No freshening per stored atom. */
#define _POSIX_C_SOURCE 200809L
#include "space.h"
#include "parser.h"
#include "match.h"
#include "symbol.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { VarId from, to; } Pair;
typedef struct {
    TermUniverse *u;
    Pair *pairs;
    size_t n, cap;
    AtomId fixed;
} Matcher;

static void require(bool ok, const char *why) {
    if (!ok) { fprintf(stderr,"open-bag client: %s\n",why); exit(2); }
}

static void *alloc_array(size_t n,size_t size) {
    require(!n || size <= SIZE_MAX/n,"size overflow");
    void *p=calloc(n ? n : 1,size);
    require(p!=NULL,"out of memory");
    return p;
}

static bool rigid(const Matcher *m,VarId v) {
    for (CettaIndex i=0;i<tu_arity(m->u,m->fixed);i++) {
        AtomId id=tu_child(m->u,m->fixed,i);
        require(tu_kind(m->u,id)==ATOM_VAR,"invalid protected name");
        if (var_id_eq(tu_var_id(m->u,id),v)) return true;
    }
    return false;
}

/* This maps bijectively on the observed names, not on their spellings. */
static bool pair(Matcher *m,VarId a,VarId b) {
    if (rigid(m,a) || rigid(m,b)) return var_id_eq(a,b);
    for (size_t i=0;i<m->n;i++) {
        if (var_id_eq(m->pairs[i].from,a)) return var_id_eq(m->pairs[i].to,b);
        if (var_id_eq(m->pairs[i].to,b)) return false;
    }
    if (m->n==m->cap) {
        size_t next=m->cap ? 2*m->cap : 4;
        require(next>m->cap && next<=SIZE_MAX/sizeof(Pair),"name count overflow");
        Pair *p=realloc(m->pairs,next*sizeof(Pair)); require(p!=NULL,"out of memory");
        m->pairs=p; m->cap=next;
    }
    m->pairs[m->n++]=(Pair){a,b};
    return true;
}

static void admitted(const TermUniverse *u,AtomId id) {
    require(id!=CETTA_ATOM_ID_NONE && tu_hdr(u,id),"non-structural atom");
    switch (tu_kind(u,id)) {
    case ATOM_VAR: case ATOM_SYMBOL: return;
    case ATOM_GROUNDED:
        require(tu_ground_kind(u,id)==GV_INT || tu_ground_kind(u,id)==GV_STRING,
                "only integer and string literal grounded atoms in this comparison");
        return;
    case ATOM_EXPR: {
        CettaCount n=tu_arity(u,id);
        require(n && tu_kind(u,tu_child(u,id,0))==ATOM_SYMBOL,"not a fixed constructor");
        for (CettaIndex i=1;i<n;i++) admitted(u,tu_child(u,id,i));
        return;
    }
    }
    require(false,"unknown atom kind");
}

static bool align_term(Matcher *m,AtomId a,AtomId b) {
    AtomKind kind=tu_kind(m->u,a);
    if (kind!=tu_kind(m->u,b)) return false;
    if (kind==ATOM_VAR) return pair(m,tu_var_id(m->u,a),tu_var_id(m->u,b));
    if (kind!=ATOM_EXPR) return a==b;
    CettaCount n=tu_arity(m->u,a);
    if (n!=tu_arity(m->u,b) || tu_child(m->u,a,0)!=tu_child(m->u,b,0)) return false;
    /* Even an identical open ID must contribute its variable constraints. */
    for (CettaIndex i=1;i<n;i++)
        if (!align_term(m,tu_child(m->u,a,i),tu_child(m->u,b,i))) return false;
    return true;
}

static bool match_rest(Matcher *m,const Space *a,const Space *b,bool *used,CettaCount n,CettaIndex i) {
    if (i==n) return true;
    AtomId left=space_get_atom_id_at64(a,i);
    for (CettaIndex j=0;j<n;j++) {
        if (used[j]) continue;
        size_t keep=m->n;
        if (align_term(m,left,space_get_atom_id_at64(b,j))) {
            used[j]=true;
            if (match_rest(m,a,b,used,n,i+1)) return true;
            used[j]=false;
        }
        m->n=keep;
    }
    return false;
}

static bool same(TermUniverse *u,AtomId fixed,const Space *a,const Space *b,
                 const Space *args,const Space *other_args) {
    CettaCount n=space_length64(a);
    if (n!=space_length64(b)) return false;
    require(n<=SIZE_MAX/sizeof(bool),"too many occurrences");
    Matcher m={.u=u,.fixed=fixed};
    bool *used=alloc_array((size_t)n,sizeof(*used));
    bool ok=space_length64(args)==space_length64(other_args);
    for (CettaIndex i=0;ok && i<space_length64(args);i++)
        ok=align_term(&m,space_get_atom_id_at64(args,i),space_get_atom_id_at64(other_args,i));
    if (ok) ok=match_rest(&m,a,b,used,n,0);
    free(used); free(m.pairs); return ok;
}

static AtomId arg(TermUniverse *u,AtomId id,CettaIndex i) {
    require(tu_kind(u,id)==ATOM_EXPR && i<tu_arity(u,id),"missing argument");
    return tu_child(u,id,i);
}

static void append(Space *s,AtomId id) {
    require(space_add_atom_ids_batch(s,&id,1),"store refused an occurrence");
}

static void fill(Space *s,TermUniverse *u,AtomId group) {
    require(tu_kind(u,group)==ATOM_EXPR,"expected an occurrence family");
    for (CettaIndex i=0;i<tu_arity(u,group);i++) {
        AtomId id=arg(u,group,i); admitted(u,id); append(s,id);
    }
}

static bool equations(TermUniverse *u,Arena *scratch,Bindings *env,AtomId group) {
    require(tu_kind(u,group)==ATOM_EXPR,"expected an equation family");
    for (CettaIndex i=0;i<tu_arity(u,group);i++) {
        AtomId eq=arg(u,group,i);
        require(tu_arity(u,eq)==2,"malformed equation");
        AtomId a=arg(u,eq,0),b=arg(u,eq,1); admitted(u,a); admitted(u,b);
        if (!match_atoms(term_universe_get_atom(u,a),term_universe_get_atom(u,b),env,scratch)) return false;
    }
    return true;
}

static void reify(const Space *source,Space *out,TermUniverse *u,Arena *scratch,Bindings *env) {
    for (CettaIndex i=0;i<space_length64(source);i++) {
        Atom *observed=bindings_apply(env,scratch,space_get_at64(source,i));
        require(observed!=NULL,"no readback");
        AtomId id=term_universe_store_atom_id(u,NULL,observed); admitted(u,id); append(out,id);
    }
}

static bool symbol(TermUniverse *u,AtomId id,const char *name) {
    return tu_kind(u,id)==ATOM_SYMBOL && tu_sym(u,id)==symbol_intern_cstr(g_symbols,name);
}

static bool expected(TermUniverse *u,AtomId fixed,bool ok,const Space *actual,const Space *args,AtomId want) {
    if (symbol(u,want,"refused")) return !ok;
    require(tu_kind(u,want)==ATOM_EXPR && tu_arity(u,want)==2,"expected roots and caller results");
    Space gold,ports; space_init_with_universe(&gold,u); space_init_with_universe(&ports,u);
    fill(&gold,u,arg(u,want,0)); fill(&ports,u,arg(u,want,1));
    bool yes=ok && same(u,fixed,actual,&gold,args,&ports);
    space_free(&ports); space_free(&gold); return yes;
}

static void trial(const char *text) {
    Arena persistent,scratch; arena_init(&persistent); arena_init(&scratch);
    TermUniverse u; term_universe_init(&u); term_universe_set_persistent_arena(&u,&persistent);
    size_t pos=0; AtomId src=parse_sexpr_to_id(&u,text,&pos);
    while (text[pos]==' '|| text[pos]=='\n'||text[pos]=='\t'||text[pos]=='\r') ++pos;
    require(src!=CETTA_ATOM_ID_NONE && !text[pos],"invalid source");
    AtomId op=arg(&u,src,0),fixed=arg(&u,src,1),baseAtoms=arg(&u,src,2);
    require(tu_kind(&u,fixed)==ATOM_EXPR,"not a protected interface");
    for (CettaIndex i=0;i<tu_arity(&u,fixed);i++)
        require(tu_kind(&u,arg(&u,fixed,i))==ATOM_VAR,"protected interface is not names");
    Space base; space_init_with_universe(&base,&u);
    fill(&base,&u,baseAtoms);
    if (symbol(&u,op,"compare")) {
        require(tu_arity(&u,src)==6,"compare arity");
        Space right,ports,other; space_init_with_universe(&right,&u);
        space_init_with_universe(&ports,&u); space_init_with_universe(&other,&u);
        fill(&right,&u,arg(&u,src,3));
        fill(&ports,&u,arg(&u,src,4)); fill(&other,&u,arg(&u,src,5));
        puts(same(&u,fixed,&base,&right,&ports,&other) ? "same" : "different");
        space_free(&other); space_free(&ports);
        space_free(&right);
    } else {
        require(symbol(&u,op,"branch") && tu_arity(&u,src)==10,"branch arity");
        /* branch fixed seeds entry-tells left-tells right-tells
           caller-terms expected-entry expected-left expected-right. */
        Bindings entry; bindings_init(&entry);
        require(equations(&u,&scratch,&entry,arg(&u,src,3)),"inconsistent entry");
        Space outputs[2],results[2],ports; bool accepted[2];
        space_init_with_universe(&ports,&u); fill(&ports,&u,arg(&u,src,6));
        for (unsigned i=0;i<2;i++) {
            space_init_with_universe(&outputs[i],&u);
            space_init_with_universe(&results[i],&u);
            Bindings fork; bindings_init(&fork);
            require(bindings_clone(&fork,&entry),"failed to fork bindings");
            accepted[i]=equations(&u,&scratch,&fork,arg(&u,src,4+i));
            if (accepted[i]) {
                reify(&base,&outputs[i],&u,&scratch,&fork);
                reify(&ports,&results[i],&u,&scratch,&fork);
            }
            bindings_free(&fork);
        }
        Space unedited,initial; space_init_with_universe(&unedited,&u); space_init_with_universe(&initial,&u);
        reify(&base,&unedited,&u,&scratch,&entry);
        reify(&ports,&initial,&u,&scratch,&entry);
        require(expected(&u,fixed,true,&unedited,&initial,arg(&u,src,7)),"entry environment changed or readback wrong");
        for (unsigned i=0;i<2;i++)
            require(expected(&u,fixed,accepted[i],&outputs[i],&results[i],arg(&u,src,8+i)),"branch verdict or readback wrong");
        for (CettaIndex i=0;i<space_length64(&base);i++)
            require(space_get_atom_id_at64(&base,i)==arg(&u,baseAtoms,i),"source was mutated");
        require(space_length64(&base)==tu_arity(&u,baseAtoms),"source occurrence count changed");
        puts("branches match");
        space_free(&initial); space_free(&ports); space_free(&results[1]); space_free(&results[0]);
        space_free(&unedited); space_free(&outputs[1]); space_free(&outputs[0]); bindings_free(&entry);
    }
    space_free(&base); term_universe_free(&u); arena_free(&scratch); arena_free(&persistent);
}

int main(void) {
    SymbolTable symbols; symbol_table_init(&symbols); symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols=&symbols; g_hashcons=NULL; g_var_intern=NULL;
    char *line=NULL; size_t cap=0;
    while (getline(&line,&cap,stdin)>=0) trial(line);
    bool ok=!ferror(stdin); free(line); g_symbols=NULL; symbol_table_free(&symbols); return ok?0:1;
}
