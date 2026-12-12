/* White-box qualification companion for check_open_commit_payload.c.
 * The stored variables are read from one CeTTa space, not from a copy
 * initialized as a separate tcalc state. */
#include "space.h"
#include "match.h"
#include "parser.h"
#include "symbol.h"
#include "tcalc_core.h"
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    SymbolTable symbols;
    Arena persistent,temporary;
    TermUniverse u;
    Space source, branches[2];
    AtomId variables[2], originals[6], answers[2], minted[2];
    TcTerm imports[2], output_unknown;
    unsigned nested;
    size_t commits,vars,count;
} Resident;
TcTerm open_bag_test_image(void *,TcTerm);

static void need(bool yes) { if(!yes) { fputs("resident branch mismatch\n",stderr); exit(2); } }
static void put(Space *s,AtomId id) {
    need(id!=CETTA_ATOM_ID_NONE && space_add_atom_ids_batch(s,&id,1));
}
void *open_bag_resident_new(unsigned nested) {
    Resident *s=calloc(1,sizeof *s);need(s!=NULL);
    symbol_table_init(&s->symbols);symbol_table_init_builtins(&s->symbols,&g_builtin_syms);
    g_symbols=&s->symbols;g_var_intern=NULL;g_hashcons=NULL;
    arena_init(&s->persistent);arena_init(&s->temporary);
    term_universe_init(&s->u);term_universe_set_persistent_arena(&s->u,&s->persistent);
    space_init_with_universe(&s->source,&s->u);
    size_t pos=0;
    const char *input=nested?"(((gate) (option a) (option b) (cell $x) (mirror $x) (keep $y)) $x $y)":
        "(((gate) (option a) (option b) (cell $x) (mirror $x)) $x)";
    AtomId sample=parse_sexpr_to_id(&s->u,input,&pos);need(sample!=CETTA_ATOM_ID_NONE);
    AtomId roots=tu_child(&s->u,sample,0);s->nested=nested;s->count=nested?6:5;s->vars=nested?2:1;
    for(size_t i=0;i<s->vars;i++) {
        s->variables[i]=tu_child(&s->u,sample,i+1);need(tu_kind(&s->u,s->variables[i])==ATOM_VAR);
    }
    for(size_t i=0;i<s->count;i++) { s->originals[i]=tu_child(&s->u,roots,i);put(&s->source,s->originals[i]); }
    for(size_t i=0;i<2;i++) space_init_with_universe(&s->branches[i],&s->u);
    return s;
}
void open_bag_resident_begin(void *data) {
    Resident *s=data;
    for(size_t i=0;i<s->vars;i++) s->imports[i]=0;
    s->output_unknown=0;
}
bool open_bag_resident_reserve(void *data,TcDecideScope *scope) {
    Resident *s=data;
    for(size_t i=0;i<s->vars;i++) if(!(s->imports[i]=tc_decide_unknown(scope))) return false;
    return true;
}
static TcTerm import_term(Resident *s,TcDecideScope *scope,TcTerms *t,AtomId id,TcTerm *unknown) {
    switch(tu_kind(&s->u,id)) {
    case ATOM_SYMBOL: {
        SymbolId sym=tu_sym(&s->u,id);
        return tc_symbol(t,symbol_bytes(g_symbols,sym),symbol_len(g_symbols,sym));
    }
    case ATOM_VAR:
        for(size_t i=0;i<s->vars;i++) if(var_id_eq(tu_var_id(&s->u,id),tu_var_id(&s->u,s->variables[i]))) {
            if(!s->imports[i]) s->imports[i]=tc_decide_unknown(scope);
            if(!i) *unknown=s->imports[i];
            return s->imports[i];
        }
        need(false);return 0;
    case ATOM_EXPR: {
        size_t n=tu_arity(&s->u,id);
        TcTerm *children=calloc(n ? n : 1,sizeof *children);need(children!=NULL);
        for(size_t i=0;i<n;i++) { children[i]=import_term(s,scope,t,tu_child(&s->u,id,i),unknown);need(children[i]!=0); }
        TcTerm result=tc_expression(t,children,n);free(children);return result;
    }
    default: need(false); return 0;
    }
}
TcTerm open_bag_resident_import(void *data,TcDecideScope *scope,TcTerms *t,TcOccurrence i,TcTerm *unknown) {
    Resident *s=data; need(i<space_length64(&s->source));
    return import_term(s,scope,t,space_get_atom_id_at64(&s->source,i),unknown);
}
static Atom *native_term(Resident *s,TcTerms *t,TcTerm value) {
    if(tc_kind(t,value)==TC_UNKNOWN) {
        for(size_t i=0;i<s->vars;i++) if(value==s->imports[i])
            return term_universe_get_atom(&s->u,s->variables[i]);
        /* This fixture has exactly one fresh local repeated in a make. */
        if(!s->output_unknown) {
            Atom *fresh=atom_var_with_id(&s->temporary,"branch-local",fresh_var_id());
            s->minted[s->commits]=term_universe_store_atom_id(&s->u,NULL,fresh);
            need(s->minted[s->commits]!=CETTA_ATOM_ID_NONE);s->output_unknown=value;
        }
        need(s->output_unknown==value);
        return term_universe_get_atom(&s->u,s->minted[s->commits]);
    }
    if(tc_kind(t,value)==TC_SYMBOL) {
        size_t n=0; const char *b=tc_bytes(t,value,&n);
        need(n<=UINT32_MAX);
        return atom_symbol_id(&s->temporary,symbol_intern_bytes(g_symbols,(const uint8_t *)b,(uint32_t)n));
    }
    need(tc_kind(t,value)==TC_EXPRESSION);
    uint32_t n=tc_length(t,value);
    Atom **children=calloc(n?n:1,sizeof *children);need(children!=NULL);
    for(uint32_t i=0;i<n;i++) children[i]=native_term(s,t,tc_item(t,value,i));
    Atom *out=atom_expr(&s->temporary,children,n);free(children);return out;
}
static AtomId store(Resident *s,Atom *value) {
    need(value!=NULL);AtomId id=term_universe_store_atom_id(&s->u,NULL,value);need(id!=CETTA_ATOM_ID_NONE);return id;
}
void open_bag_resident_publish(void *data,void *live,TcTerms *t,TcOccurrence taken,TcTerm made) {
    Resident *s=data;need(s->commits<2 && taken==0);
    s->output_unknown=0;
    Space *out=&s->branches[s->commits];
    Bindings env;bindings_init(&env);
    for(size_t i=0;i<s->vars;i++) {
        need(s->imports[i]!=0);TcTerm image=open_bag_test_image(live,s->imports[i]);need(image!=0);
        if (image!=s->imports[i])
            need(bindings_add_var(&env,term_universe_get_atom(&s->u,s->variables[i]),native_term(s,t,image)));
    }
    put(out,store(s,native_term(s,t,made)));
    for(CettaIndex i=0;i<space_length64(&s->source);i++) if(i!=taken)
        put(out,store(s,bindings_apply(&env,&s->temporary,space_get_at64(&s->source,i))));
    s->answers[s->commits++]=store(s,bindings_apply(&env,&s->temporary,term_universe_get_atom(&s->u,s->variables[0])));
    bindings_free(&env);
}
void open_bag_resident_close(void *data) {
    Resident *s=data; need(s->commits==2 && space_length64(&s->source)==s->count);
    for(size_t i=0;i<s->count;i++) need(space_get_atom_id_at64(&s->source,i)==s->originals[i]);
    for(size_t i=0;i<2;i++) {
        if (s->nested) {
            Space *out=&s->branches[i];need(space_length64(out)==6);
            AtomId made=space_get_atom_id_at64(out,0),y=s->variables[1],fresh=s->minted[i];
            need(tu_arity(&s->u,made)==4 && tu_head_sym(&s->u,made)==symbol_intern_cstr(g_symbols,"new"));
            need(tu_child(&s->u,made,1)==y && tu_child(&s->u,made,2)==fresh && tu_child(&s->u,made,3)==fresh);
            need(tu_kind(&s->u,fresh)==ATOM_VAR && !var_id_eq(tu_var_id(&s->u,fresh),tu_var_id(&s->u,y)) &&
                !var_id_eq(tu_var_id(&s->u,fresh),tu_var_id(&s->u,s->variables[0])));
            for(size_t j=1;j<=2;j++) need(space_get_atom_id_at64(out,j)==s->originals[j]);
            AtomId box=s->answers[i];
            need(tu_arity(&s->u,box)==3 && tu_head_sym(&s->u,box)==symbol_intern_cstr(g_symbols,"box"));
            need(tu_child(&s->u,box,1)==tu_child(&s->u,s->originals[i+1],1) && tu_child(&s->u,box,2)==y);
            for(size_t j=3;j<=4;j++) {
                AtomId fact=space_get_atom_id_at64(out,j);
                need(tu_arity(&s->u,fact)==2 && tu_head_sym(&s->u,fact)==tu_head_sym(&s->u,s->originals[j]) &&
                    tu_child(&s->u,fact,1)==box);
            }
            need(space_get_atom_id_at64(out,5)==s->originals[5]);space_free(out);continue;
        }
        const char *gold=i?"((done) (option a) (option b) (cell b) (mirror b) b)":
                           "((done) (option a) (option b) (cell a) (mirror a) a)";
        size_t pos=0;AtomId expected=parse_sexpr_to_id(&s->u,gold,&pos); need(tu_arity(&s->u,expected)==6);
        need(space_length64(&s->branches[i])==5);
        for(size_t k=0;k<5;k++) need(space_get_atom_id_at64(&s->branches[i],k)==tu_child(&s->u,expected,k));
        need(s->answers[i]==tu_child(&s->u,expected,5));
        space_free(&s->branches[i]);
    }
    if(s->nested) {
        need(!var_id_eq(tu_var_id(&s->u,s->minted[0]),tu_var_id(&s->u,s->minted[1])));
        puts("resident open split: kept y shared in make, survivors and caller; fresh local shared within each make only");
    } else puts("resident split: selected cell, unselected mirror and caller read a/b; source unchanged");
    space_free(&s->source);term_universe_free(&s->u);
    arena_free(&s->temporary);arena_free(&s->persistent);g_symbols=NULL;symbol_table_free(&s->symbols);free(s);
}
