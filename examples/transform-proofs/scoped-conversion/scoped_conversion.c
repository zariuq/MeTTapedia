/* A bounded Transform experiment. Constructor patterns declare two rewrites
   under a binder. A separate producer joins two independently derived steps. */
#include "tcalc.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr,"failed at line %d: %s\n", __LINE__, #test); exit(1); } } while (0)
enum { SYNTAX = 1, EVIDENCE = 2, RESULTS = 3 };
enum { LAM, VAR, F, G, SEED, STEP, CONV, VIA, AT_F, AT_G, SYMBOLS };
static const char *names[] = {"lam","var","f","g","seed","step","conv","via","body-f","body-g"};
static int con[SYMBOLS];
static int constructor(int sort, int n, Binder *signature) {
    int c = tc_con(sort,0,n,signature); CHECK(c >= 0); return c;
}
static Term apply(int c, Term *xs) {
    Term t = tc_app(con[c],xs); CHECK(t); return t;
}
#define APP(c,...) apply((c),(Term[]){__VA_ARGS__})
static int producer(uint8_t board, Term result, int n, const Pat *premises) {
    Rule rule = {.fresh = -1,.make = {result,board},.nkeep = n};
    for (int i=0;i<n;++i) rule.keep[i]=premises[i];
    int id=tc_rule(&rule); CHECK(id>=0); return id;
}
static void print_term(FILE *out, Term t) {
    uint8_t kind; uint32_t id; int arity; const Term *xs;
    tc_node(t,&kind,&id,&arity,&xs);
    if (kind==K_BV) {fprintf(out,"%u",id);return;}
    CHECK(kind==K_APP);
    int sym=0;
    while(sym<SYMBOLS && con[sym]!=(int)id) ++sym;
    CHECK(sym<SYMBOLS);
    fprintf(out,"[\"%s\"",names[sym]);
    for(int i=0;i<arity;++i) {fputc(',',out);print_term(out,xs[i]);}
    fputc(']',out);
}
static bool fields(Term t, int symbol, int arity, Term *out) {
    uint8_t kind; uint32_t head; int n; const Term *args;
    tc_node(t,&kind,&head,&n,&args);
    if (kind!=K_APP || head!=(uint32_t)con[symbol] || n!=arity) return false;
    for (int i=0;i<n;++i) out[i]=args[i];
    return true;
}

/* Reconstruct the run from the published term. Only the two input
   expressions are posted as data; the checked reduction facts are re-fired. */
static bool replay(Term receipt, const int drops[2], int join) {
    Term eq[3], via[3];
    if (!fields(receipt,CONV,3,eq) || !fields(eq[2],VIA,3,via)) return false;
    Occ steps[2];
    for (int i=0;i<2;++i) {
        int route;
        if (fields(via[i+1],AT_F,0,NULL)) route=drops[0];
        else if (fields(via[i+1],AT_G,0,NULL)) route=drops[1];
        else return false;
        Occ seed=tc_post(SYNTAX,APP(SEED,eq[i]));
        steps[i]=tc_fire(route,NULL,&seed,NULL);
        if (!steps[i] || tc_term(steps[i])!=APP(STEP,eq[i],via[0],via[i+1])) return false;
    }
    Occ result=tc_fire(join,NULL,steps,NULL);
    return result && tc_term(result)==receipt;
}
int main(int argc,char **argv) {
    CHECK(argc==2 && tc_init(1u<<14,1u<<10));
    int term=tc_sort(0), var=tc_sort(0), evidence=tc_sort(0), judgement=tc_sort(0);
    CHECK(term>0 && var>0 && evidence>0 && judgement>0);
    Binder t={term,0,0}, v={var,0,0}, e={evidence,0,0};
    Binder bound[]={{var,1,0},{term,0,1}};
    con[LAM]=constructor(term,2,bound); con[VAR]=constructor(term,1,&v);
    con[F]=constructor(term,1,&t); con[G]=constructor(term,1,&t);
    con[SEED]=constructor(judgement,1,&t);
    con[STEP]=constructor(judgement,3,(Binder[]){t,t,e});
    con[CONV]=constructor(judgement,3,(Binder[]){t,t,e});
    con[VIA]=constructor(evidence,3,(Binder[]){t,e,e});
    con[AT_F]=constructor(evidence,0,NULL); con[AT_G]=constructor(evidence,0,NULL);
    Term fp=apply(AT_F,NULL), gp=apply(AT_G,NULL);
    CHECK(tc_ctx(2,bound));
    Term x=tc_v(0), body=tc_v(1), opened=APP(LAM,x,body);
    int drops[2];
    for(int i=0;i<2;++i) {
        Term source=APP(LAM,x,APP(i==0?F:G,body));
        Pat seed={APP(SEED,source),SYNTAX};
        drops[i]=producer(EVIDENCE,APP(STEP,source,opened,i==0?fp:gp),1,&seed);
    }
    CHECK(tc_ctx(5,(Binder[]){t,t,t,e,e}));
    Term l=tc_v(0), r=tc_v(1), z=tc_v(2), p=tc_v(3), q=tc_v(4);
    Pat inputs[]={{APP(STEP,l,z,p),EVIDENCE},{APP(STEP,r,z,q),EVIDENCE}};
    int join=producer(RESULTS,APP(CONV,l,r,APP(VIA,z,p,q)),2,inputs);
    tc_protect(EVIDENCE); tc_protect(RESULTS);
    CHECK(tc_publishers(EVIDENCE,drops,2) && tc_publishers(RESULTS,&join,1));
    tc_seal();
    Term u=tc_bv(var,0), inner=APP(VAR,u), common=APP(LAM,u,inner);
    Term left=APP(LAM,u,APP(F,inner)),right=APP(LAM,u,APP(G,inner));
    Term other=APP(LAM,u,APP(G,APP(F,inner)));
    Occ inL=tc_post(SYNTAX,APP(SEED,left)), inR=tc_post(SYNTAX,APP(SEED,right));
    Occ inOther=tc_post(SYNTAX,APP(SEED,other));
    CHECK(inL && inR && inOther);
    Occ dl=tc_fire(drops[0],NULL,&inL,NULL),dr=tc_fire(drops[1],NULL,&inR,NULL);
    Occ different=tc_fire(drops[1],NULL,&inOther,NULL);
    CHECK(dl && dr && different);
    CHECK(!tc_fire(drops[1],NULL,&inL,NULL));
    CHECK(!tc_fire(join,NULL,(Occ[]){dl,different},NULL));
    Occ proof=tc_fire(join,NULL,(Occ[]){dl,dr},NULL);
    Term want=APP(CONV,left,right,APP(VIA,common,fp,gp));
    CHECK(proof && tc_term(proof)==want);
    CHECK(!tc_post(EVIDENCE,tc_term(dl)) && !tc_post(RESULTS,want));
    CHECK(replay(tc_term(proof),drops,join));
    CHECK(!replay(APP(CONV,left,right,APP(VIA,left,fp,gp)),drops,join));
    FILE *out=fopen(argv[1],"w"); CHECK(out);
    print_term(out,tc_term(proof)); fputc('\n',out); CHECK(!fclose(out));
    puts("sealed producer joined both body reductions; wrong rule, different common term and direct writes refused");
    return 0;
}
