/* Direct key validation. A normal closed hosted successor can avoid this
 * function entirely, so its CLI timing cannot price closed key validation. */
#include "tcalc_core.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    int open=!strcmp(argv[1],"mixed");
    if (!open && strcmp(argv[1],"closed")) return 2;
    enum {N=128,REPS=100};
    TcTerms *terms=tc_terms_new();
    if (!terms) return 1;
    TcTerm atoms[N];
    for (unsigned i=0;i<N;++i) atoms[i]=tc_integer(terms,i);
    if (open) {
        TcTerm shared=tc_unknown(terms,0), head=tc_symbol(terms,"g",1);
        for (unsigned k=0;k<16;++k) {
            TcTerm children[]={head,shared,shared};
            shared=tc_expression(terms,children,3);
        }
        atoms[N-1]=shared;
    }
    for (unsigned r=0;r<REPS;++r) {
        size_t n=0; unsigned counts[N]={0};
        TcTerm *key=tc_canonical_key(terms,atoms,N,TC_STORE_MULTISET,&n);
        if (!key || n!=N) return 1;
        for (size_t j=0;j<n;++j) {
            unsigned i=0;
            while (i<N && atoms[i]!=key[j]) ++i;
            if (i==N || ++counts[i]!=1) return 1;
        }
        free(key);
    }
    tc_terms_free(terms);
    puts("100 canonical bags of 128 distinct terms");
    return 0;
}
