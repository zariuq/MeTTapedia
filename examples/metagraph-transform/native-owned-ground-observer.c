/* Audit the actual terms at CLI retirement. This test observer is not
 * linked into the measured host. The optional mutation removes the
 * old-alias check while leaving the native interner and space intact. */
#include "tcalc_records.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static TcTerms *observed;
static size_t sealed;

TcTerms *__real_tc_terms_new_hosted(TcGroundIntern, void *);
bool __real_tc_program_attach_ground_owner(TcProgram *, TcGroundIntern, void *);
void __real_tc_terms_free(TcTerms *);

TcTerms *__wrap_tc_terms_new_hosted(TcGroundIntern intern, void *owner) {
    assert(!observed);
    observed = __real_tc_terms_new_hosted(intern, owner);
    sealed = 1u;
    return observed;
}

bool __wrap_tc_program_attach_ground_owner(TcProgram *p, TcGroundIntern intern, void *owner) {
    assert(!observed);
    if (!__real_tc_program_attach_ground_owner(p, intern, owner)) return false;
    observed = (TcTerms *)tc_program_terms(p);
    sealed = observed->ground_pinned;
    const char *fault = getenv("NATIVE_DELTA_TEST_FAULT");
    if (fault && strcmp(fault, "skip-parsed-alias") == 0)
        observed->ground_pinned = 1u;
    return true;
}

void __wrap_tc_terms_free(TcTerms *terms) {
    if (observed && terms == observed) {
        size_t ground = 0u, local = 0u, ground_indexed = 0u;
        for (size_t i = sealed; i < terms->nodes; ++i)
            if (terms->node[i].ground) ground++;
        for (size_t i = 0u; i < terms->slots; ++i) {
            TcTerm id = (TcTerm)terms->slot[i];
            if (!id) continue;
            assert(id < terms->nodes);
            if (!terms->node[id].ground) local++;
            else if (id >= sealed) ground_indexed++;
        }
        assert(!ground_indexed);
        fprintf(stderr, "ground-owner sealed=%zu new-ground=%zu private-nonground=%zu ground-index=%zu\n",
                sealed, ground, local, ground_indexed);
        observed = NULL;
    }
    __real_tc_terms_free(terms);
}
