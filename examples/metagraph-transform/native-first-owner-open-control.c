/* A test-only refusal of the next activation after a known refutation.
 * The fixture puts two refutable occurrences consecutively. */
#include "he_first_match_handoff.h"

#include <stdio.h>
#include <stdlib.h>

static _Thread_local bool refuse_next;

void __real_cetta_tcalc_first_handoff_event(unsigned kind, uint32_t count);
bool __real_cetta_frame_identity_scope_try(CettaFrameIdentityScope *, CettaFrameIdentity *);

void __wrap_cetta_tcalc_first_handoff_event(unsigned kind, uint32_t count) {
    if (kind == CETTA_FIRST_OWNER_ALIAS_REFUTED && getenv("CETTA_TEST_FAIL_OWNED_OPEN"))
        refuse_next = true;
    __real_cetta_tcalc_first_handoff_event(kind, count);
}

bool __wrap_cetta_frame_identity_scope_try(CettaFrameIdentityScope *scope,
                                          CettaFrameIdentity *epoch) {
    if (refuse_next) {
        refuse_next = false;
        fputs("owner opening control: refused activation\n", stderr);
        return false;
    }
    return __real_cetta_frame_identity_scope_try(scope, epoch);
}
