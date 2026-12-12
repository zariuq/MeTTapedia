#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Link only into the instrumentation image. These count transitions
 * reported by the host rather than infer a route from its equal answers. */
void cetta_tcalc_resident_fact_event(unsigned tag, uint32_t count) {
    fprintf(stderr, "resident-fact %u %" PRIu32 "\n", tag, count);
}

bool cetta_tcalc_resident_fact_reuse_control(void);

__attribute__((constructor))
static void reused_slot_if_requested(void) {
    if (getenv("CETTA_TCALC_RESIDENT_REUSE_CONTROL") &&
        !cetta_tcalc_resident_fact_reuse_control())
        abort();
}
