#include "src/space_match_scan.h"

#include <stdlib.h>
#include <string.h>

SpaceMatchCursorStatus __real_space_match_scan_open(
    SpaceMatchScan *, Space *, Arena *, Atom *, SpaceMatchScanOrder, Atom **);
bool __real_space_add_alpha_keys_batch(Space *, const AtomId *, CettaCount);

SpaceMatchCursorStatus __wrap_space_match_scan_open(
    SpaceMatchScan *scan, Space *space, Arena *arena, Atom *pattern,
    SpaceMatchScanOrder order, Atom **selector) {
    const char *fault = getenv("NATIVE_DELTA_TEST_FAULT");
    if (fault && strcmp(fault, "scan") == 0 && space_is_set(space))
        return SPACE_MATCH_CURSOR_DECLINED;
    return __real_space_match_scan_open(scan, space, arena, pattern, order, selector);
}

bool __wrap_space_add_alpha_keys_batch(Space *space, const AtomId *ids, CettaCount count) {
    const char *fault = getenv("NATIVE_DELTA_TEST_FAULT");
    if (!fault || strcmp(fault, "append") != 0 || count < 2 || !space_is_set(space))
        return __real_space_add_alpha_keys_batch(space, ids, count);
    AtomId *wrong = malloc(count * sizeof *wrong);
    if (!wrong) return false;
    memcpy(wrong, ids, count * sizeof *wrong);
    wrong[0] = ids[count - 1];
    wrong[count - 1] = ids[0];
    bool ok = __real_space_add_alpha_keys_batch(space, wrong, count);
    free(wrong);
    return ok;
}
