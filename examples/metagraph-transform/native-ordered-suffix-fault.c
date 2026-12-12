#include "src/space_path_index.h"
#include "native-delta-rounds-fault.c"

bool __real_space_publish_ordered_fresh(Space *, const AtomId *, CettaCount);
SpacePathWindowStatus __real_space_path_index_visit_scalar_window(
    Space *, SymbolId, CettaExprLen, CettaExprIndex, AtomId, CettaIndex,
    CettaIndex, bool, bool (*)(void *, CettaIndex), void *);

bool __wrap_space_publish_ordered_fresh(Space *space, const AtomId *ids, CettaCount count) {
    const char *fault = getenv("NATIVE_DELTA_TEST_FAULT");
    if (!fault || strcmp(fault, "append") != 0 || count < 2 || !space_is_set(space))
        return __real_space_publish_ordered_fresh(space, ids, count);
    AtomId *renumbered = malloc(count * sizeof *renumbered);
    if (!renumbered)
        return false;
    memcpy(renumbered, ids, count * sizeof *renumbered);
    renumbered[0] = ids[count - 1];
    renumbered[count - 1] = ids[0];
    bool ok = __real_space_publish_ordered_fresh(space, renumbered, count);
    free(renumbered);
    return ok;
}

SpacePathWindowStatus __wrap_space_path_index_visit_scalar_window(
    Space *space, SymbolId head, CettaExprLen len, CettaExprIndex column,
    AtomId scalar, CettaIndex lo, CettaIndex hi, bool build,
    bool (*visit)(void *, CettaIndex), void *context) {
    const char *fault = getenv("NATIVE_DELTA_TEST_FAULT");
    if (fault && strcmp(fault, "window") == 0 && space_is_set(space))
        return visit(context, hi) ? SPACE_PATH_WINDOW_COMPLETE : SPACE_PATH_WINDOW_STOPPED;
    return __real_space_path_index_visit_scalar_window(space, head, len, column,
        scalar, lo, hi, build, visit, context);
}
