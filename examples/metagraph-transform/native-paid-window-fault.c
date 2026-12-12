#include "src/space_path_index.h"
#include "src/space.h"

#include <stdlib.h>
#include <string.h>

SpacePathWindowStatus __real_space_path_index_visit_window(
    Space *, SymbolId, CettaExprLen, const CettaSpaceWindowKey *, size_t,
    CettaIndex, CettaIndex, bool, bool (*)(void *, CettaIndex), void *);

SpacePathWindowStatus __wrap_space_path_index_visit_window(
    Space *space, SymbolId head, CettaExprLen length,
    const CettaSpaceWindowKey *keys, size_t count,
    CettaIndex lo, CettaIndex hi, bool buy_scalar,
    bool (*visit)(void *, CettaIndex), void *context) {
    const char *fault = getenv("NATIVE_DELTA_TEST_FAULT");
    if (fault && space->kind == SPACE_KIND_QUEUE &&
        (strcmp(fault, "window") == 0 || strcmp(fault, "planned-window") == 0))
        return visit(context, hi) ? SPACE_PATH_WINDOW_COMPLETE : SPACE_PATH_WINDOW_STOPPED;
    return __real_space_path_index_visit_window(space, head, length, keys, count,
        lo, hi, buy_scalar, visit, context);
}
