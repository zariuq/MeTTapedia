#include "native-ordered-suffix-fault.c"

SpacePathWindowStatus __real_space_path_index_visit_planned_window(
    Space *, SymbolId, CettaExprLen, const CettaSpaceWindowKey *, size_t,
    CettaIndex, CettaIndex, bool (*)(void *, CettaIndex), void *);

SpacePathWindowStatus __wrap_space_path_index_visit_planned_window(
    Space *space, SymbolId head, CettaExprLen len,
    const CettaSpaceWindowKey *keys, size_t count, CettaIndex lo,
    CettaIndex hi, bool (*visit)(void *, CettaIndex), void *context) {
    const char *fault = getenv("NATIVE_DELTA_TEST_FAULT");
    if (fault && strcmp(fault, "planned-window") == 0 && space_is_set(space))
        return visit(context, hi) ? SPACE_PATH_WINDOW_COMPLETE : SPACE_PATH_WINDOW_STOPPED;
    return __real_space_path_index_visit_planned_window(space, head, len, keys,
                                                        count, lo, hi, visit, context);
}
