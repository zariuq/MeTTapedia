#include "src/space.h"
#include "src/term_universe.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static Space *published;
static AtomId *prefix;
static CettaCount size;
static unsigned after;
static bool refused;

AtomId __real_tu_expr_from_ids(TermUniverse *, const AtomId *, CettaExprLen);
bool __real_space_publish_ordered_fresh(Space *, const AtomId *, CettaCount);
void __real_space_free(Space *);

static bool requested(void) {
    const char *fault = getenv("NATIVE_DELTA_TEST_FAULT");
    return fault && strcmp(fault, "child-projection") == 0;
}

AtomId __wrap_tu_expr_from_ids(TermUniverse *universe, const AtomId *kids, CettaExprLen n) {
    if (published && n == 2u && ++after == 3u) {
        refused = true;
        return CETTA_ATOM_ID_NONE;
    }
    return __real_tu_expr_from_ids(universe, kids, n);
}

bool __wrap_space_publish_ordered_fresh(Space *space, const AtomId *ids, CettaCount count) {
    assert(!refused);
    bool ok = __real_space_publish_ordered_fresh(space, ids, count);
    if (ok && requested() && !published) {
        assert(count && count <= SIZE_MAX / sizeof(*prefix));
        prefix = malloc((size_t)count * sizeof(*prefix));
        assert(prefix);
        memcpy(prefix, ids, (size_t)count * sizeof(*prefix));
        published = space;
        size = count;
    }
    return ok;
}

void __wrap_space_free(Space *space) {
    if (published && space == published) {
        assert(refused);
        assert(space_length64(space) == size);
        for (CettaIndex i = 0; i < size; ++i)
            assert(space_get_atom_id_at64(space, i) == prefix[i]);
        fputs("projection fault left the original suffix intact\n", stderr);
        free(prefix);
        prefix = NULL;
        published = NULL;
    }
    __real_space_free(space);
}
