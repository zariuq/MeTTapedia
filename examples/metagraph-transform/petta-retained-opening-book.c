/* Active-only receipts for the original selected clause occurrences.
 * Neither allocator addresses nor equal syntax alone identify an occurrence. */
#include "petta-retained-opening-book.h"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>

enum {
    PEB_OWNERS = 256, PEB_CELLS = 1024, PEB_NODES = 192,
    PEB_DEPTH = 36, PEB_PROJECTION = 128, PEB_FIELDS = 5, PEB_WAYS = 4
};

typedef struct {
    uint64_t instance, revision, prefix, backing;
    bool alias;
} PeoEntry;

typedef enum { PEO_LEASE, PEO_PROJECTION_OWNER, PEO_UNPINNED } PeoOwnerKind;

typedef struct {
    uint64_t instance, revision, prefix;
    SymbolId head;
    unsigned forms;
} PeoCheckedWord;

typedef struct {
    const void *address;
    uint64_t generation;
    PeoOwnerKind kind;
    PeoEntry entry;
    PeoCheckedWord checked;
} PeoOwner;

typedef struct {
    uint64_t space, revision, prefix, base_prefix, base_dependencies, source_root;
    CettaIndex coordinate;
    AtomId atom;
    bool interned;
} PeoOccurrence;

typedef struct {
    PeoOccurrence occurrence;
    PeoAliasOrigin alias_origin;
    unsigned references, size;
    uint64_t word[];
} PeoFrozen;

typedef struct {
    uint64_t generation;
    size_t index;
    PeoFrozen *witness;
} PeoCell;

typedef struct {
    PeoOwner owners[PEB_OWNERS];
    PeoCell cells[PEB_CELLS];
    uint64_t latest_generation;
} PeoBook;

static pthread_mutex_t peo_lock = PTHREAD_MUTEX_INITIALIZER;
static PeoBook *peo_book;

static uint64_t peo_mix(uint64_t x) {
    x ^= x >> 30;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    return x ^ (x >> 31);
}

static PeoOwner *peo_owner(const void *key, PeoOwnerKind kind, bool create) {
    if (!key)
        return NULL;
    if (!peo_book && create)
        peo_book = calloc(1u, sizeof(*peo_book));
    if (!peo_book)
        return NULL;
    uint64_t hash = peo_mix((uint64_t)(uintptr_t)key ^ (uint64_t)kind);
    PeoOwner *bucket = &peo_book->owners[(hash % (PEB_OWNERS / PEB_WAYS)) * PEB_WAYS];
    PeoOwner *slot = NULL;
    for (unsigned i = 0u; i < PEB_WAYS; ++i) {
        if (bucket[i].address == key && bucket[i].kind == kind)
            return &bucket[i];
        if (!slot && !bucket[i].address)
            slot = &bucket[i];
    }
    if (!create || peo_book->latest_generation == UINT64_MAX)
        return NULL;
    if (!slot)
        slot = &bucket[(hash >> 32) % PEB_WAYS];
    *slot = (PeoOwner){.address = key, .generation = ++peo_book->latest_generation,
                       .kind = kind};
    return slot;
}

static PeoCell *peo_cell(uint64_t generation, size_t index, bool create) {
    uint64_t hash = peo_mix(generation) ^ peo_mix((uint64_t)index + 1u);
    PeoCell *bucket = &peo_book->cells[(hash % (PEB_CELLS / PEB_WAYS)) * PEB_WAYS];
    PeoCell *slot = NULL;
    for (unsigned i = 0u; i < PEB_WAYS; ++i) {
        if (bucket[i].generation == generation && bucket[i].index == index)
            return &bucket[i];
        if (!slot && !bucket[i].witness)
            slot = &bucket[i];
    }
    return !create ? NULL : slot ? slot : &bucket[(hash >> 32) % PEB_WAYS];
}

static PeoFrozen *peo_get(uint64_t generation, size_t index) {
    PeoCell *p = peo_cell(generation, index, false);
    return p ? p->witness : NULL;
}

static void peo_put(uint64_t generation, size_t index, PeoFrozen *witness) {
    ++witness->references;
    PeoCell *p = peo_cell(generation, index, true);
    if (p->witness && --p->witness->references == 0u)
        free(p->witness);
    *p = (PeoCell){generation, index, witness};
}

typedef struct {
    unsigned size;
    uint64_t data[PEB_FIELDS * PEB_NODES];
} PeoEncoding;

/* Encode the exact selected syntax, not the opened clause after freshening.
 * The two readback obligations differ: catalogue transport does not rename
 * the delivered syntax. All captured data are scalar. */
static PeoBookVerdict peo_encode_syntax(PeoEncoding *out, const Atom *a, unsigned depth) {
    if (!a)
        return PEO_BOOK_SHAPE;
    if (out->size == PEB_NODES || depth > PEB_DEPTH)
        return PEO_BOOK_LIMIT;
    uint64_t *at = out->data + PEB_FIELDS * out->size++;
    at[0] = a->kind;
    switch (a->kind) {
    case ATOM_SYMBOL:
        at[1] = a->sym_id;
        return PEO_BOOK_SAME;
    case ATOM_VAR:
        if (a->name_key && a->name_key->kind != ATOM_SYMBOL)
            return PEO_BOOK_SHAPE;
        at[1] = a->var_id.base;
        at[2] = a->var_id.epoch.word;
        at[3] = a->sym_id;
        at[4] = a->name_key ? a->name_key->sym_id : SYMBOL_ID_NONE;
        return PEO_BOOK_SAME;
    case ATOM_EXPR:
        at[1] = a->expr.len;
        for (CettaExprLen i = 0u; i < a->expr.len; ++i) {
            PeoBookVerdict status = peo_encode_syntax(out, a->expr.elems[i], depth + 1u);
            if (status != PEO_BOOK_SAME)
                return status;
        }
        return PEO_BOOK_SAME;
    default:
        return PEO_BOOK_SHAPE;
    }
}

static PeoOccurrence peo_occurrence(const PettaEquationCandidate *c) {
    const SpaceEquationOccurrenceId *id = &c->occurrence;
    return (PeoOccurrence){id->read.instance_id, id->read.revision,
        id->read.prefix_epoch, id->read.base_prefix_epoch, id->read.base_dependency_epoch,
        c->source_root, id->logical_index, id->equation_id, id->has_equation_id};
}

static bool peo_same_occurrence(PeoOccurrence a, PeoOccurrence b) {
    return a.space == b.space && a.revision == b.revision && a.prefix == b.prefix &&
        a.base_prefix == b.base_prefix && a.base_dependencies == b.base_dependencies &&
        a.source_root == b.source_root && a.coordinate == b.coordinate &&
        a.interned == b.interned && (!a.interned || a.atom == b.atom);
}

static void peo_book_entry(const void *source, PeoOwnerKind kind, SpaceReadToken captured,
                           bool alias) {
    if (!source || !captured.instance_id ||
        captured.base_dependency_epoch == UINT64_MAX)
        return;
    pthread_mutex_lock(&peo_lock);
    PeoOwner *owner = peo_owner(source, kind, true);
    if (owner && !owner->entry.instance)
        owner->entry = (PeoEntry){captured.instance_id, captured.revision, captured.prefix_epoch,
                                  captured.base_dependency_epoch, alias};
    pthread_mutex_unlock(&peo_lock);
}

void peo_book_linked_entry(const PettaCandidateSnapshotStorage *source, SpaceReadToken captured) {
    peo_book_entry(source, PEO_LEASE, captured, false);
}

static PeoBookEntryState peo_entry_state(const PeoOwner *key, SpaceReadToken live) {
    PeoEntry entry = key ? key->entry : (PeoEntry){0};
    if (!entry.instance)
        return PEO_ENTRY_UNMARKED;
    if (entry.instance != live.instance_id || entry.revision > live.revision ||
        live.base_dependency_epoch == UINT64_MAX)
        return PEO_ENTRY_WRONG;
    if (entry.revision < live.revision)
        return PEO_ENTRY_PAST;
    if (entry.prefix != live.prefix_epoch)
        return PEO_ENTRY_WRONG;
    return entry.backing == live.base_dependency_epoch ? PEO_ENTRY_CURRENT : PEO_ENTRY_PAST;
}

static void peo_attest(const void *source, PeoOwnerKind kind, size_t index,
                        const PettaEquationCandidate *live, PeoAliasOrigin physical) {
    if (!source)
        return;
    PeoEncoding syntax = {0};
    if (peo_encode_syntax(&syntax, live->equation, 0u) != PEO_BOOK_SAME)
        return;
    size_t bytes = sizeof(uint64_t) * PEB_FIELDS * syntax.size;
    PeoFrozen *witness = malloc(sizeof(*witness) + bytes);
    if (!witness)
        return;
    *witness = (PeoFrozen){.occurrence = peo_occurrence(live),
                           .alias_origin = physical, .size = syntax.size};
    memcpy(witness->word, syntax.data, bytes);
    pthread_mutex_lock(&peo_lock);
    PeoOwner *owner = peo_owner(source, kind, !physical.member);
    if (owner && (!physical.member || owner->entry.alias))
        peo_put(owner->generation, index, witness);
    else
        free(witness);
    pthread_mutex_unlock(&peo_lock);
}

void peo_book_attest(const PettaCandidateSnapshotStorage *source, size_t index,
                     const PettaEquationCandidate *live) {
    peo_attest(source, PEO_LEASE, index, live, (PeoAliasOrigin){0});
}

void peo_book_alias_entry(const PettaCandidateSnapshotLease *lease, SpaceReadToken captured) {
    if (lease->storage)
        peo_book_entry(lease->storage, PEO_LEASE, captured, true);
    else if (lease->owned_items)
        peo_book_entry(lease->owned_items, PEO_UNPINNED, captured, true);
}

bool peo_book_cached_alias(const PettaCandidateSnapshotLease *lease) {
    pthread_mutex_lock(&peo_lock);
    const PeoOwner *owner = peo_owner(lease->storage, PEO_LEASE, false);
    bool alias = owner && owner->entry.alias;
    pthread_mutex_unlock(&peo_lock);
    return alias;
}

/* A cached syntax-word check and a receipt for its historical origins
 * have different lifetimes. Refreshing the first cannot move the second. */
bool peo_book_word_checked(const PettaCandidateSnapshotLease *lease, SpaceReadToken read,
                            SymbolId head, unsigned forms) {
    pthread_mutex_lock(&peo_lock);
    const PeoOwner *owner = peo_owner(lease->storage, PEO_LEASE, false);
    PeoCheckedWord was = owner ? owner->checked : (PeoCheckedWord){0};
    pthread_mutex_unlock(&peo_lock);
    return was.instance && was.instance == read.instance_id && was.revision == read.revision &&
        was.prefix == read.prefix_epoch && was.head == head && was.forms == forms;
}

void peo_book_note_word(const PettaCandidateSnapshotLease *lease, SpaceReadToken read,
                       SymbolId head, unsigned forms) {
    pthread_mutex_lock(&peo_lock);
    PeoOwner *owner = peo_owner(lease->storage, PEO_LEASE, false);
    if (owner && owner->entry.alias)
        owner->checked = (PeoCheckedWord){read.instance_id, read.revision, read.prefix_epoch, head, forms};
    pthread_mutex_unlock(&peo_lock);
}

void peo_book_alias_attest(const PettaCandidateSnapshotLease *lease, size_t index,
    const PettaEquationCandidate *candidate, PeoAliasOrigin physical) {
    if (!physical.member)
        return;
    if (lease->storage)
        peo_attest(lease->storage, PEO_LEASE, index, candidate, physical);
    else if (lease->owned_items)
        peo_attest(lease->owned_items, PEO_UNPINNED, index, candidate, physical);
}

void peo_book_project(const PettaEquationProjection *projection,
                      const PettaCandidateSnapshotStorage *source,
                      const PettaEquationSelectionEntry *selection, size_t first, size_t count) {
    if (count > PEB_PROJECTION)
        return;
    pthread_mutex_lock(&peo_lock);
    const PeoOwner *issued = peo_owner(source, PEO_LEASE, false);
    if (issued) {
        uint64_t before = issued->generation;
        PeoEntry entry = issued->entry;
        PeoOwner *next = peo_owner(projection, PEO_PROJECTION_OWNER, true);
        /* Preserve the key even when the owner-table slots collide. Copy
         * only existing witnesses; a collision may lose future coverage. */
        if (next) {
            next->entry = entry;
            for (size_t i = 0u; i < count; ++i) {
                PeoFrozen *witness = peo_get(before, selection ? selection[i].index : first + i);
                if (witness)
                    peo_put(next->generation, i, witness);
            }
        }
    }
    pthread_mutex_unlock(&peo_lock);
}

static void peo_forget(const void *key, PeoOwnerKind kind) {
    pthread_mutex_lock(&peo_lock);
    PeoOwner *owner = peo_owner(key, kind, false);
    if (owner)
        *owner = (PeoOwner){0};
    /* No old generation can be found again. The bounded entry cache may
     * retain scalar syntax until it is overwritten by another check. */
    pthread_mutex_unlock(&peo_lock);
}

void peo_book_release_source(const PettaCandidateSnapshotStorage *source) {
    peo_forget(source, PEO_LEASE);
}

void peo_book_release_projection(const PettaEquationProjection *projection) {
    peo_forget(projection, PEO_PROJECTION_OWNER);
}

void peo_book_alias_forget(const PettaEquationCandidate *owned) {
    peo_forget(owned, PEO_UNPINNED);
}

void peo_book_alias_pin(const PettaEquationCandidate *owned, PettaCandidateSnapshotStorage *storage,
                        size_t length) {
    if (!owned || !storage)
        return;
    pthread_mutex_lock(&peo_lock);
    PeoOwner *from = peo_owner(owned, PEO_UNPINNED, false);
    if (from && from->entry.alias) {
        PeoEntry entry = from->entry;
        uint64_t generation = from->generation;
        *from = (PeoOwner){0};
        PeoOwner *to = peo_owner(storage, PEO_LEASE, true);
        if (to) {
            to->entry = entry;
            if (length <= PEB_PROJECTION)
                for (size_t i = 0u; i < length; ++i) {
                    PeoFrozen *witness = peo_get(generation, i);
                    if (witness)
                        peo_put(to->generation, i, witness);
                }
        }
    }
    pthread_mutex_unlock(&peo_lock);
}

void peo_book_promoted(const PettaEquationProjection *projection, size_t count) {
    if (!getenv("CETTA_PETTA_RETAINED_CHECK_EVENTS"))
        return;
    pthread_mutex_lock(&peo_lock);
    PeoOwner *owner = peo_owner(projection, PEO_PROJECTION_OWNER, false);
    size_t checked = 0u;
    if (owner)
        for (size_t i = 0u; i < count; ++i)
            checked += peo_get(owner->generation, i) != NULL;
    fprintf(stderr, "[retained-evidence] promoted %zu/%zu\n", checked, count);
    pthread_mutex_unlock(&peo_lock);
}

static PeoBookVerdict peo_check_locked(const PeoOwner *key, size_t index,
                                       const PettaEquationCandidate *retained) {
    PeoFrozen *witness = key ? peo_get(key->generation, index) : NULL;
    PeoBookVerdict result = PEO_BOOK_MISSING;
    if (witness) {
        if (!peo_same_occurrence(witness->occurrence, peo_occurrence(retained))) {
            result = PEO_BOOK_WRONG;
        } else {
            PeoEncoding actual = {0};
            result = peo_encode_syntax(&actual, retained->equation, 0u);
            if (result == PEO_BOOK_SAME && (actual.size != witness->size ||
                memcmp(witness->word, actual.data, sizeof(uint64_t) * PEB_FIELDS * actual.size)))
                result = PEO_BOOK_WRONG;
        }
    }
    return result;
}

PeoBookVerdict peo_book_check(const void *owner, bool projected, size_t index,
                              const PettaEquationCandidate *retained) {
    pthread_mutex_lock(&peo_lock);
    PeoBookVerdict result = peo_check_locked(
        peo_owner(owner, projected ? PEO_PROJECTION_OWNER : PEO_LEASE, false), index, retained);
    pthread_mutex_unlock(&peo_lock);
    return result;
}

PeoBookVerdict peo_book_check_linked(const void *owner, bool projected, size_t index,
    const PettaEquationCandidate *retained, SpaceReadToken live, PeoBookEntryState *state) {
    pthread_mutex_lock(&peo_lock);
    const PeoOwner *key = peo_owner(owner, projected ? PEO_PROJECTION_OWNER : PEO_LEASE, false);
    *state = peo_entry_state(key, live);
    /* A table collision can forget an owner but cannot pair the root
     * mark of an evicted generation with the slot of another one. */
    PeoBookVerdict result = *state == PEO_ENTRY_PAST ? peo_check_locked(key, index, retained)
        : *state == PEO_ENTRY_WRONG ? PEO_BOOK_WRONG : PEO_BOOK_MISSING;
    pthread_mutex_unlock(&peo_lock);
    return result;
}

bool peo_book_alias_check(const void *owner, bool projected, size_t index,
    const PettaEquationCandidate *candidate, SpaceReadToken live, PeoBookEntryState *when,
    PeoAliasOrigin *physical, PeoBookVerdict *result) {
    pthread_mutex_lock(&peo_lock);
    const PeoOwner *key = peo_owner(owner, projected ? PEO_PROJECTION_OWNER : PEO_LEASE, false);
    bool alias = key && key->entry.alias;
    if (alias) {
        *when = peo_entry_state(key, live);
        PeoFrozen *witness = peo_get(key->generation, index);
        *result = *when == PEO_ENTRY_WRONG ? PEO_BOOK_WRONG :
            witness && witness->alias_origin.member ? peo_check_locked(key, index, candidate) :
            PEO_BOOK_MISSING;
        if (*result == PEO_BOOK_SAME)
            *physical = witness->alias_origin;
    }
    pthread_mutex_unlock(&peo_lock);
    return alias;
}
