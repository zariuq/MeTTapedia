/* Private checker entry. A build may bind the provider directly, or
 * look for the ELF sibling checker. Guest atoms supply no path. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "petta-alias-origin.h"
#include "checked.h"
#include "eval.h"

#include <pthread.h>
#include <stdatomic.h>
#ifndef PEO_LINKED_ALIAS_PROVIDER
#include <dlfcn.h>
#include <limits.h>
#include <string.h>
#include <unistd.h>
#endif

static pthread_once_t alias_once = PTHREAD_ONCE_INIT;
static _Atomic(const PeoAliasApi *) alias_api;
typedef const PeoAliasApi *(*PeoResolve)(const PeoAliasHostApi *);

#if defined(PEO_LINKED_ALIAS_PROVIDER) && !defined(PEO_ALIAS_PROVIDER_UNAVAILABLE)
extern const PeoAliasApi *peo_alias_api_v4(const PeoAliasHostApi *);
#endif

static bool peo_petta_leaves(void) {
    return eval_current_language_id && eval_current_language_id() == CETTA_LANGUAGE_PETTA;
}

static void peo_alias_verdict(PeaPoint point, PeaVerdict result) {
    const CettaCheckPoint slot = point == PEA_ADMISSION ? CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_ADMISSION :
        point == PEA_CACHE_WORD ? CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_CACHE_WORD :
        CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_WORD;
    if (result == PEA_EXACT)
        cetta_check_agree(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING, slot);
    else if (result == PEA_WRONG)
        cetta_check_disagree(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING, slot);
    else
        cetta_check_uncovered(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING, slot,
            result == PEA_CAPACITY ? CETTA_CHECK_CAUSE_RESOURCE :
            result == PEA_CHANGED ? CETTA_CHECK_CAUSE_PETTA_ORIGIN_RETIRED :
            CETTA_CHECK_CAUSE_PETTA_ORDINARY_SHAPE);
}

static void peo_alias_load(void) {
#ifdef PEO_LINKED_ALIAS_PROVIDER
    /* No search path, dynamic discovery, or guessed executable name. */
#ifdef PEO_ALIAS_PROVIDER_UNAVAILABLE
    PeoResolve resolve = NULL;
#else
    PeoResolve resolve = peo_alias_api_v4;
#endif
#else
#ifdef PEO_ALIAS_FAULT_SIDECAR
    const char name[] = "fault-alias-origin.so";
#else
    const char name[] = "alias-origin.so";
#endif
    char path[PATH_MAX];
    ssize_t size = readlink("/proc/self/exe", path, sizeof(path) - 1u);
    if (size <= 0 || (size_t)size >= sizeof(path) - 1u)
        return;
    path[size] = '\0';
    char *slash = strrchr(path, '/');
    if (!slash || (size_t)(slash + 1 - path) > sizeof(path) - sizeof(name))
        return;
    memcpy(slash + 1, name, sizeof(name));
    void *handle = dlopen(path, RTLD_LOCAL | RTLD_NOW);
    if (!handle)
        return;
    void *symbol = dlsym(handle, "peo_alias_api_v4");
    PeoResolve resolve = NULL;
    _Static_assert(sizeof(resolve) == sizeof(symbol), "POSIX function pointer");
    memcpy(&resolve, &symbol, sizeof(resolve));
#endif
    static PeoAliasHostApi host;
    host = (PeoAliasHostApi){
        .version = PEO_ALIAS_ABI_VERSION, .size = sizeof(host),
        .equals = g_builtin_syms.equals, .directional = g_builtin_syms.equals_percent,
        .alias = g_builtin_syms.equals_e, .prefer_left = g_builtin_syms.equals_e_left,
        .prefer_right = g_builtin_syms.equals_e_right,
        .observe = space_guard_section_open_observe, .leave = cetta_guard_section_close,
        .stamp = space_read_token, .intact = space_read_token_matches_live_space,
        .length = space_length64, .imported = space_imported_length,
        .atom_at = space_get_at64,
        .same = atom_alpha_eq, .carried = atom_holds_petta_partial_evidence,
        .petta_leaves = peo_petta_leaves,
        .entry = peo_book_alias_entry, .attest = peo_book_alias_attest,
        .cached_alias = peo_book_cached_alias,
        .word_checked = peo_book_word_checked, .note_word = peo_book_note_word,
        .verdict = peo_alias_verdict,
    };
    const PeoAliasApi *api = resolve ? resolve(&host) : NULL;
    if (api && api->version == PEO_ALIAS_ABI_VERSION && api->size == sizeof(*api) &&
        api->route == CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING &&
        api->word == CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_WORD &&
        api->admission == CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_ADMISSION &&
        api->cache_word == CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_CACHE_WORD &&
        api->begin && api->cached && api->tracks && api->visit && api->finish && api->attach && api->dispose) {
        /* Keep the module live as long as any native call can have a mark. */
        atomic_store_explicit(&alias_api, api, memory_order_release);
    }
#ifndef PEO_LINKED_ALIAS_PROVIDER
    else {
        dlclose(handle);
    }
#endif
}

PeoAliasCapture *peo_alias_begin(Space *space, SpaceReadToken source, SymbolId head, unsigned forms,
                                 bool selected) {
    (void)pthread_once(&alias_once, peo_alias_load);
    const PeoAliasApi *api = atomic_load_explicit(&alias_api, memory_order_acquire);
    if (api)
        return api->begin(space, source, head, forms, selected);
    peo_alias_verdict(PEA_ADMISSION, PEA_CAPACITY);
    if (selected)
        peo_alias_verdict(PEA_WORD, PEA_CAPACITY);
    return NULL;
}

void peo_alias_cached(Space *space, SpaceReadToken source, SymbolId head, unsigned forms,
                      const PettaCandidateSnapshotLease *lease) {
    (void)pthread_once(&alias_once, peo_alias_load);
    const PeoAliasApi *api = atomic_load_explicit(&alias_api, memory_order_acquire);
    if (api)
        api->cached(space, source, head, forms, lease);
    else
        peo_alias_verdict(PEA_CACHE_WORD, PEA_CAPACITY);
}

bool peo_alias_tracks(const Space *space, SymbolId head) {
    const PeoAliasApi *api = atomic_load_explicit(&alias_api, memory_order_acquire);
    return api && api->tracks(space, head);
}

void peo_alias_visit(Space *space, SymbolId head, size_t rank, CettaIndex composed,
                     PeoAliasLanding landing) {
    const PeoAliasApi *api = atomic_load_explicit(&alias_api, memory_order_acquire);
    if (api)
        api->visit(space, head, rank, composed, landing);
}

void peo_alias_finish(PeoAliasCapture *entry, bool ok, Atom *const *equations, size_t length) {
    const PeoAliasApi *api = atomic_load_explicit(&alias_api, memory_order_acquire);
    if (api)
        api->finish(entry, ok, equations, length);
}

void peo_alias_attach(const PeoAliasCapture *entry, const PettaCandidateSnapshotLease *lease) {
    const PeoAliasApi *api = atomic_load_explicit(&alias_api, memory_order_acquire);
    if (api)
        api->attach(entry, lease);
}

void peo_alias_free(PeoAliasCapture *entry) {
    const PeoAliasApi *api = atomic_load_explicit(&alias_api, memory_order_acquire);
    if (api)
        api->dispose(entry);
}
