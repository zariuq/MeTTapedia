/* A test-only link wrapper for a full CeTTa CLI. Refuse one real growth of
 * the projected space's occurrence array, only during hosted tcalc. Every
 * other allocation and all search, rule, and publication code run normally. */
#include "space.h"
#include "native_memory.h"
#include "native/tcalc/tcalc_space.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

int __real_cetta_tcalc_space_run_file(const char *,const char *,const char *,const char *,SpaceEngine);
void __real_space_add_atom_id(Space *, AtomId);
bool __real_space_add_atom_ids_batch(Space *,const AtomId *,CettaCount);
#ifdef PROBE_CHECKED_SINGLE
bool __real_space_try_add_atom_id(Space *, AtomId);
#endif
void *__real_realloc(void *,size_t);

static _Thread_local Space *during;
static _Thread_local bool exploring;
static _Thread_local uint64_t growths, fail_at, failures, additions;
static _Thread_local CettaNativeMemory *budget;

void *__wrap_realloc(void *ptr,size_t bytes) {
    Space *s=during;
    if (s && s->native.start==0 && s->native.len==s->native.cap && ptr==s->native.atom_ids) {
        uint64_t cap=s->native.cap ? 2*s->native.cap : 64;
        if (bytes==cap*(s->native.atom_id_width_bits/8u) && ++growths==fail_at) {
            ++failures; errno=ENOMEM; return NULL;
        }
    }
    return __real_realloc(ptr,bytes);
}

static void begin_add(Space *s,CettaNativeMemoryScope *scope) {
    if (during) abort();
    ++additions;
    cetta_native_memory_enter(scope,budget);
    during=s;
}
static void end_add(CettaNativeMemoryScope *scope) {
    during=NULL; cetta_native_memory_leave(scope);
}

void __wrap_space_add_atom_id(Space *s,AtomId id) {
    if (!exploring) {__real_space_add_atom_id(s,id);return;}
    CettaNativeMemoryScope scope; begin_add(s,&scope);
    __real_space_add_atom_id(s,id); end_add(&scope);
}
bool __wrap_space_add_atom_ids_batch(Space *s,const AtomId *ids,CettaCount n) {
    if (!exploring) return __real_space_add_atom_ids_batch(s,ids,n);
    CettaNativeMemoryScope scope; begin_add(s,&scope);
    bool ok=__real_space_add_atom_ids_batch(s,ids,n); end_add(&scope); return ok;
}
#ifdef PROBE_CHECKED_SINGLE
bool __wrap_space_try_add_atom_id(Space *s,AtomId id) {
    if (!exploring) return __real_space_try_add_atom_id(s,id);
    CettaNativeMemoryScope scope; begin_add(s,&scope);
    bool ok=__real_space_try_add_atom_id(s,id); end_add(&scope); return ok;
}
#endif

int __wrap_cetta_tcalc_space_run_file(const char *p,const char *profile,const char *version,
                                      const char *syntax,SpaceEngine engine) {
    const char *s=getenv("PROJECTION_FAIL_GROWTH");
    if (!s) return __real_cetta_tcalc_space_run_file(p,profile,version,syntax,engine);
    char *end=NULL;
    fail_at=strtoull(s,&end,10);
    if (!*s || *end) abort();
    budget=cetta_native_memory_new(UINT64_MAX);
    if (!budget || exploring) abort();
    growths=failures=additions=0; exploring=true;
    int rc=__real_cetta_tcalc_space_run_file(p,profile,version,syntax,engine);
    exploring=false;
    fprintf(stderr,"projection-probe growths=%" PRIu64 " refusals=%" PRIu64 " add-calls=%" PRIu64 "\n",
            growths,failures,additions);
    cetta_native_memory_release(budget); budget=NULL;
    return rc;
}
