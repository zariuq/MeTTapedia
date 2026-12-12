#ifndef PETTA_ALIAS_ORIGIN_H
#define PETTA_ALIAS_ORIGIN_H

#include "petta-retained-opening-book.h"

typedef struct PeoAliasCapture PeoAliasCapture;

/* A borrowed landing from the original reader, only valid in its read scope.
 * Local coordinates are relative to the owning space, not to the overlay. */
typedef struct {
    const Space *owner;
    CettaIndex local;
} PeoAliasLanding;

PeoAliasCapture *peo_alias_begin(Space *, SpaceReadToken, SymbolId, unsigned forms, bool selected);
void peo_alias_cached(Space *, SpaceReadToken, SymbolId, unsigned, const PettaCandidateSnapshotLease *);
bool peo_alias_tracks(const Space *, SymbolId);
Atom *peo_alias_located_view_at(const Space *, CettaIndex, PeoAliasLanding *);
void peo_alias_visit(Space *, SymbolId, size_t rank, CettaIndex composed, PeoAliasLanding);
void peo_alias_finish(PeoAliasCapture *, bool ok, Atom *const *equations, size_t length);
void peo_alias_attach(const PeoAliasCapture *, const PettaCandidateSnapshotLease *);
void peo_alias_free(PeoAliasCapture *);
static inline void peo_alias_dispose(PeoAliasCapture **capture) {
    if (*capture)
        peo_alias_free(*capture);
}

enum { PEO_ALIAS_ABI_VERSION = 4 };
typedef enum {
    PEA_EXACT, PEA_WRONG, PEA_SHAPE, PEA_CAPACITY, PEA_CHANGED,
} PeaVerdict;
typedef enum { PEA_ADMISSION, PEA_WORD, PEA_CACHE_WORD } PeaPoint;

/* The private validator borrows read operations, not the host's exported
 * symbol namespace. No evaluator or mutation service is in this table. */
typedef struct {
    uint32_t version;
    size_t size;
    SymbolId equals, directional, alias, prefer_left, prefer_right;
    void (*observe)(CettaGuardSection *, const Space *);
    void (*leave)(CettaGuardSection *);
    SpaceReadToken (*stamp)(const Space *);
    bool (*intact)(SpaceReadToken, const Space *);
    CettaCount (*length)(const Space *);
    CettaIndex (*imported)(const Space *);
    Atom *(*atom_at)(const Space *, CettaIndex);
    bool (*same)(Atom *, Atom *);
    bool (*petta_leaves)(void);
    bool (*carried)(const Atom *);
    void (*entry)(const PettaCandidateSnapshotLease *, SpaceReadToken);
    void (*attest)(const PettaCandidateSnapshotLease *, size_t,
                   const PettaEquationCandidate *, PeoAliasOrigin);
    bool (*cached_alias)(const PettaCandidateSnapshotLease *);
    bool (*word_checked)(const PettaCandidateSnapshotLease *, SpaceReadToken, SymbolId, unsigned);
    void (*note_word)(const PettaCandidateSnapshotLease *, SpaceReadToken, SymbolId, unsigned);
    void (*verdict)(PeaPoint, PeaVerdict);
} PeoAliasHostApi;

typedef struct {
    uint32_t version;
    size_t size;
    unsigned route, word, admission, cache_word;
    PeoAliasCapture *(*begin)(Space *, SpaceReadToken, SymbolId, unsigned, bool);
    void (*cached)(Space *, SpaceReadToken, SymbolId, unsigned, const PettaCandidateSnapshotLease *);
    bool (*tracks)(const Space *, SymbolId);
    void (*visit)(Space *, SymbolId, size_t, CettaIndex, PeoAliasLanding);
    void (*finish)(PeoAliasCapture *, bool, Atom *const *, size_t);
    void (*attach)(const PeoAliasCapture *, const PettaCandidateSnapshotLease *);
    void (*dispose)(PeoAliasCapture *);
} PeoAliasApi;

#endif
