#ifndef PETTA_RETAINED_OPENING_BOOK_H
#define PETTA_RETAINED_OPENING_BOOK_H

#include "petta_program.h"

typedef enum {
    PEO_BOOK_MISSING, PEO_BOOK_SAME, PEO_BOOK_WRONG, PEO_BOOK_SHAPE, PEO_BOOK_LIMIT,
} PeoBookVerdict;

typedef enum {
    PEO_ENTRY_UNMARKED, PEO_ENTRY_CURRENT, PEO_ENTRY_PAST, PEO_ENTRY_WRONG,
} PeoBookEntryState;

typedef struct {
    uint64_t member, revision, prefix;
    CettaIndex local, composed;
} PeoAliasOrigin;

/* The owners are identity keys, never borrowed data inside the book.
 * The owning implementation must notify the book on final release. */
void peo_book_linked_entry(const PettaCandidateSnapshotStorage *source, SpaceReadToken captured);
PeoBookVerdict peo_book_check_linked(const void *owner, bool projected, size_t index,
    const PettaEquationCandidate *retained, SpaceReadToken live, PeoBookEntryState *state);
void peo_book_attest(const PettaCandidateSnapshotStorage *source, size_t index,
                     const PettaEquationCandidate *live);
void peo_book_project(const PettaEquationProjection *projection,
                      const PettaCandidateSnapshotStorage *source,
                      const PettaEquationSelectionEntry *selection, size_t first, size_t count);
void peo_book_release_source(const PettaCandidateSnapshotStorage *source);
void peo_book_release_projection(const PettaEquationProjection *projection);
void peo_book_promoted(const PettaEquationProjection *projection, size_t count);
PeoBookVerdict peo_book_check(const void *owner, bool projected, size_t index,
                              const PettaEquationCandidate *retained);
void peo_book_alias_entry(const PettaCandidateSnapshotLease *lease, SpaceReadToken captured);
bool peo_book_cached_alias(const PettaCandidateSnapshotLease *lease);
bool peo_book_word_checked(const PettaCandidateSnapshotLease *, SpaceReadToken, SymbolId, unsigned);
void peo_book_note_word(const PettaCandidateSnapshotLease *, SpaceReadToken, SymbolId, unsigned);
void peo_book_alias_attest(const PettaCandidateSnapshotLease *lease, size_t index,
    const PettaEquationCandidate *candidate, PeoAliasOrigin physical);
void peo_book_alias_pin(const PettaEquationCandidate *owned, PettaCandidateSnapshotStorage *storage,
                        size_t length);
void peo_book_alias_forget(const PettaEquationCandidate *owned);
bool peo_book_alias_check(const void *owner, bool projected, size_t index,
    const PettaEquationCandidate *candidate, SpaceReadToken live, PeoBookEntryState *when,
    PeoAliasOrigin *physical, PeoBookVerdict *result);

#endif
