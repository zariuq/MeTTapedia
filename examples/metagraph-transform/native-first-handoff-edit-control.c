/* Exercise real edits between the speculative query and the owner.
 * Linked only in the handoff qualification image. */
#include "he_first_match_handoff.h"
#include "tcalc_cetta_module.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool __real_cetta_tcalc_space_try_first_handoff(struct CettaLibraryContext *ctx,
    Space *space, Arena *arena, Atom *call, CettaCallOutcome *out,
    CettaFirstMatchHandoff **handoff);

bool __wrap_cetta_tcalc_space_try_first_handoff(struct CettaLibraryContext *ctx,
    Space *space, Arena *arena, Atom *call, CettaCallOutcome *out,
    CettaFirstMatchHandoff **handoff) {
    bool answered = __real_cetta_tcalc_space_try_first_handoff(ctx, space, arena, call, out, handoff);
    const char *edit = getenv("CETTA_TEST_EDIT_HANDOFF");
    if (!answered && handoff && *handoff && edit) {
        CettaFirstMatchHandoff *saved = *handoff;
        if (strcmp(edit, "append") == 0) {
            /* An append leaves the old prefix readable; it still changes
             * which complete bag a newly reached query can read. */
            Atom *pending = space_match_scan_occurrence_atom(&saved->scan, arena, saved->pending);
            if (!pending || pending->kind != ATOM_EXPR || pending->expr.len != 4u) {
                fputs("handoff control: unexpected pending atom for the append\n", stderr);
                exit(87);
            }
            Atom *parts[] = {pending->expr.elems[0], pending->expr.elems[1], pending->expr.elems[2],
                             atom_symbol(arena, "current-answer")};
            uint64_t before = space_read_token(space).revision;
            space_add(space, atom_expr(arena, parts, 4u));
            if (space_read_token(space).revision == before) {
                fputs("handoff control: append did not change the live space\n", stderr);
                exit(87);
            }
        } else {
            /* The fixture has one copy. An old pinned reader still
             * contains it, but a newly reached query must not. */
            if (!space_remove_atom_id(space, saved->pending.id)) {
                fputs("handoff control: could not remove the pending occurrence\n", stderr);
                exit(87);
            }
        }
    }
    return answered;
}
