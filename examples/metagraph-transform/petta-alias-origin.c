/* Active-only observation of the original composed lookup. The rank used
 * by the native catalogue is not the physical occurrence's address. */
#include "petta-alias-origin.h"
#include "checked.h"

#include <stdlib.h>
#include <string.h>

enum { PEA_VISITS = 1024, PEA_OFFERS = 128, PEA_MEMBERS = 128, PEA_LAYERS = 32,
       PEA_MASKS = 8192 };

#include "petta-alias-reference.inc"

typedef struct {
    size_t length;
    PeoAliasOrigin origins[PEA_OFFERS];
    Atom *syntax[PEA_OFFERS];
} PeaWord;

struct PeoAliasCapture {
    struct PeoAliasCapture *previous;
    SpaceReadToken view;
    CettaGuardSection observation;
    SymbolId head;
    unsigned forms;
    size_t visited;
    PeaVerdict reference;
    bool overflow, exact, collecting;
    PeoAliasOrigin origins[PEA_OFFERS];
    PeaWord expected;
    /* Borrowed only between collection and the original catalogue's join. */
    Atom *delivered[PEA_OFFERS];
};

static _Thread_local PeoAliasCapture *peo_alias_live;
static const PeoAliasHostApi *alias_host;

static void peo_alias_leave(CettaGuardSection *guard) {
    alias_host->leave(guard);
}

#define PEO_ALIAS_OBSERVE(space) \
    __attribute__((cleanup(peo_alias_leave))) CettaGuardSection observation; \
    alias_host->observe(&observation, (space))

static bool peo_reference_tracks(const Space *space, SymbolId head) {
    return peo_alias_live && peo_alias_live->view.space == space && peo_alias_live->head == head;
}

static void peo_reference_visit(Space *space, SymbolId head, size_t rank, CettaIndex composed,
                     PeoAliasLanding landing) {
    PeoAliasCapture *entry = peo_alias_live;
    if (!peo_reference_tracks(space, head))
        return;
    if (rank != entry->visited || rank >= PEA_OFFERS) {
        entry->overflow = true;
        return;
    }
    SpaceReadToken stamp = alias_host->stamp(landing.owner);
    entry->origins[entry->visited++] = (PeoAliasOrigin){stamp.instance_id, stamp.revision,
        stamp.prefix_epoch, landing.local, composed};
}

static bool peo_alias_offer(unsigned forms, const PeaGraph *graph, uint16_t subject, const Atom *term) {
    if (term->kind != ATOM_EXPR || term->expr.len != 3u)
        return false;
    const Atom *op = term->expr.elems[0];
    SymbolId form = op->kind == ATOM_SYMBOL ? op->sym_id : SYMBOL_ID_NONE;
    if (!(((forms & CETTA_RULE_SYNTAX_ORDINARY) &&
           form == alias_host->equals) ||
          ((forms & CETTA_RULE_SYNTAX_DIRECTIONAL) &&
           form == alias_host->directional)))
        return false;
    const Atom *lhs = term->expr.elems[1];
    bool named = (forms & CETTA_RULE_SYNTAX_NAMED_HEAD) != 0u;
    if (lhs->kind == ATOM_VAR)
        return !named;
    if (lhs->kind != ATOM_EXPR || !lhs->expr.len)
        return false;
    const Atom *head = lhs->expr.elems[0];
    if (head->kind == ATOM_VAR)
        return !named;
    if (head->kind != ATOM_SYMBOL)
        return false;
    uint16_t vertex = pea_symbol(graph, head->sym_id);
    return vertex != PEA_NODE_NONE && graph->nodes[vertex].color == graph->nodes[subject].color;
}

typedef struct {
    SpaceReadToken stamp;
    CettaIndex inherited, offset, holes;
    const CettaIndex *removed;
} PeaLayer;

/* Validate a member's overlay geometry once per word, including its
 * dependency-own cut. The mask indices address the parent *view*, not the
 * parent's own storage. A module-own layer is a live suffix, not a mask. */
static PeaVerdict peo_alias_layers(const Space *s, PeaLayer *layers, size_t *len,
                                  size_t *budget) {
    *len = 0u;
    for (; s; s = s->overlay_base) {
        if (*len == PEA_LAYERS)
            return PEA_CAPACITY;
        PeaLayer frame = {.stamp = alias_host->stamp(s)};
        if (s->overlay_base) {
            CettaCount parent_len = alias_host->length(s->overlay_base);
            if (s->module_own_view) {
                frame.offset = alias_host->imported(s->overlay_base);
                if (frame.offset > parent_len)
                    return PEA_SHAPE;
                frame.inherited = parent_len - frame.offset;
            } else {
                CettaIndex ceiling = s->overlay_base_visible_len;
                frame.holes = s->overlay_removed_base_len;
                frame.removed = s->overlay_removed_base_indices;
                if (ceiling > parent_len || frame.holes > ceiling ||
                    (frame.holes && !frame.removed))
                    return PEA_SHAPE;
                if (frame.holes > *budget)
                    return PEA_CAPACITY;
                *budget -= frame.holes;
                for (CettaIndex i = 0; i < frame.holes; ++i)
                    if (frame.removed[i] >= ceiling || (i && frame.removed[i - 1u] >= frame.removed[i]))
                        return PEA_SHAPE;
                frame.inherited = ceiling - frame.holes;
            }
        }
        layers[(*len)++] = frame;
    }
    return PEA_EXACT;
}

/* Upper-bound the removed visible ranks (m_j-j), rather than binary searching
 * the parent coordinate with a second mask search at every probe. */
static PeoAliasOrigin peo_alias_project(const PeaLayer *layers, size_t len,
                                        CettaIndex i, CettaIndex composed) {
    for (size_t d = 0; d < len; ++d) {
        const PeaLayer *f = &layers[d];
        if (i >= f->inherited)
            return (PeoAliasOrigin){f->stamp.instance_id, f->stamp.revision,
                f->stamp.prefix_epoch, i - f->inherited, composed};
        CettaIndex lo = 0u, hi = f->holes;
        while (lo < hi) {
            const CettaIndex mid = lo + (hi - lo) / 2u;
            if (f->removed[mid] - mid <= i)
                lo = mid + 1u;
            else
                hi = mid;
        }
        i += f->offset + lo;
    }
    return (PeoAliasOrigin){0};
}

static bool peo_alias_same_origin(PeoAliasOrigin a, PeoAliasOrigin b) {
    return a.member && a.member == b.member && a.revision == b.revision &&
           a.prefix == b.prefix && a.local == b.local && a.composed == b.composed;
}

static PeaVerdict peo_alias_scan(const Space *root, unsigned forms, PeaGraph *graph,
                               uint16_t subject, PeaWord *word) {
    uint32_t count = space_dependency_count(root);
    if (count > PEA_MEMBERS)
        return PEA_CAPACITY;
    CettaIndex composed = 0;
    size_t mask_budget = PEA_MASKS;
    for (uint32_t m = 0u; m <= count; ++m) {
        const Space *member = m ? space_dependency_at(root, m - 1u) : root;
        if (!member)
            return PEA_SHAPE;
        PeaLayer layers[PEA_LAYERS];
        size_t layer_count;
        PeaVerdict layout = peo_alias_layers(member, layers, &layer_count, &mask_budget);
        if (layout != PEA_EXACT)
            return layout;
        CettaIndex end = alias_host->length(member), from = m ? alias_host->imported(member) : 0u;
        if (from > end || end - from > PEA_VISITS - composed)
            return PEA_CAPACITY;
        for (CettaIndex i = from; i < end; ++i, ++composed) {
            Atom *atom = alias_host->atom_at(member, i);
            if (!atom)
                return PEA_SHAPE;
            if (!word) {
                PeaVerdict status = pea_declaration(graph, alias_host, atom);
                if (status != PEA_EXACT)
                    return status;
                continue;
            }
            if (!peo_alias_offer(forms, graph, subject, atom))
                continue;
            if (word->length == PEA_OFFERS)
                return PEA_CAPACITY;
            word->origins[word->length] = peo_alias_project(layers, layer_count, i, composed);
            word->syntax[word->length++] = atom;
        }
        for (size_t d = 0u; d < layer_count; ++d)
            if (!alias_host->intact(layers[d].stamp, layers[d].stamp.space))
                return PEA_CHANGED;
    }
    return PEA_EXACT;
}

/* A symbol mentioned only as a child is in the admission carrier, even
 * when its own class is a singleton. Being in that carrier says nothing
 * about which literal heads are equal. Both facts come from the source. */
static PeaVerdict peo_alias_reference(SpaceReadToken read, const Space *root, SymbolId head,
                                     unsigned forms, bool *alias, PeaWord *word, PeaVerdict *word_status) {
    if (!alias_host->intact(read, root))
        return PEA_CHANGED;
    PeaGraph graph = {.work = PEA_TERM_READS, .petta_leaves = alias_host->petta_leaves()};
    PeaVerdict grade = peo_alias_scan(root, forms, &graph, PEA_NODE_NONE, NULL);
    if (grade != PEA_EXACT)
        return alias_host->intact(read, root) ? grade : PEA_CHANGED;
    uint16_t subject = pea_symbol(&graph, head);
    *alias = subject != PEA_NODE_NONE && graph.nodes[subject].in_carrier;
    if (*alias && word) {
        pea_close(&graph);
        *word_status = peo_alias_scan(root, forms, &graph, subject, word);
    }
    return alias_host->intact(read, root) ? PEA_EXACT : PEA_CHANGED;
}

static PeaVerdict peo_alias_admission(PeaVerdict read, bool expected, bool offered) {
    PeaVerdict grade = read != PEA_EXACT ? read : expected == offered ? PEA_EXACT : PEA_WRONG;
    alias_host->verdict(PEA_ADMISSION, grade);
    return grade;
}

static PeoAliasCapture *peo_reference_begin(Space *space, SpaceReadToken read, SymbolId head, unsigned forms,
                                 bool selected) {
    bool expected = false;
    if (!selected) {
        PEO_ALIAS_OBSERVE(space);
        PeaVerdict grade = peo_alias_reference(read, space, head, forms, &expected, NULL, NULL);
        (void)peo_alias_admission(grade, expected, false);
        return NULL;
    }
    PeoAliasCapture *entry = calloc(1u, sizeof(*entry));
    if (!entry) {
        if (peo_alias_live)
            peo_alias_live->overflow = true;
        alias_host->verdict(PEA_ADMISSION, PEA_CAPACITY);
        alias_host->verdict(PEA_WORD, PEA_CAPACITY);
        return NULL;
    }
    alias_host->observe(&entry->observation, space);
    entry->collecting = true;
    entry->previous = peo_alias_live;
    entry->view = read;
    entry->head = head;
    entry->forms = forms;
    PeaVerdict word = PEA_SHAPE;
    PeaVerdict grade = peo_alias_reference(read, space, head, forms, &expected, &entry->expected, &word);
    grade = peo_alias_admission(grade, expected, true);
    /* A wrong admission is already a disagreement. Don't certify a word
     * as an alias word when the rule says this isn't an alias lookup. */
    entry->reference = grade == PEA_EXACT ? word : grade == PEA_WRONG ? PEA_SHAPE : grade;
    peo_alias_live = entry;
    return entry;
}

static PeaVerdict peo_alias_compare_word(PeoAliasCapture *entry, Atom *const *equations, size_t length) {
    if (entry->visited != length || entry->expected.length != length)
        return PEA_WRONG;
#ifdef PETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS
    const char *fault = getenv("CETTA_PETTA_ORDINARY_CHECK_FAULT");
    if (fault && strcmp(fault, "alias-equal-visit") == 0)
        for (size_t j = 1u; j < length; ++j)
            if (entry->origins[j - 1u].composed != entry->origins[j].composed &&
                alias_host->same(equations[j - 1u], equations[j])) {
                entry->origins[j].composed = entry->origins[j - 1u].composed;
                break;
            }
    if (fault && strcmp(fault, "alias-equal-landing") == 0)
        for (size_t j = 1u; j < length; ++j)
            if (entry->origins[j - 1u].member == entry->origins[j].member &&
                entry->origins[j - 1u].local != entry->origins[j].local &&
                alias_host->same(equations[j - 1u], equations[j])) {
                entry->origins[j].local = entry->origins[j - 1u].local;
                break;
            }
#endif
    for (size_t j = 0u; j < length; ++j)
        if (!peo_alias_same_origin(entry->origins[j], entry->expected.origins[j]) ||
            (equations[j] != entry->expected.syntax[j] && !alias_host->same(equations[j], entry->expected.syntax[j])))
            return PEA_WRONG;
    return PEA_EXACT;
}

static void peo_reference_finish(PeoAliasCapture *entry, bool ok, Atom *const *equations, size_t length) {
    if (!entry)
        return;
    peo_alias_live = entry->previous;
    PeaVerdict grade = entry->reference;
    if (!alias_host->intact(entry->view, entry->view.space))
        grade = PEA_CHANGED;
    else if (grade == PEA_EXACT)
        grade = ok && !entry->overflow && length <= PEA_OFFERS
            ? peo_alias_compare_word(entry, equations, length) : PEA_CAPACITY;
    entry->exact = grade == PEA_EXACT;
    if (entry->exact && length)
        memcpy(entry->delivered, equations, length * sizeof(*equations));
    alias_host->verdict(PEA_WORD, grade);
    alias_host->leave(&entry->observation);
    entry->collecting = false;
}

static void peo_reference_cached(Space *space, SpaceReadToken read, SymbolId head, unsigned forms,
                      const PettaCandidateSnapshotLease *lease) {
    PEO_ALIAS_OBSERVE(space);
    /* A direct space has no other visibility inputs. Its full revision
     * changes even on a data-only insertion, unlike equation/head keys. An
     * overlay or import still needs the independent visibility scan. */
    bool direct = !space->overlay_base && !space_dependency_count(space);
    if (direct && alias_host->intact(read, space) && alias_host->word_checked(lease, read, head, forms)) {
        alias_host->verdict(PEA_CACHE_WORD, PEA_EXACT);
        return;
    }
    bool expected = false, witnessed = alias_host->cached_alias(lease);
    PeaWord word = {0};
    PeaVerdict word_status = PEA_SHAPE;
    PeaVerdict grade = peo_alias_reference(read, space, head, forms, &expected, &word, &word_status);
    if (grade == PEA_EXACT) {
        if (!expected && !witnessed)
            return; /* No alias word at this cache port. */
        if (!expected)
            grade = PEA_WRONG;
        else if (word_status != PEA_EXACT)
            grade = word_status;
        else if (word.length != lease->len)
            grade = PEA_WRONG; /* Includes a stale empty snapshot. */
        else if (!witnessed)
            grade = PEA_SHAPE; /* No authority to interpret old slots as alias ranks. */
        else {
            bool used[PEA_OFFERS] = {0};
            for (size_t i = 0u; i < lease->len; ++i) {
                const PettaEquationCandidate *c = &lease->items[i];
                size_t rank = c->occurrence.logical_index;
                if (c->occurrence.has_equation_id || rank >= word.length || used[rank] ||
                    (c->equation != word.syntax[rank] && !alias_host->same(c->equation, word.syntax[rank]))) {
                    grade = PEA_WRONG;
                    break;
                }
                used[rank] = true;
            }
        }
    }
    /* Fresh meaning of the candidate word, not a new physical attestation
     * for the cached slots or for any search already suspended on them. */
    if (grade == PEA_EXACT && direct)
        alias_host->note_word(lease, read, head, forms);
    alias_host->verdict(PEA_CACHE_WORD, grade);
}

static void peo_reference_attach(const PeoAliasCapture *entry, const PettaCandidateSnapshotLease *lease) {
    if (!entry)
        return;
    const Space *root = entry->view.space;
    PEO_ALIAS_OBSERVE(root);
    if (!alias_host->intact(entry->view, root))
        return;
    alias_host->entry(lease, entry->view);
    if (!entry->exact || lease->len != entry->visited)
        return;
    bool used[PEA_OFFERS] = {0};
    for (size_t i = 0u; i < lease->len; ++i) {
        const PettaEquationCandidate *c = &lease->items[i];
        const SpaceEquationOccurrenceId *id = &c->occurrence;
        size_t rank = id->logical_index;
        if (id->has_equation_id || rank >= entry->visited || used[rank] ||
            c->equation != entry->delivered[rank] ||
            !alias_host->intact(id->read, root) ||
            id->read.prefix_epoch != entry->view.prefix_epoch)
            return; /* No word may be certified from a partially joined view. */
        used[rank] = true;
    }
    for (size_t i = 0u; i < lease->len; ++i) {
        const PettaEquationCandidate *c = &lease->items[i];
        if (!alias_host->carried(c->equation))
            alias_host->attest(lease, i, c, entry->origins[c->occurrence.logical_index]);
    }
    if (!root->overlay_base && !space_dependency_count(root))
        alias_host->note_word(lease, entry->view, entry->head, entry->forms);
}

static void peo_reference_free(PeoAliasCapture *capture) {
    if (capture->collecting) {
        peo_alias_live = capture->previous;
        alias_host->leave(&capture->observation);
    }
    free(capture);
}

__attribute__((visibility("default")))
const PeoAliasApi *peo_alias_api_v4(const PeoAliasHostApi *host) {
    static const PeoAliasApi api = {
        .version = PEO_ALIAS_ABI_VERSION, .size = sizeof(PeoAliasApi),
        .route = CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING,
        .word = CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_WORD,
        .admission = CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_ADMISSION,
        .cache_word = CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_CACHE_WORD,
        .begin = peo_reference_begin, .cached = peo_reference_cached,
        .tracks = peo_reference_tracks, .visit = peo_reference_visit,
        .finish = peo_reference_finish,
        .attach = peo_reference_attach, .dispose = peo_reference_free,
    };
    if (!host || host->version != PEO_ALIAS_ABI_VERSION || host->size != sizeof(*host) ||
        (alias_host && alias_host != host))
        return NULL;
    alias_host = host;
    return &api;
}
