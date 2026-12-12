/* A bounded independent view of one raw itinerary. Retained IDs are numbers,
 * not roots: a new term-store generation ends reuse, and no cached pointer
 * is used to obtain a live member. The original scan remains the fallback. */
enum { TC_MEMBERS = 65u, TC_ATOMS = 4096u };

typedef struct {
    SpaceReadToken read;
    const TermUniverse *universe;
    uint64_t universe_id, storage_epoch, collection_epoch;
    CettaIndex length, imported;
    uint16_t offset, span;
} TcMember;

typedef struct {
    uint64_t symbols;
    uint16_t members, atoms;
    TcMember member[TC_MEMBERS];
} TcPlan;

typedef struct {
    AtomId atom;
    SymbolId head;
} TcRaw;

typedef struct {
    SymbolId head;
    uint16_t order, member, local;
    AtomId atom;
} TcPosting;

typedef struct {
    TcPlan plan;
    TcRaw *raw;
    TcPosting *postings;
    size_t raw_cap, post_cap, count;
    bool valid, raw_current;
} TcCensus;

/* Accessed only under trail_lock. Neither the owning program nor a space
 * owns this observation, so it may be reused at another preparation. */
static TcCensus tc_census;
static bool tc_registered_cleanup;

static void tc_free(void) {
    free(tc_census.raw);
    free(tc_census.postings);
}

static void tc_word_grade(TrailGrade grade) {
    const CettaCheckRoute route = CETTA_CHECK_EVALUATOR_HE_PREPARED_CENSUS;
    const CettaCheckPoint at = CETTA_CHECK_POINT_HE_CENSUS_WORD;
    switch (grade) {
    case TRAIL_SOURCE_AGREES: cetta_check_agree(route, at); break;
    case TRAIL_SOURCE_DIFFERS: cetta_check_disagree(route, at); break;
    case TRAIL_SOURCE_CHANGED: cetta_check_uncovered(route, at, CETTA_CHECK_CAUSE_PETTA_CHANGED); break;
    case TRAIL_SOURCE_RESOURCE: cetta_check_uncovered(route, at, CETTA_CHECK_CAUSE_RESOURCE); break;
    default: cetta_check_uncovered(route, at, CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED); break;
    }
}

static void tc_count(CettaCheckPoint at, uint64_t count) {
    if (count)
        cetta_check_count(CETTA_CHECK_EVALUATOR_HE_PREPARED_CENSUS, at,
                          CETTA_CHECK_VERDICT_AGREE, CETTA_CHECK_CAUSE_COUNT, count);
}

static bool tc_plan(const Space *root, TcPlan *out) {
    /* A transitive concurrent read guard has a separate admission proof.
     * The diagnostic optimization does not extend the incumbent's scope. */
    if (CETTA_COORDINATION_ACTIVE() || cetta_shared_transition_any_scope_active())
        return false;
    uint32_t dependencies = space_dependency_count(root);
    if (dependencies >= TC_MEMBERS)
        return false;
    out->symbols = symbol_table_instance_id(g_symbols);
    out->members = (uint16_t)(dependencies + 1u);
    out->atoms = 0u;
    if (!out->symbols)
        return false;
    for (uint16_t i = 0u; i < out->members; ++i) {
        const Space *space = i ? space_dependency_at(root, i - 1u) : root;
        if (!trail_source_member_supported(space))
            return false;
        const TermUniverse *u = space->native.universe;
        SpaceReadToken read = space_read_token(space);
        CettaIndex length = space_length64(space);
        CettaIndex imported = space_imported_length(space);
        if (!read.instance_id || !u->instance_id || !u->storage_epoch ||
            imported > length)
            return false;
        CettaIndex span = i ? length - imported : length;
        if (span > (CettaIndex)(TC_ATOMS - out->atoms))
            return false;
        out->member[i] = (TcMember){.read = read, .universe = u, .universe_id = u->instance_id,
            .storage_epoch = u->storage_epoch, .collection_epoch = u->collection_epoch,
            .length = length, .imported = imported, .offset = out->atoms, .span = (uint16_t)span};
        out->atoms = (uint16_t)(out->atoms + span);
    }
    return true;
}

static bool tc_same_identity(const TcMember *old, const TcMember *now) {
    return old->read.space == now->read.space &&
        old->read.instance_id == now->read.instance_id &&
        old->universe == now->universe && old->universe_id == now->universe_id &&
        old->storage_epoch == now->storage_epoch &&
        old->collection_epoch == now->collection_epoch;
}

static bool tc_same_token(SpaceReadToken old, SpaceReadToken now) {
    return old.space == now.space && old.instance_id == now.instance_id &&
        old.revision == now.revision && old.prefix_epoch == now.prefix_epoch &&
        old.base_prefix_epoch == now.base_prefix_epoch &&
        old.base_dependency_epoch == now.base_dependency_epoch;
}

static bool tc_same_read(const TcMember *old, const TcMember *now) {
    return tc_same_identity(old, now) && tc_same_token(old->read, now->read) &&
        old->length == now->length && old->imported == now->imported;
}

static bool tc_plan_current(const TcPlan *plan, const Space *root) {
    TcPlan now;
    if (!tc_plan(root, &now) || plan->symbols != now.symbols ||
        plan->members != now.members)
        return false;
    for (uint16_t i = 0u; i < plan->members; ++i)
        if (!tc_same_read(&plan->member[i], &now.member[i]))
            return false;
    return true;
}

static int tc_order(const void *p, const void *q) {
    const TcPosting *a = p, *b = q;
    if (a->head != b->head)
        return a->head < b->head ? -1 : 1;
    return (a->order > b->order) - (a->order < b->order);
}

static void tc_add_postings(const TcCensus *census, uint16_t member,
                            uint16_t offset,
                            uint16_t from, uint16_t until, size_t *written) {
    for (uint16_t atom = from; atom < until; ++atom) {
        SymbolId head = census->raw[atom].head;
        if (head != SYMBOL_ID_NONE) {
            size_t i = (*written)++;
            census->postings[i] = (TcPosting){head, (uint16_t)i, member,
                                              (uint16_t)(atom - offset), census->raw[atom].atom};
        }
    }
}

static void tc_publish_plan(TcCensus *census, const TcPlan *plan) {
    census->plan.symbols = plan->symbols;
    census->plan.members = plan->members;
    census->plan.atoms = plan->atoms;
    memcpy(census->plan.member, plan->member, plan->members * sizeof(*plan->member));
    census->valid = true;
}

static bool tc_seal(TcCensus *census, const TcPlan *plan) {
    size_t count = 0u;
    for (uint16_t i = 0u; i < plan->atoms; ++i)
        count += census->raw[i].head != SYMBOL_ID_NONE;
    if (count && !prepared_pure_reserve((void **)&census->postings, sizeof(*census->postings),
                                        &census->post_cap, count))
        return false;
    size_t written = 0u;
    const TcMember *root = &plan->member[0];
    /* Root own suffix, then root imported prefix; linked members only own
     * suffixes. The unique order field is the stable-sort tie breaker. */
    tc_add_postings(census, 0u, 0u, (uint16_t)root->imported, root->span, &written);
    tc_add_postings(census, 0u, 0u, 0u, (uint16_t)root->imported, &written);
    for (uint16_t i = 1u; i < plan->members; ++i) {
        const TcMember *member = &plan->member[i];
        tc_add_postings(census, i, member->offset, member->offset,
                        (uint16_t)(member->offset + member->span), &written);
    }
    if (written > 1u)
        qsort(census->postings, written, sizeof(*census->postings), tc_order);
    census->count = written;
    census->raw_current = true;
    tc_publish_plan(census, plan);
    return true;
}

static bool tc_build(TcCensus *census, const TcPlan *plan, const Space *root) {
    census->valid = false;
    if (plan->atoms && !prepared_pure_reserve((void **)&census->raw, sizeof(*census->raw),
                                              &census->raw_cap, plan->atoms))
        return false;
    uint64_t decoded = 0u;
    for (uint16_t i = 0u; i < plan->members; ++i) {
        const TcMember *m = &plan->member[i];
        CettaIndex start = i ? m->imported : 0u;
        for (uint16_t j = 0u; j < m->span; ++j) {
            TcRaw *raw = &census->raw[m->offset + j];
            raw->atom = space_get_atom_id_at64(m->read.space, start + j);
            ++decoded;
            if (trail_source_head(m->universe, raw->atom, &raw->head)) {
                tc_count(CETTA_CHECK_POINT_HE_CENSUS_DECODED, decoded);
                return false;
            }
        }
    }
    tc_count(CETTA_CHECK_POINT_HE_CENSUS_DECODED, decoded);
    return tc_plan_current(plan, root) && tc_seal(census, plan);
}

/* On an intact raw prefix, newly appended atoms are the only unknown
 * classifications. A member's postings name its local ranks, independent
 * of where its raw slice sits. If the suffix has no ordinary equations,
 * the same sorted postings describe the new view without a new sort.
 * The caller has already checked every member's lifetime and term epochs. */
static bool tc_extend(TcCensus *census, const TcPlan *plan, const Space *root) {
    if (plan->atoms <= census->plan.atoms)
        return false;
    for (uint16_t i = 0u; i < plan->members; ++i) {
        const TcMember *old = &census->plan.member[i], *now = &plan->member[i];
        if (now->span < old->span || now->imported != old->imported ||
            !space_read_token_prefix_intact(old->read))
            return false;
    }
    if (census->raw_current &&
        !prepared_pure_reserve((void **)&census->raw, sizeof(*census->raw),
                               &census->raw_cap, plan->atoms))
        return false;
    /* A failed suffix check can leave this private scratch array shifted.
     * It must not be used by a hit or deletion repair before rebuilding. */
    census->valid = false;
    uint64_t checked = 0u;
    for (uint16_t i = plan->members; i-- > 0u;) {
        const TcMember *old = &census->plan.member[i], *now = &plan->member[i];
        if (census->raw_current && old->span && now->offset != old->offset)
            memmove(&census->raw[now->offset], &census->raw[old->offset],
                    old->span * sizeof(*census->raw));
        CettaIndex start = i ? now->imported : 0u;
        for (uint16_t j = old->span; j < now->span; ++j) {
            TcRaw discard;
            TcRaw *raw = census->raw_current ? &census->raw[now->offset + j] : &discard;
            raw->atom = space_get_atom_id_at64(now->read.space, start + j);
            ++checked;
            if (trail_source_head(now->universe, raw->atom, &raw->head) ||
                raw->head != SYMBOL_ID_NONE) {
                tc_count(CETTA_CHECK_POINT_HE_CENSUS_SUFFIX, checked);
                return false;
            }
        }
    }
    tc_count(CETTA_CHECK_POINT_HE_CENSUS_SUFFIX, checked);
    if (!tc_plan_current(plan, root))
        return false;
    tc_publish_plan(census, plan);
    return true;
}

/* Do not infer the edit from version arithmetic or a changed size. Check
 * the entire new raw slice against the old numbers in a live, unchanged
 * atom generation. Only a witnessed unprojected deletion may reuse the
 * classifications. Any ambiguity about an imported boundary rereads. */
static bool tc_repair(TcCensus *census, const TcPlan *plan, const Space *root, uint16_t changed) {
    const TcMember *old = &census->plan.member[changed];
    const TcMember *now = &plan->member[changed];
    if (!census->raw_current || old->span == 0u || now->span + 1u != old->span ||
        (changed && old->imported != now->imported))
        return false;
    uint64_t compared = 0u;
    /* A linked member edit may also advance the importer's own clock.
     * A clock change is not proof of a physical edit, or of absence of
     * one. Check every other changed-token slice against the live word. */
    for (uint16_t i = 0u; i < plan->members; ++i) {
        const TcMember *before = &census->plan.member[i];
        const TcMember *after = &plan->member[i];
        if (i == changed || tc_same_read(before, after))
            continue;
        if (before->length != after->length || before->imported != after->imported) {
            tc_count(CETTA_CHECK_POINT_HE_CENSUS_COMPARED, compared);
            return false;
        }
        CettaIndex lower = i ? after->imported : 0u;
        for (uint16_t j = 0u; j < after->span; ++j) {
            ++compared;
            if (space_get_atom_id_at64(after->read.space, lower + j) !=
                census->raw[before->offset + j].atom) {
                tc_count(CETTA_CHECK_POINT_HE_CENSUS_COMPARED, compared);
                return false;
            }
        }
    }
    CettaIndex start = changed ? now->imported : 0u;
    TcRaw *raw = &census->raw[old->offset];
    uint16_t dropped = now->span;
    bool shifted = false;
    for (uint16_t j = 0u; j < now->span; ++j) {
        AtomId seen = space_get_atom_id_at64(now->read.space, start + j);
        ++compared;
        if (!shifted && raw[j].atom != seen) {
            shifted = true;
            dropped = j;
        }
        if (seen != raw[j + (unsigned)shifted].atom) {
            tc_count(CETTA_CHECK_POINT_HE_CENSUS_COMPARED, compared);
            return false;
        }
    }
    tc_count(CETTA_CHECK_POINT_HE_CENSUS_COMPARED, compared);
    if (raw[dropped].head != SYMBOL_ID_NONE ||
        (!changed && now->imported != old->imported - (dropped < old->imported)) ||
        !tc_plan_current(plan, root))
        return false;
    size_t erased = (size_t)old->offset + dropped;
    memmove(&census->raw[erased], &census->raw[erased + 1u],
            (census->plan.atoms - erased - 1u) * sizeof(*census->raw));
    census->valid = false;
    return tc_seal(census, plan);
}

static CettaCount tc_cuts_before(const SpaceStoreReceipt *receipt, CettaIndex rank) {
    CettaCount lo = 0u, hi = receipt->len;
    while (lo < hi) {
        CettaCount mid = lo + (hi - lo) / 2u;
        if (receipt->positions[mid] < rank)
            lo = mid + 1u;
        else
            hi = mid;
    }
    return lo;
}

/* Test-side hook for the owner immediately after a serialized publication.
 * A reported splice of atom values is not an edit witness. Bind this one
 * to both ends of a completed native ordered removal, and check every other
 * member through the existing plan. Nothing in the evaluator calls this. */
bool he_prepared_census_record_remove(const Space *root,
        const SpaceStoreEffect *effect, const SpaceStoreReceipt *receipt,
        SpaceStorePublishResult result) {
    if (!trail_census_checking() || !root || !effect || !receipt ||
        result != SPACE_STORE_PUBLISH_PUBLISHED || !effect->consumed ||
        !effect->space || !effect->preparation_id ||
        receipt->kind != effect->kind || receipt->preparation_id != effect->preparation_id ||
        receipt->space_instance != effect->read.instance_id || !receipt->committed_revision ||
        !receipt->positions || !receipt->len || receipt->len > receipt->cap ||
        receipt->len != effect->selected_len || effect->read.space != effect->space ||
        receipt->len > TC_ATOMS)
        return false;
    bool mask = effect->kind == SPACE_STORE_EFFECT_REMOVE_MASK && effect->remove_mask;
    bool positions = effect->kind == SPACE_STORE_EFFECT_REMOVE_POSITIONS &&
        effect->remove_positions && effect->remove_occurrence_len == receipt->len && !effect->dense_selected;
    if (!mask && !positions)
        return false;
    for (CettaCount i = 0u; i < receipt->len; ++i) {
        CettaIndex slot = receipt->positions[i];
        if ((mask && (slot >= effect->mask_len || !effect->remove_mask[slot])) ||
            (positions && slot != effect->remove_positions[i]) ||
            (i && receipt->positions[i-1u] >= slot))
            return false;
    }
    pthread_mutex_lock(&trail_lock);
    TcCensus *census = &tc_census;
    TcPlan plan;
    bool witnessed = false;
    bool ok = census->valid && tc_plan(root, &plan) && plan.members == census->plan.members &&
        plan.symbols == census->plan.symbols;
    for (uint16_t i = 0u; ok && i < plan.members; ++i) {
        const TcMember *old = &census->plan.member[i], *now = &plan.member[i];
        if (old->read.space != effect->space) {
            ok = tc_same_read(old, now);
            continue;
        }
        SpaceReadToken was = effect->read;
        CettaCount inward = tc_cuts_before(receipt, old->imported);
        witnessed = true;
        ok = tc_same_identity(old, now) && tc_same_token(was, old->read) &&
            now->read.revision == receipt->committed_revision &&
            (!mask || old->length == effect->mask_len) && old->length >= receipt->len &&
            receipt->positions[receipt->len-1u] < old->length &&
            old->length - receipt->len == now->length && inward <= old->imported &&
            old->imported - inward == now->imported;
    }
    if (ok && witnessed) {
        size_t kept = 0u;
        for (size_t i = 0u; i < census->count; ++i) {
            TcPosting p = census->postings[i];
            const TcMember *old = &census->plan.member[p.member];
            const TcMember *now = &plan.member[p.member];
            if (old->read.space == effect->space) {
                CettaIndex rank = (CettaIndex)p.local + (p.member ? old->imported : 0u);
                CettaCount earlier = tc_cuts_before(receipt, rank);
                if (earlier < receipt->len && receipt->positions[earlier] == rank)
                    continue;
                p.local = (uint16_t)(rank - earlier - (p.member ? now->imported : 0u));
            }
            census->postings[kept++] = p;
        }
        census->count = kept;
        census->raw_current = false;
        tc_publish_plan(census, &plan);
        tc_count(CETTA_CHECK_POINT_HE_CENSUS_REPAIRED, 1u);
    }
    pthread_mutex_unlock(&trail_lock);
    return ok && witnessed;
}

static uint16_t tc_itinerary_rank(const TcPlan *plan, TcPosting p) {
    const TcMember *m = &plan->member[p.member];
    if (p.member != 0u)
        return (uint16_t)(m->offset + p.local);
    return (uint16_t)(p.local < m->imported
        ? m->span - m->imported + p.local : p.local - m->imported);
}

typedef struct {
    SpaceReadToken before, after;
} TcImportNotice;

/* Only live pointers from the publisher's importer list identify a root.
 * This temporary packet belongs to one serialized writer, not to the cache. */
static _Thread_local struct {
    const Space *writer;
    const Space *root;
    uint16_t count;
    TcImportNotice notices[TC_MEMBERS];
} tc_linked_swap;

static Space *tc_live_importer(Space *writer, const Space *wanted) {
    for (uint32_t i = 0u; i < writer->importer_count; ++i)
        if (writer->importers[i] == wanted)
            return writer->importers[i];
    return NULL;
}

bool he_prepared_census_open_linked_swap(Space *s) {
    if (!s || s->change_observer || !s->importer_count || s->importer_count > TC_MEMBERS ||
        tc_linked_swap.writer)
        return false;
    pthread_mutex_lock(&trail_lock);
    const TcCensus *census = &tc_census;
    const Space *cached_root = census->plan.member[0].read.space;
    Space *root = census->valid && cached_root != s ? tc_live_importer(s, cached_root) : NULL;
    bool ok = root && tc_plan_current(&census->plan, root);
    bool read = false;
    for (uint16_t i = 1u; ok && i < census->plan.members; ++i)
        read |= census->plan.member[i].read.space == s;
    if (ok && read) {
        tc_linked_swap.writer = s;
        tc_linked_swap.root = root;
        tc_linked_swap.count = 0u;
    }
    pthread_mutex_unlock(&trail_lock);
    return ok && read;
}

bool he_prepared_census_tracks_notification(const Space *source) {
    return source && tc_linked_swap.writer == source;
}

static bool tc_fault(const char *point);

void he_prepared_census_record_notification(SpaceReadToken before, SpaceReadToken after) {
    if ((tc_fault("drop-root-notice") && before.space == tc_linked_swap.root) ||
        (tc_fault("drop-peer-notice") && before.space != tc_linked_swap.root))
        return;
    if (tc_linked_swap.count < TC_MEMBERS)
        tc_linked_swap.notices[tc_linked_swap.count] = (TcImportNotice){before, after};
    if (tc_linked_swap.count <= TC_MEMBERS)
        ++tc_linked_swap.count;
}

static bool tc_notified(const TcMember *old, const TcMember *now) {
    if (!tc_same_identity(old, now) || old->length != now->length || old->imported != now->imported)
        return false;
    for (uint16_t i = 0u; i < tc_linked_swap.count; ++i) {
        TcImportNotice n = tc_linked_swap.notices[i];
        if (tc_same_token(old->read, n.before) && tc_same_token(now->read, n.after))
            return true;
    }
    return false;
}

/* Called by the private observer at the actual bag write, not inferred
 * from a change of rank or an equal prefix. S is still the live writer
 * target. Do not recover a root pointer from a cached read token. */
void he_prepared_census_record_swap(Space *s, SpaceReadToken before,
        CettaIndex removed_at, CettaIndex tail, AtomId removed, AtomId moved, bool linked) {
    if (!s)
        return;
    Space *root = s;
    if (linked) {
        root = tc_linked_swap.writer == s && tc_linked_swap.count <= TC_MEMBERS
            ? tc_live_importer(s, tc_linked_swap.root) : NULL;
        tc_linked_swap.writer = NULL;
        tc_linked_swap.root = NULL;
    }
    if (!root || before.space != s || removed_at > tail || tail >= TC_ATOMS ||
        removed == CETTA_ATOM_ID_NONE || (removed_at < tail) != (moved != CETTA_ATOM_ID_NONE))
        return;
    pthread_mutex_lock(&trail_lock);
    TcCensus *census = &tc_census;
    TcPlan plan;
    bool covered = false;
    bool ok = census->valid && census->plan.member[0].read.space == root &&
        tc_plan(root, &plan) && plan.members == census->plan.members && plan.symbols == census->plan.symbols;
    for (uint16_t i = 0u; ok && i < plan.members; ++i) {
        const TcMember *old = &census->plan.member[i], *now = &plan.member[i];
        if (old->read.space != s) {
            ok = tc_same_read(old, now) || (linked && tc_notified(old, now));
            continue;
        }
        covered = true;
        ok = tc_same_token(before, old->read) && tc_same_identity(old, now) &&
            before.revision < UINT64_MAX && now->read.revision == before.revision + 1u &&
            old->length == tail + 1u && old->imported <= removed_at &&
            now->length == tail && now->imported == old->imported;
    }
    ok &= covered;
    if (ok) {
        for (size_t i = 0u; i < census->count; ++i) {
            TcPosting p = census->postings[i];
            const TcMember *old = &census->plan.member[p.member];
            CettaIndex rank = p.local + (p.member ? old->imported : 0u);
            if (old->read.space == s && ((rank == removed_at && p.atom != removed) ||
                (rank == tail && tail != removed_at && p.atom != moved))) {
                ok = false;
                break;
            }
        }
    }
    if (ok) {
        bool reordered = false;
        size_t kept = 0u;
        for (size_t i = 0u; i < census->count; ++i) {
            TcPosting p = census->postings[i];
            const TcMember *old = &census->plan.member[p.member];
            if (old->read.space == s) {
                CettaIndex base = p.member ? old->imported : 0u;
                CettaIndex rank = p.local + base;
                if (rank == removed_at)
                    continue;
                if (rank == tail) {
                    p.local = (uint16_t)(removed_at - base);
                    reordered = true;
                }
            }
            p.order = tc_itinerary_rank(&plan, p);
            census->postings[kept++] = p;
        }
        if (reordered && kept > 1u)
            qsort(census->postings, kept, sizeof(*census->postings), tc_order);
        census->count = kept;
        census->raw_current = false;
        tc_publish_plan(census, &plan);
        tc_count(CETTA_CHECK_POINT_HE_CENSUS_REPAIRED, 1u);
    }
    pthread_mutex_unlock(&trail_lock);
}

static bool tc_fault(const char *point) {
#ifdef HE_PREPARED_CENSUS_NEGATIVE_CONTROLS
    const char *selected = getenv("CETTA_PREPARED_CENSUS_FAULT");
    return selected && !strcmp(point, selected);
#else
    (void)point;
    return false;
#endif
}

static bool tc_project(TrailSourceCheck *check, const Space *root) {
    TcPlan now;
    TcCensus *census = &tc_census;
    bool reuse = false, repair = false, extended = false;
    if (!tc_plan(root, &now)) {
        tc_count(CETTA_CHECK_POINT_HE_CENSUS_FALLBACK, 1u);
        return false;
    }
    if (!tc_registered_cleanup) {
        if (atexit(tc_free) != 0) {
            tc_count(CETTA_CHECK_POINT_HE_CENSUS_FALLBACK, 1u);
            return false;
        }
        tc_registered_cleanup = true;
    }
    if (census->valid && census->plan.symbols == now.symbols && census->plan.members == now.members) {
        uint16_t changes = 0u, shrank = 0u, changed = 0u;
        bool same_members = true;
        for (uint16_t i = 0u; i < now.members; ++i) {
            if (!tc_same_identity(&census->plan.member[i], &now.member[i])) {
                same_members = false;
                break;
            }
            if (!tc_same_read(&census->plan.member[i], &now.member[i])) {
                ++changes;
                if (census->plan.member[i].span == now.member[i].span + 1u) {
                    changed = i;
                    ++shrank;
                }
            }
        }
        reuse = same_members && changes == 0u;
        repair = same_members && shrank == 1u && tc_repair(census, &now, root, changed);
        extended = same_members && !reuse && !repair && census->valid &&
            tc_extend(census, &now, root);
    }
    if (reuse)
        tc_count(CETTA_CHECK_POINT_HE_CENSUS_HIT, 1u);
    else if (repair)
        tc_count(CETTA_CHECK_POINT_HE_CENSUS_REPAIRED, 1u);
    else if (extended)
        tc_count(CETTA_CHECK_POINT_HE_CENSUS_APPENDED, 1u);
    else if (tc_build(census, &now, root))
        tc_count(CETTA_CHECK_POINT_HE_CENSUS_BUILT, 1u);
    else {
        tc_count(CETTA_CHECK_POINT_HE_CENSUS_FALLBACK, 1u);
        return false;
    }
    size_t low = 0u, high = census->count;
    while (low < high) {
        size_t mid = low + (high - low) / 2u;
        if (census->postings[mid].head < check->head)
            low = mid + 1u;
        else
            high = mid;
    }
    for (size_t i = low; i < census->count && !check->uncovered; ++i) {
        TcPosting p = census->postings[i];
        if (p.head != check->head)
            break;
        const TcMember *live = &now.member[p.member];
        CettaIndex rank = (CettaIndex)p.local +
            (p.member ? live->imported : 0u);
        SpaceReadToken stamp = live->read;
        if (reuse && tc_fault("hit-rank"))
            ++rank;
        if (repair && tc_fault("repair-revision"))
            --stamp.revision;
        if (extended && tc_fault("append-revision"))
            --stamp.revision;
        trail_source_compare(check, live->universe, stamp, live->imported,
                             rank, p.atom);
    }
    return true;
}
