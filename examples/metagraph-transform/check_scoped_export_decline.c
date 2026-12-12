/* Compare an actual declined binding step with skipping it. Then retry
 * from the reached store and compare against going directly to checked. */
#include "tcalc_ref.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "failed: %s\n", #test); exit(1); } } while (0)

static tr_term unary(tr_ctx *c, const char *name, tr_term x) {
    return tr_app(c, tr_symbol(c, name, 1), &x);
}

static tr_term pair(tr_ctx *c, tr_term x, tr_term y) {
    tr_term args[] = {x, y};
    return tr_app(c, tr_symbol(c, "pair", 2), args);
}

static tr_term apply(tr_ctx *c, tr_term x, tr_term y) {
    return tr_apply(c, x, &y, 1);
}

static void same(const tr_state *a, const tr_state *b, tr_occ last) {
    CHECK(tr_state_equal(a, b));
    CHECK(tr_state_revision(a) == tr_state_revision(b));
    CHECK(tr_state_grade(a) == tr_state_grade(b));
    for (tr_occ id = 1; id <= last + 1; ++id) {
        tr_term x = 0, y = 0;
        CHECK(tr_state_was_born(a, id) == tr_state_was_born(b, id));
        CHECK(tr_present(a, id, &x) == tr_present(b, id, &y));
        CHECK(x == y);
    }
}

int main(void) {
    tr_ctx *c = tr_ctx_new();
    tr_state *s = tr_state_new(c);
    tr_state_set_born_ledger(s, true);
    tr_state_set_backend(s, TR_BACKEND_VERICORE);
    tr_term l0 = tr_local(c, 0), l1 = tr_local(c, 1);
    tr_term v = tr_bvar(c, 1);
    tr_make seed = {.label = unary(c, "src", tr_lam(c, tr_lam(c, pair(c, pair(c, v, v), l0))))};
    tr_firing start = {.locals = 1, .makes = &seed, .nmakes = 1};
    tr_occ id = 0;
    tr_result ret = {.made = &id};
    CHECK(tr_fire(s, &start, &ret) == TR_ADMITTED && id == 1);
    tr_state *entry = tr_state_clone(s);
    tr_use source = {.pattern = unary(c, "src", tr_lam(c, apply(c, l0, tr_bvar(c, 0)))), .occ = id};
    tr_make dest = {.label = unary(c, "wing", tr_lam(c, apply(c, l0, l1)))};
    tr_firing transfer = {.locals = 2, .reads = &source, .nreads = 1, .makes = &dest, .nmakes = 1};
    tr_verdict asked = tr_admits(s, &transfer, &ret);
    same(s, entry, 1);
    tr_verdict fired = tr_fire(s, &transfer, &ret);
    CHECK(asked == fired);
    if (fired == TR_NO_VERDICT) {
        CHECK(ret.decision_route == TR_DECISION_VERICORE_DECLINED);
        same(s, entry, 1);
        CHECK(!tr_state_was_born(s, 2));
        tr_state_set_backend(s, TR_BACKEND_CHECKED);
        CHECK(tr_fire(s, &transfer, &ret) == TR_ADMITTED && id == 2);
    } else {
        CHECK(fired == TR_ADMITTED && id == 2);
    }
    tr_state_set_backend(entry, TR_BACKEND_CHECKED);
    CHECK(tr_fire(entry, &transfer, &ret) == TR_ADMITTED && id == 2);
    same(s, entry, 2);
    CHECK(tr_vars(s) == 2 && tr_present_count(s) == 2);
    puts(fired == TR_NO_VERDICT ? "strict decline preserved entry; checked retry equals checked direct"
                                : "strict success equals checked direct");
    tr_state_free(entry);
    tr_state_free(s);
    tr_ctx_free(c);
    return 0;
}
