/* Compare the loan with scalar coordinate reads, including empty and shared
 * expressions. After source growth a caller acquires a new loan. */
#include "tcalc_core.h"

#include <assert.h>
#include <stdio.h>

static void check_word(const TcTerms *terms, TcTerm term, const TcTerm *expected,
                       uint32_t width) {
    uint32_t count = UINT32_MAX;
    const TcTerm *word = tc_expression_items(terms, term, &count);
    assert(count == width && (width == 0u ? word == NULL : word != NULL));
    for (uint32_t i = 0; i < count; ++i)
        assert(word[i] == expected[i] && word[i] == tc_item(terms, term, i));
}

int main(void) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcTerm empty = tc_expression(terms, NULL, 0);
    TcTerm leaf = tc_symbol(terms, "part", 4);
    TcTerm scalar = tc_integer(terms, 32768);
    assert(empty && leaf && scalar);
    TcTerm kids[] = {leaf, empty, scalar, empty};
    TcTerm shared = tc_expression(terms, kids, 4u);
    assert(shared);
    enum { N = 257 };
    TcTerm wide[N];
    for (size_t i = 0; i < N; ++i) wide[i] = i % 2 ? shared : empty;
    TcTerm root = tc_expression(terms, wide, N);
    assert(root);
    check_word(terms, empty, NULL, 0);
    check_word(terms, shared, kids, 4u);
    check_word(terms, root, wide, N);

    /* No pointer from an earlier read is used across these writes. */
    for (int64_t n = 0; n < 4096; ++n) {
        TcTerm value = tc_integer(terms, n);
        TcTerm pair[] = {leaf, value, root};
        assert(value && tc_expression(terms, pair, 3u));
    }
    check_word(terms, empty, NULL, 0);
    check_word(terms, shared, kids, 4u);
    check_word(terms, root, wide, N);
    tc_terms_free(terms);
    puts("Empty, shared and wide tcalc child loans agree before and after fresh acquisition.");
    return 0;
}
