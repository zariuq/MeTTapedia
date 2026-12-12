#ifndef TRANSFORM_CURRICULUM_LESSON_IO_H
#define TRANSFORM_CURRICULUM_LESSON_IO_H

#include "tcalc_engine.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

static inline tr_term read_lesson_with(tr_ctx *ctx, const tc_notations *notations, const char *path) {
    FILE *source = fopen(path, "r");
    if (!source) return TR_NONE;
    char *text = NULL, *line = NULL;
    size_t size = 0, capacity = 0;
    FILE *document = open_memstream(&text, &size);
    if (!document) abort();
    fputs("(lesson\n", document);
    while (getline(&line, &capacity, source) >= 0) {
        char *comment = strchr(line, ';');
        if (comment) *comment = '\0';
        fputs(line, document);
        fputc('\n', document);
    }
    bool read = !ferror(source);
    free(line);
    fclose(source);
    fputs(")", document);
    if (fclose(document) != 0) read = false;
    tr_term lesson = read ? tc_parse_sexpr_n(ctx, notations, text) : TR_NONE;
    free(text);
    return lesson;
}

static inline tr_term read_lesson(tr_ctx *ctx, const char *path) {
    return read_lesson_with(ctx, NULL, path);
}

static inline void seed(tr_state *state, tr_term atom) {
    tr_make make = {.label = atom};
    tr_firing post = {.makes = &make, .nmakes = 1};
    assert(tr_fire(state, &post, NULL) == TR_ADMITTED);
}

static tr_term form(tr_ctx *ctx, const char *head, uint32_t arity, const tr_term *fields) {
    return tr_app(ctx, tr_symbol(ctx, head, arity), fields);
}

static bool is_form(tr_ctx *ctx, tr_term t, const char *head, uint32_t arity) {
    return t != TR_NONE && tr_term_kind(ctx, t) == TR_APP && tr_term_arity(ctx, t) == arity &&
        strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, t)), head) == 0;
}

#endif
