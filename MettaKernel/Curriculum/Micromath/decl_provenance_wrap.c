/* Linker --wrap kernel call recorder for Micromath declaration provenance.
   Intercepts kernel state transitions without modifying upstream sources. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "kernel.h"

static FILE *trace_fp = NULL;
static int wrap_depth = 0;
static bool atexit_registered = false;

static void trace_abort(const char *msg) {
    fprintf(stderr, "decl_provenance_wrap: %s\n", msg);
    _Exit(EXIT_FAILURE);
}

static void trace_close(void) {
    if (!trace_fp) return;
    FILE *fp = trace_fp;
    trace_fp = NULL;
    if (fflush(fp) != 0 || ferror(fp) || fclose(fp) != 0)
        trace_abort("failed to flush or close trace file");
}

static FILE *trace_stream(void) {
    if (trace_fp) return trace_fp;
    const char *path = getenv("MICROMATH_DECL_TRACE");
    if (!path || !*path)
        trace_abort("MICROMATH_DECL_TRACE environment variable is not set");
    trace_fp = fopen(path, "wb");
    if (!trace_fp)
        trace_abort("could not open MICROMATH_DECL_TRACE output file");
    if (!atexit_registered) {
        if (atexit(trace_close) != 0)
            trace_abort("could not register trace_close atexit handler");
        atexit_registered = true;
    }
    const char *phase = getenv("MICROMATH_DECL_PHASE");
    if (!phase || !*phase) phase = "unknown";
    if (fprintf(trace_fp, "PHASE %s\n", phase) < 0)
        trace_abort("failed to write PHASE header");
    return trace_fp;
}

static void require_write(int n) {
    if (n < 0) trace_abort("failed to write trace record");
}

bool __real_init(void);
bool __wrap_init(void) {
    if (wrap_depth > 0) return __real_init();
    FILE *fp = trace_stream();
    ++wrap_depth;
    bool ok = __real_init();
    --wrap_depth;
    if (ok) {
        require_write(fprintf(fp, "INIT %" PRIu64 "\n", get_last_const()));
    }
    return ok;
}

bool __real_load_theorems(FILE *f);
bool __wrap_load_theorems(FILE *f) {
    if (wrap_depth > 0) return __real_load_theorems(f);
    FILE *fp = trace_stream();
    ++wrap_depth;
    bool ok = __real_load_theorems(f);
    --wrap_depth;
    if (ok) {
        Theorem used = get_thm_used_space();
        require_write(fprintf(fp, "LOAD %" PRIu64 " %" PRIu64 "\n",
                              get_last_const(), used));
        for (Theorem t = 0; t < used; ++t) {
            const ThmBody *b = get_thm(t);
            require_write(fprintf(fp, "LOAD_SLOT %" PRIu64 " %" PRIu64 " %" PRIu64
                                  " %" PRIu64 " %" PRIu64 "\n",
                                  t, b->out, b->f, b->x, b->y));
        }
    }
    return ok;
}

Symbol __real_new_node_opaque(void);
Symbol __wrap_new_node_opaque(void) {
    if (wrap_depth > 0) return __real_new_node_opaque();
    FILE *fp = trace_stream();
    Symbol lc_before = get_last_const();
    ++wrap_depth;
    Symbol sym = __real_new_node_opaque();
    --wrap_depth;
    if (sym) {
        require_write(fprintf(fp, "OPAQUE %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                              lc_before, get_last_const(), sym));
    }
    return sym;
}

Symbol __real_new_node_def(Symbol f, Symbol x, Symbol y, Theorem thm_i);
Symbol __wrap_new_node_def(Symbol f, Symbol x, Symbol y, Theorem thm_i) {
    if (wrap_depth > 0) return __real_new_node_def(f, x, y, thm_i);
    FILE *fp = trace_stream();
    Symbol lc_before = get_last_const();
    ThmBody prev = *get_thm(thm_i);
    ++wrap_depth;
    Symbol sym = __real_new_node_def(f, x, y, thm_i);
    --wrap_depth;
    if (sym) {
        require_write(fprintf(fp, "DEFINE %" PRIu64 " %" PRIu64 " %" PRIu64
                              " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
                              " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                              lc_before, get_last_const(), sym, f, x, y, thm_i,
                              prev.out, prev.f, prev.x, prev.y));
    }
    return sym;
}

bool __real__set_thm(Symbol out, Symbol f, Symbol x, Symbol y, Theorem thm_i);
bool __wrap__set_thm(Symbol out, Symbol f, Symbol x, Symbol y, Theorem thm_i) {
    if (wrap_depth > 0) return __real__set_thm(out, f, x, y, thm_i);
    FILE *fp = trace_stream();
    Symbol lc_before = get_last_const();
    ThmBody prev = *get_thm(thm_i);
    ++wrap_depth;
    bool ok = __real__set_thm(out, f, x, y, thm_i);
    --wrap_depth;
    if (ok) {
        require_write(fprintf(fp, "GRANT %" PRIu64 " %" PRIu64 " %" PRIu64
                              " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
                              " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                              lc_before, get_last_const(), out, f, x, y, thm_i,
                              prev.out, prev.f, prev.x, prev.y));
    }
    return ok;
}

#define WRAP_PROJ(fn, tag)                                                        \
    bool __real_##fn(Symbol x, Symbol y, Theorem thm_i);                          \
    bool __wrap_##fn(Symbol x, Symbol y, Theorem thm_i) {                         \
        if (wrap_depth > 0) return __real_##fn(x, y, thm_i);                      \
        FILE *fp = trace_stream();                                                \
        Symbol lc_before = get_last_const();                                      \
        ThmBody prev = *get_thm(thm_i);                                           \
        ++wrap_depth;                                                             \
        bool ok = __real_##fn(x, y, thm_i);                                       \
        --wrap_depth;                                                             \
        if (ok) {                                                                 \
            require_write(fprintf(fp, tag " %" PRIu64 " %" PRIu64 " %" PRIu64     \
                                  " %" PRIu64 " %" PRIu64                         \
                                  " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", \
                                  lc_before, get_last_const(), x, y, thm_i,       \
                                  prev.out, prev.f, prev.x, prev.y));             \
        }                                                                         \
        return ok;                                                                \
    }

WRAP_PROJ(rule_proj1, "PROJ1")
WRAP_PROJ(rule_proj2, "PROJ2")

bool __real_rule_refl(Symbol a, Theorem thm_i);
bool __wrap_rule_refl(Symbol a, Theorem thm_i) {
    if (wrap_depth > 0) return __real_rule_refl(a, thm_i);
    FILE *fp = trace_stream();
    Symbol lc_before = get_last_const();
    ThmBody prev = *get_thm(thm_i);
    ++wrap_depth;
    bool ok = __real_rule_refl(a, thm_i);
    --wrap_depth;
    if (ok) {
        require_write(fprintf(fp, "REFL %" PRIu64 " %" PRIu64 " %" PRIu64
                              " %" PRIu64
                              " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                              lc_before, get_last_const(), a, thm_i,
                              prev.out, prev.f, prev.x, prev.y));
    }
    return ok;
}

#define WRAP_SUB(fn, tag)                                                         \
    bool __real_##fn(Theorem m, Theorem u, Theorem v, Theorem x, Theorem dest);   \
    bool __wrap_##fn(Theorem m, Theorem u, Theorem v, Theorem x, Theorem dest) {  \
        if (wrap_depth > 0) return __real_##fn(m, u, v, x, dest);                 \
        FILE *fp = trace_stream();                                                \
        Symbol lc_before = get_last_const();                                      \
        ThmBody prev = *get_thm(dest);                                            \
        ++wrap_depth;                                                             \
        bool ok = __real_##fn(m, u, v, x, dest);                                  \
        --wrap_depth;                                                             \
        if (ok) {                                                                 \
            const ThmBody *res = get_thm(dest);                                   \
            require_write(fprintf(fp, tag " %" PRIu64 " %" PRIu64                 \
                                  " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 \
                                  " %" PRIu64                                     \
                                  " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 \
                                  " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", \
                                  lc_before, get_last_const(),                    \
                                  m, u, v, x, dest,                               \
                                  res->out, res->f, res->x, res->y,               \
                                  prev.out, prev.f, prev.x, prev.y));             \
        }                                                                         \
        return ok;                                                                \
    }

WRAP_SUB(rule_substitute1, "SUB1")
WRAP_SUB(rule_substitute2, "SUB2")
