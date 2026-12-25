/*
 * Self-contained C11 CDCL SAT solver with 2-watched literals, 1-UIP learning,
 * VSIDS activity heuristic, Luby restarts, phase saving, and optional RUP
 * (Reverse Unit Propagation) UNSAT proof output.
 *
 * Usage:
 *   cdcl_rup <input.cnf> [--proof <out.rup>] [--timeout <sec>] [--seed <int>]
 *
 * Exit codes:
 *   10 = SAT   (prints "s SATISFIABLE" and "v l1 l2 ... 0")
 *   20 = UNSAT (prints "s UNSATISFIABLE", writes RUP proof if --proof given)
 *    0 = UNKNOWN (timeout)
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include <time.h>
#include <math.h>

typedef struct {
    int *lits;
    int len;
    int cap;
    bool learnt;
    float act;
} Clause;

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static void iv_push(IntVec *v, int x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->len++] = x;
}

typedef struct {
    int nvars;
    Clause *clauses;
    int nclauses;
    int ccap;

    IntVec *watches;   /* indexed by lit2idx(lit): 0..2*nvars-1 */
    int8_t *assign;    /* 1..nvars: 0=unassigned, 1=true, -1=false */
    int8_t *saved_phase;
    int *level;        /* decision level per var */
    int *reason;       /* clause index or -1 */

    int *trail;
    int trail_len;
    int *trail_lim;
    int dlevel;
    int qhead;

    double *activity;
    double var_inc;
    bool *seen;
    int *learnt_buf;
    int learnt_len;

    FILE *proof_fp;
    bool unsat_init;
    double deadline_s;
    uint64_t rng_state;
    uint64_t conflicts;
    uint64_t propagations;
} Solver;

static inline int lit_var(int lit) { return lit > 0 ? lit : -lit; }
static inline int lit_idx(int lit) { return lit > 0 ? (2 * (lit - 1)) : (2 * (-lit - 1) + 1); }

static inline int lit_val(const Solver *S, int lit) {
    int v = S->assign[lit_var(lit)];
    return lit > 0 ? v : -v;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void solver_init(Solver *S, int nvars, FILE *proof_fp, double timeout_s, uint64_t seed) {
    memset(S, 0, sizeof(*S));
    S->nvars = nvars;
    S->watches = (IntVec *)calloc((size_t)(2 * nvars + 2), sizeof(IntVec));
    S->assign = (int8_t *)calloc((size_t)(nvars + 1), sizeof(int8_t));
    S->saved_phase = (int8_t *)calloc((size_t)(nvars + 1), sizeof(int8_t));
    S->level = (int *)calloc((size_t)(nvars + 1), sizeof(int));
    S->reason = (int *)malloc((size_t)(nvars + 1) * sizeof(int));
    S->trail = (int *)malloc((size_t)(nvars + 2) * sizeof(int));
    S->trail_lim = (int *)malloc((size_t)(nvars + 2) * sizeof(int));
    S->activity = (double *)calloc((size_t)(nvars + 1), sizeof(double));
    S->seen = (bool *)calloc((size_t)(nvars + 1), sizeof(bool));
    S->learnt_buf = (int *)malloc((size_t)(nvars + 2) * sizeof(int));
    for (int i = 1; i <= nvars; i++) {
        S->reason[i] = -1;
        S->saved_phase[i] = -1;
    }
    S->var_inc = 1.0;
    S->proof_fp = proof_fp;
    S->deadline_s = timeout_s > 0 ? (now_sec() + timeout_s) : 0.0;
    S->rng_state = seed ? seed : 0x9e3779b97f4a7c15ULL;
}

static uint64_t xorshift64(Solver *S) {
    uint64_t x = S->rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    S->rng_state = x;
    return x;
}

static void bump_var(Solver *S, int v) {
    S->activity[v] += S->var_inc;
    if (S->activity[v] > 1e100) {
        for (int i = 1; i <= S->nvars; i++) S->activity[i] *= 1e-100;
        S->var_inc *= 1e-100;
    }
}

static bool enqueue(Solver *S, int lit, int reason) {
    int val = lit_val(S, lit);
    if (val == 1) return true;
    if (val == -1) return false;
    int v = lit_var(lit);
    S->assign[v] = lit > 0 ? 1 : -1;
    S->saved_phase[v] = S->assign[v];
    S->level[v] = S->dlevel;
    S->reason[v] = reason;
    S->trail[S->trail_len++] = lit;
    return true;
}

static int add_clause(Solver *S, const int *lits, int len, bool learnt) {
    if (len == 0) {
        S->unsat_init = true;
        return -1;
    }
    if (len == 1) {
        if (!enqueue(S, lits[0], -1)) S->unsat_init = true;
        return -1;
    }
    if (S->nclauses == S->ccap) {
        S->ccap = S->ccap ? S->ccap * 2 : 1024;
        S->clauses = (Clause *)realloc(S->clauses, (size_t)S->ccap * sizeof(Clause));
    }
    int cid = S->nclauses++;
    Clause *c = &S->clauses[cid];
    c->lits = (int *)malloc((size_t)len * sizeof(int));
    memcpy(c->lits, lits, (size_t)len * sizeof(int));
    c->len = len;
    c->cap = len;
    c->learnt = learnt;
    c->act = 0.0f;
    iv_push(&S->watches[lit_idx(-lits[0])], cid);
    iv_push(&S->watches[lit_idx(-lits[1])], cid);
    return cid;
}

static void emit_rup(Solver *S, const int *lits, int len) {
    if (!S->proof_fp) return;
    for (int i = 0; i < len; i++) fprintf(S->proof_fp, "%d ", lits[i]);
    fprintf(S->proof_fp, "0\n");
}

static int propagate(Solver *S) {
    while (S->qhead < S->trail_len) {
        int p = S->trail[S->qhead++];
        S->propagations++;
        IntVec *ws = &S->watches[lit_idx(p)];
        int i = 0, j = 0;
        while (i < ws->len) {
            int cid = ws->data[i];
            Clause *c = &S->clauses[cid];
            int false_lit = -p;
            if (c->lits[0] == false_lit) {
                c->lits[0] = c->lits[1];
                c->lits[1] = false_lit;
            }
            int first = c->lits[0];
            if (lit_val(S, first) == 1) {
                ws->data[j++] = cid;
                i++;
                continue;
            }
            bool found = false;
            for (int k = 2; k < c->len; k++) {
                if (lit_val(S, c->lits[k]) != -1) {
                    c->lits[1] = c->lits[k];
                    c->lits[k] = false_lit;
                    iv_push(&S->watches[lit_idx(-c->lits[1])], cid);
                    found = true;
                    break;
                }
            }
            if (found) {
                i++;
                continue;
            }
            ws->data[j++] = cid;
            i++;
            if (lit_val(S, first) == -1) {
                while (i < ws->len) ws->data[j++] = ws->data[i++];
                ws->len = j;
                S->qhead = S->trail_len;
                return cid;
            } else {
                enqueue(S, first, cid);
            }
        }
        ws->len = j;
    }
    return -1;
}

static void cancel_until(Solver *S, int target_level) {
    if (S->dlevel <= target_level) return;
    int lim = S->trail_lim[target_level];
    for (int i = S->trail_len - 1; i >= lim; i--) {
        int v = lit_var(S->trail[i]);
        S->assign[v] = 0;
        S->reason[v] = -1;
    }
    S->trail_len = lim;
    S->qhead = lim;
    S->dlevel = target_level;
}

static int analyze(Solver *S, int confl_cid) {
    int path_c = 0;
    int p = 0;
    int idx = S->trail_len - 1;
    S->learnt_len = 1; /* slot 0 reserved for 1-UIP */

    do {
        Clause *c = &S->clauses[confl_cid];
        int start = (p == 0) ? 0 : 1;
        for (int i = start; i < c->len; i++) {
            int q = c->lits[i];
            int v = lit_var(q);
            if (!S->seen[v] && S->level[v] > 0) {
                bump_var(S, v);
                S->seen[v] = true;
                if (S->level[v] >= S->dlevel) {
                    path_c++;
                } else {
                    S->learnt_buf[S->learnt_len++] = q;
                }
            }
        }
        while (!S->seen[lit_var(S->trail[idx])]) idx--;
        p = S->trail[idx--];
        confl_cid = S->reason[lit_var(p)];
        S->seen[lit_var(p)] = false;
        path_c--;
    } while (path_c > 0);

    S->learnt_buf[0] = -p;

    int bt_level = 0;
    if (S->learnt_len > 1) {
        int max_i = 1;
        for (int i = 2; i < S->learnt_len; i++) {
            if (S->level[lit_var(S->learnt_buf[i])] > S->level[lit_var(S->learnt_buf[max_i])]) {
                max_i = i;
            }
        }
        int tmp = S->learnt_buf[1];
        S->learnt_buf[1] = S->learnt_buf[max_i];
        S->learnt_buf[max_i] = tmp;
        bt_level = S->level[lit_var(S->learnt_buf[1])];
    }

    for (int i = 1; i < S->learnt_len; i++) S->seen[lit_var(S->learnt_buf[i])] = false;
    S->var_inc *= (1.0 / 0.95);
    return bt_level;
}

static uint64_t luby(uint64_t i) {
    uint64_t size = 1, seq = 0;
    while (size < i + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        i = i % size;
    }
    return 1ULL << seq;
}

static int pick_branch_var(Solver *S) {
    /* 2% random exploration with seed for unseen-seed diversity */
    if ((xorshift64(S) & 63ULL) == 0) {
        int start = (int)(xorshift64(S) % (uint64_t)S->nvars) + 1;
        for (int k = 0; k < S->nvars; k++) {
            int v = ((start - 1 + k) % S->nvars) + 1;
            if (S->assign[v] == 0) return v;
        }
    }
    int best = 0;
    double best_act = -1.0;
    for (int v = 1; v <= S->nvars; v++) {
        if (S->assign[v] == 0 && S->activity[v] > best_act) {
            best_act = S->activity[v];
            best = v;
        }
    }
    return best;
}

static int solve(Solver *S) {
    if (S->unsat_init) {
        emit_rup(S, NULL, 0);
        return 20;
    }
    uint64_t restart_idx = 0;
    uint64_t next_restart = 64 * luby(restart_idx);
    uint64_t confl_since_restart = 0;

    for (;;) {
        int confl = propagate(S);
        if (confl != -1) {
            S->conflicts++;
            confl_since_restart++;
            if (S->dlevel == 0) {
                emit_rup(S, NULL, 0);
                return 20;
            }
            int bt = analyze(S, confl);
            emit_rup(S, S->learnt_buf, S->learnt_len);
            cancel_until(S, bt);
            if (S->learnt_len == 1) {
                if (!enqueue(S, S->learnt_buf[0], -1)) {
                    emit_rup(S, NULL, 0);
                    return 20;
                }
            } else {
                int cid = add_clause(S, S->learnt_buf, S->learnt_len, true);
                enqueue(S, S->learnt_buf[0], cid);
            }
        } else {
            if ((S->conflicts & 255ULL) == 0 && S->deadline_s > 0.0 && now_sec() >= S->deadline_s) {
                return 0;
            }
            if (confl_since_restart >= next_restart) {
                cancel_until(S, 0);
                confl_since_restart = 0;
                restart_idx++;
                next_restart = 64 * luby(restart_idx);
            }
            int next_v = pick_branch_var(S);
            if (next_v == 0) return 10;
            S->trail_lim[S->dlevel++] = S->trail_len;
            int lit = (S->saved_phase[next_v] > 0) ? next_v : -next_v;
            enqueue(S, lit, -1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cnf> [--proof <rup>] [--timeout <sec>] [--seed <int>]\n", argv[0]);
        return 2;
    }
    const char *cnf_path = argv[1];
    const char *proof_path = NULL;
    double timeout_s = 0.0;
    uint64_t seed = 1;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--proof") == 0 && i + 1 < argc) proof_path = argv[++i];
        else if (strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) timeout_s = atof(argv[++i]);
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) seed = strtoull(argv[++i], NULL, 10);
    }

    FILE *fp = fopen(cnf_path, "r");
    if (!fp) { perror("fopen cnf"); return 2; }
    FILE *pfp = proof_path ? fopen(proof_path, "w") : NULL;

    int nvars = 0, ncls = 0;
    char line[4096];
    int *buf = NULL;
    int bcap = 256;
    buf = (int *)malloc((size_t)bcap * sizeof(int));
    int blen = 0;

    Solver S;
    bool inited = false;
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == 'c') continue;
        if (line[0] == 'p') {
            if (sscanf(line, "p cnf %d %d", &nvars, &ncls) == 2) {
                solver_init(&S, nvars > 0 ? nvars : 1, pfp, timeout_s, seed);
                inited = true;
            }
            continue;
        }
        if (!inited) continue;
        char *p = line;
        while (*p) {
            while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
            if (!*p) break;
            char *end = NULL;
            long x = strtol(p, &end, 10);
            if (end == p) break;
            p = end;
            if (x == 0) {
                /* Deduplicate & skip tautologies */
                bool taut = false;
                int w = 0;
                for (int i = 0; i < blen && !taut; i++) {
                    bool dup = false;
                    for (int j = 0; j < w; j++) {
                        if (buf[j] == buf[i]) { dup = true; break; }
                        if (buf[j] == -buf[i]) { taut = true; break; }
                    }
                    if (!dup && !taut) buf[w++] = buf[i];
                }
                if (!taut) add_clause(&S, buf, w, false);
                blen = 0;
            } else {
                if (blen == bcap) {
                    bcap *= 2;
                    buf = (int *)realloc(buf, (size_t)bcap * sizeof(int));
                }
                buf[blen++] = (int)x;
            }
        }
    }
    fclose(fp);
    if (!inited) {
        solver_init(&S, 1, pfp, timeout_s, seed);
    }

    int rc = solve(&S);
    if (pfp) fclose(pfp);
    if (rc == 10) {
        printf("s SATISFIABLE\nv");
        for (int v = 1; v <= S.nvars; v++) printf(" %d", S.assign[v] > 0 ? v : -v);
        printf(" 0\n");
    } else if (rc == 20) {
        printf("s UNSATISFIABLE\n");
    } else {
        printf("s UNKNOWN\n");
    }
    printf("c conflicts=%llu propagations=%llu\n",
           (unsigned long long)S.conflicts, (unsigned long long)S.propagations);
    return rc;
}
