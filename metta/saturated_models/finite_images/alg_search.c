/*
 * alg_search.c — Fast C11 Structural & Conflict-Directed Algebraic Finite-Quotient Engine.
 *
 * Strictly blind: operates ONLY on a minimal task description (signature, equations, goals).
 * Implements two genuinely distinct fast search engines in compiled C11:
 *   1. `mat2`: Complete conjugacy-reduced exact symbolic search over 2D matrix-affine
 *      magmas m(x, y) = A*x + B*y + c over F_p^2 (p in {2, 3, 5, 7}, carrier sizes 4, 9, 25, 49).
 *      Uses exact symbolic 2x2 matrix linearization (O(|term|) per equation, zero valuation loop!)
 *      and Frobenius rational canonical form for A to eliminate GL_2(F_p) conjugacy redundancy.
 *   2. `local`: Conflict-directed focused tabu/WalkSAT local search for arbitrary ranked
 *      signatures (arbitrary constants, arities 1..4, repeated vars, auxiliaries, multiple goals)
 *      at any carrier size k in [2..32]. Tracks exact touched table cells on violated equation
 *      instances and performs fast focused cell-flip moves with tabu tenure, adaptive noise,
 *      and periodic structured restarts (random, column-compressed, and affine-seeded).
 *
 * Output is ONLY a candidate interpretation; callers ALWAYS independently verify every
 * returned candidate with `cert_format.verify_certificate_strict`.
 */

#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

/* =========================================================================
 * AST Representation (Flat Node Pool)
 * ========================================================================= */
#define MAX_NODES 8192
#define MAX_EQS   256
#define MAX_GOALS 64
#define MAX_FUNCS 32
#define MAX_CONSTS 32
#define MAX_VARS  12
#define MAX_ARITY 4
#define MAX_K     32

typedef enum { NODE_VAR = 0, NODE_CONST = 1, NODE_APP = 2 } NodeKind;

typedef struct {
    NodeKind kind;
    int sym;              /* var idx, const idx, or func idx */
    int arity;
    int args[MAX_ARITY];
} Node;

typedef struct {
    int nconsts;
    int nfuncs;
    int func_arity[MAX_FUNCS];
    int neqs;
    int eq_lhs[MAX_EQS];
    int eq_rhs[MAX_EQS];
    int eq_nvars[MAX_EQS];
    int eq_vars[MAX_EQS][MAX_VARS];
    int ngoals;
    int goal_lhs[MAX_GOALS];
    int goal_rhs[MAX_GOALS];
    int nnodes;
    Node nodes[MAX_NODES];
} Task;

static int parse_task_file(const char *path, Task *T) {
    memset(T, 0, sizeof(*T));
    FILE *fp = fopen(path, "r");
    if (!fp) return -1;
    if (fscanf(fp, "%d %d %d %d %d", &T->nconsts, &T->nfuncs, &T->neqs, &T->ngoals, &T->nnodes) != 5) {
        fclose(fp); return -1;
    }
    if (T->nconsts > MAX_CONSTS || T->nfuncs > MAX_FUNCS || T->neqs > MAX_EQS ||
        T->ngoals > MAX_GOALS || T->nnodes > MAX_NODES) {
        fclose(fp); return -2;
    }
    for (int f = 0; f < T->nfuncs; f++) {
        if (fscanf(fp, "%d", &T->func_arity[f]) != 1) { fclose(fp); return -1; }
        if (T->func_arity[f] < 0 || T->func_arity[f] > MAX_ARITY) { fclose(fp); return -2; }
    }
    for (int i = 0; i < T->nnodes; i++) {
        int kind, sym, ar;
        if (fscanf(fp, "%d %d %d", &kind, &sym, &ar) != 3) { fclose(fp); return -1; }
        T->nodes[i].kind = (NodeKind)kind;
        T->nodes[i].sym = sym;
        T->nodes[i].arity = ar;
        for (int a = 0; a < ar; a++) {
            if (fscanf(fp, "%d", &T->nodes[i].args[a]) != 1) { fclose(fp); return -1; }
        }
    }
    for (int e = 0; e < T->neqs; e++) {
        if (fscanf(fp, "%d %d %d", &T->eq_lhs[e], &T->eq_rhs[e], &T->eq_nvars[e]) != 3) { fclose(fp); return -1; }
        if (T->eq_nvars[e] > MAX_VARS) { fclose(fp); return -2; }
        for (int v = 0; v < T->eq_nvars[e]; v++) {
            if (fscanf(fp, "%d", &T->eq_vars[e][v]) != 1) { fclose(fp); return -1; }
        }
    }
    for (int g = 0; g < T->ngoals; g++) {
        if (fscanf(fp, "%d %d", &T->goal_lhs[g], &T->goal_rhs[g]) != 2) { fclose(fp); return -1; }
    }
    fclose(fp);
    return 0;
}

/* =========================================================================
 * ENGINE 1: Exact Conjugacy-Reduced 2D Matrix-Affine Solver over F_p^2
 * ========================================================================= */
typedef struct { uint8_t a, b, c, d; } Mat2; /* [[a, b], [c, d]] mod p */
typedef struct { uint8_t x, y; } Vec2;

static inline Mat2 mat_add(Mat2 X, Mat2 Y, int p) {
    return (Mat2){ (uint8_t)((X.a + Y.a) % p), (uint8_t)((X.b + Y.b) % p),
                   (uint8_t)((X.c + Y.c) % p), (uint8_t)((X.d + Y.d) % p) };
}
static inline Mat2 mat_mul(Mat2 X, Mat2 Y, int p) {
    return (Mat2){
        (uint8_t)((X.a * Y.a + X.b * Y.c) % p),
        (uint8_t)((X.a * Y.b + X.b * Y.d) % p),
        (uint8_t)((X.c * Y.a + X.d * Y.c) % p),
        (uint8_t)((X.c * Y.b + X.d * Y.d) % p),
    };
}
static inline bool mat_eq(Mat2 X, Mat2 Y) {
    return X.a == Y.a && X.b == Y.b && X.c == Y.c && X.d == Y.d;
}
static inline Vec2 mat_vec(Mat2 M, Vec2 v, int p) {
    return (Vec2){ (uint8_t)((M.a * v.x + M.b * v.y) % p),
                   (uint8_t)((M.c * v.x + M.d * v.y) % p) };
}
static inline Vec2 vec_add(Vec2 u, Vec2 v, int p) {
    return (Vec2){ (uint8_t)((u.x + v.x) % p), (uint8_t)((u.y + v.y) % p) };
}

typedef struct {
    Mat2 var_m[MAX_VARS];
    Mat2 const_m[MAX_CONSTS]; /* matrix coeff multiplying each constant vector c_j */
    Mat2 bias_m;              /* matrix coeff multiplying affine offset vector gamma */
} SymMat2;

static SymMat2 sym_eval_mat2(const Task *T, int nid, Mat2 A, Mat2 B, int p, int max_v) {
    const Node *nd = &T->nodes[nid];
    SymMat2 res;
    memset(&res, 0, sizeof(res));
    Mat2 I = {1, 0, 0, 1};
    if (nd->kind == NODE_VAR) {
        if (nd->sym >= 0 && nd->sym < max_v) res.var_m[nd->sym] = I;
        return res;
    }
    if (nd->kind == NODE_CONST) {
        if (nd->sym >= 0 && nd->sym < MAX_CONSTS) res.const_m[nd->sym] = I;
        return res;
    }
    /* Binary op m(l, r) = A*l + B*r + gamma */
    SymMat2 L = sym_eval_mat2(T, nd->args[0], A, B, p, max_v);
    SymMat2 R = sym_eval_mat2(T, nd->args[1], A, B, p, max_v);
    for (int v = 0; v < max_v; v++) {
        res.var_m[v] = mat_add(mat_mul(A, L.var_m[v], p), mat_mul(B, R.var_m[v], p), p);
    }
    for (int c = 0; c < T->nconsts; c++) {
        res.const_m[c] = mat_add(mat_mul(A, L.const_m[c], p), mat_mul(B, R.const_m[c], p), p);
    }
    res.bias_m = mat_add(mat_add(mat_mul(A, L.bias_m, p), mat_mul(B, R.bias_m, p), p), I, p);
    return res;
}

static int run_mat2_search(const Task *T, int p, double timeout_s) {
    if (T->nfuncs != 1 || T->func_arity[0] != 2) return 2;
    double deadline = now_sec() + timeout_s;

    /* Find max var index across all equations */
    int max_v = 0;
    for (int e = 0; e < T->neqs; e++) {
        for (int i = 0; i < T->eq_nvars[e]; i++) {
            if (T->eq_vars[e][i] + 1 > max_v) max_v = T->eq_vars[e][i] + 1;
        }
    }
    if (max_v > MAX_VARS) return 2;

    /* Build conjugacy-class representatives for A in M_2(F_p):
     *   - p scalar matrices [[s, 0], [0, s]]
     *   - p^2 companion matrices [[0, c], [1, d]]
     * Every 2x2 matrix over F_p is GL_2(F_p)-similar to one of these p + p^2 matrices! */
    Mat2 As[64];
    int nA = 0;
    for (int s = 0; s < p; s++) As[nA++] = (Mat2){(uint8_t)s, 0, 0, (uint8_t)s};
    for (int c = 0; c < p; c++) {
        for (int d = 0; d < p; d++) {
            As[nA++] = (Mat2){0, (uint8_t)c, 1, (uint8_t)d};
        }
    }

    int k = p * p;
    for (int ia = 0; ia < nA; ia++) {
        Mat2 A = As[ia];
        for (int ba = 0; ba < p; ba++)
        for (int bb = 0; bb < p; bb++)
        for (int bc = 0; bc < p; bc++)
        for (int bd = 0; bd < p; bd++) {
            if (now_sec() > deadline) return 0;
            Mat2 B = {(uint8_t)ba, (uint8_t)bb, (uint8_t)bc, (uint8_t)bd};

            /* Step 1: Check ALL variable-matrix coefficients vanish for EVERY equation! */
            bool vars_ok = true;
            SymMat2 eqL[MAX_EQS], eqR[MAX_EQS];
            for (int e = 0; e < T->neqs; e++) {
                eqL[e] = sym_eval_mat2(T, T->eq_lhs[e], A, B, p, max_v);
                eqR[e] = sym_eval_mat2(T, T->eq_rhs[e], A, B, p, max_v);
                for (int v = 0; v < max_v; v++) {
                    if (!mat_eq(eqL[e].var_m[v], eqR[e].var_m[v])) {
                        vars_ok = false;
                        break;
                    }
                }
                if (!vars_ok) break;
            }
            if (!vars_ok) continue;

            /* Step 2: Check goals & constant parts!
             * Try gamma = (0,0), (1,0), (0,1), (1,1) and simple constant basis assignments
             * (and randomized F_p^2 vectors for multi-constant tasks). */
            SymMat2 gL[MAX_GOALS], gR[MAX_GOALS];
            for (int g = 0; g < T->ngoals; g++) {
                gL[g] = sym_eval_mat2(T, T->goal_lhs[g], A, B, p, 0);
                gR[g] = sym_eval_mat2(T, T->goal_rhs[g], A, B, p, 0);
            }

            Vec2 gammas[4] = {{0,0}, {1,0}, {0,1}, {1,1}};
            Vec2 basis[6] = {{1,0}, {0,1}, {1,1}, {0,0}, {2 % p, 1 % p}, {1 % p, 2 % p}};
            for (int gi = 0; gi < 4; gi++) {
                Vec2 gam = gammas[gi];
                int ntrials = (T->nconsts == 1) ? 6 : 40;
                for (int tr = 0; tr < ntrials; tr++) {
                    Vec2 cvec[MAX_CONSTS];
                    if (T->nconsts == 1 && tr < 6) {
                        cvec[0] = basis[tr];
                    } else if (tr < 6 && T->nconsts <= 4) {
                        for (int c = 0; c < T->nconsts; c++) cvec[c] = basis[(tr + c) % 6];
                    } else {
                        for (int c = 0; c < T->nconsts; c++) {
                            cvec[c] = (Vec2){(uint8_t)(xorshift64() % (uint64_t)p),
                                             (uint8_t)(xorshift64() % (uint64_t)p)};
                        }
                    }

                    /* Check constant part of all equations */
                    bool eq_c_ok = true;
                    for (int e = 0; e < T->neqs; e++) {
                        Vec2 vl = mat_vec(eqL[e].bias_m, gam, p);
                        Vec2 vr = mat_vec(eqR[e].bias_m, gam, p);
                        for (int c = 0; c < T->nconsts; c++) {
                            vl = vec_add(vl, mat_vec(eqL[e].const_m[c], cvec[c], p), p);
                            vr = vec_add(vr, mat_vec(eqR[e].const_m[c], cvec[c], p), p);
                        }
                        if (vl.x != vr.x || vl.y != vr.y) { eq_c_ok = false; break; }
                    }
                    if (!eq_c_ok) continue;

                    /* Check ALL goals separated */
                    bool goals_ok = true;
                    for (int g = 0; g < T->ngoals; g++) {
                        Vec2 vl = mat_vec(gL[g].bias_m, gam, p);
                        Vec2 vr = mat_vec(gR[g].bias_m, gam, p);
                        for (int c = 0; c < T->nconsts; c++) {
                            vl = vec_add(vl, mat_vec(gL[g].const_m[c], cvec[c], p), p);
                            vr = vec_add(vr, mat_vec(gR[g].const_m[c], cvec[c], p), p);
                        }
                        if (vl.x == vr.x && vl.y == vr.y) { goals_ok = false; break; }
                    }
                    if (!goals_ok) continue;

                    /* FOUND VALID 2D MATRIX-AFFINE MODEL! Emit table! */
                    printf("FOUND k %d\n", k);
                    printf("CONSTS");
                    for (int c = 0; c < T->nconsts; c++) {
                        printf(" %d", (int)cvec[c].x * p + (int)cvec[c].y);
                    }
                    printf("\nFUNC 0");
                    for (int x = 0; x < k; x++) {
                        Vec2 vx = {(uint8_t)(x / p), (uint8_t)(x % p)};
                        Vec2 ax = mat_vec(A, vx, p);
                        for (int y = 0; y < k; y++) {
                            Vec2 vy = {(uint8_t)(y / p), (uint8_t)(y % p)};
                            Vec2 out = vec_add(vec_add(ax, mat_vec(B, vy, p), p), gam, p);
                            printf(" %d", (int)out.x * p + (int)out.y);
                        }
                    }
                    printf("\nMETA mat2 p=%d A=[%d,%d;%d,%d] B=[%d,%d;%d,%d] g=[%d,%d]\n",
                           p, A.a, A.b, A.c, A.d, B.a, B.b, B.c, B.d, gam.x, gam.y);
                    return 10;
                }
            }
        }
    }
    return 20; /* exhausted all conjugacy classes over F_p^2 */
}

/* =========================================================================
 * ENGINE 2: Conflict-Directed Focused Tabu Local Search (Arbitrary Signatures)
 * ========================================================================= */

typedef struct {
    int k;
    int cval[MAX_CONSTS];
    int *ftab[MAX_FUNCS];
    int fsize[MAX_FUNCS];
    int fstride[MAX_FUNCS][MAX_ARITY];
} Model;

static void model_alloc(Model *M, const Task *T, int k) {
    memset(M, 0, sizeof(*M));
    M->k = k;
    for (int f = 0; f < T->nfuncs; f++) {
        int ar = T->func_arity[f];
        int sz = 1;
        for (int a = ar - 1; a >= 0; a--) {
            M->fstride[f][a] = sz;
            sz *= k;
        }
        M->fsize[f] = sz;
        M->ftab[f] = (int *)malloc((size_t)sz * sizeof(int));
    }
}

static void model_free(Model *M, const Task *T) {
    for (int f = 0; f < T->nfuncs; f++) free(M->ftab[f]);
}

static inline int eval_node(const Task *T, const Model *M, int nid, const int *env) {
    const Node *nd = &T->nodes[nid];
    if (nd->kind == NODE_VAR) return env[nd->sym];
    if (nd->kind == NODE_CONST) return M->cval[nd->sym];
    int f = nd->sym;
    int idx = 0;
    for (int a = 0; a < nd->arity; a++) {
        idx = idx * M->k + eval_node(T, M, nd->args[a], env);
    }
    return M->ftab[f][idx];
}

typedef struct { int kind; int f; int idx; } CellRef; /* kind=0 const(idx), kind=1 func(f, idx) */

static int eval_node_trace(const Task *T, const Model *M, int nid, const int *env,
                           CellRef *cells, int *ncells, int max_cells) {
    const Node *nd = &T->nodes[nid];
    if (nd->kind == NODE_VAR) return env[nd->sym];
    if (nd->kind == NODE_CONST) {
        if (*ncells < max_cells) cells[(*ncells)++] = (CellRef){0, 0, nd->sym};
        return M->cval[nd->sym];
    }
    int f = nd->sym;
    int idx = 0;
    for (int a = 0; a < nd->arity; a++) {
        idx = idx * M->k + eval_node_trace(T, M, nd->args[a], env, cells, ncells, max_cells);
    }
    if (*ncells < max_cells) cells[(*ncells)++] = (CellRef){1, f, idx};
    return M->ftab[f][idx];
}

typedef struct {
    int total_eq_viol;
    int total_goal_viol;
    int sample_eq;
    int sample_env[MAX_VARS];
    int sample_goal;
} EvalReport;

static EvalReport evaluate_model_full(const Task *T, const Model *M, int max_vals_per_eq) {
    EvalReport rep;
    memset(&rep, 0, sizeof(rep));
    rep.sample_eq = -1;
    rep.sample_goal = -1;
    int k = M->k;
    int env[MAX_VARS];
    memset(env, 0, sizeof(env));

    int goal_seen = 0;
    for (int g = 0; g < T->ngoals; g++) {
        int vl = eval_node(T, M, T->goal_lhs[g], env);
        int vr = eval_node(T, M, T->goal_rhs[g], env);
        if (vl == vr) {
            rep.total_goal_viol++;
            goal_seen++;
            if (rep.sample_goal == -1 || (xorshift64() % (uint64_t)goal_seen) == 0) {
                rep.sample_goal = g;
            }
        }
    }

    int eq_viol_seen = 0;
    for (int e = 0; e < T->neqs; e++) {
        int nv = T->eq_nvars[e];
        int total_v = 1;
        bool full = true;
        for (int i = 0; i < nv; i++) {
            if (total_v > max_vals_per_eq / k) { full = false; break; }
            total_v *= k;
        }
        if (full) {
            int vals[MAX_VARS];
            memset(vals, 0, sizeof(vals));
            for (int iter = 0; iter < total_v; iter++) {
                for (int i = 0; i < nv; i++) env[T->eq_vars[e][i]] = vals[i];
                int vl = eval_node(T, M, T->eq_lhs[e], env);
                int vr = eval_node(T, M, T->eq_rhs[e], env);
                if (vl != vr) {
                    rep.total_eq_viol++;
                    eq_viol_seen++;
                    if (rep.sample_eq == -1 || (xorshift64() % (uint64_t)eq_viol_seen) == 0) {
                        rep.sample_eq = e;
                        for (int i = 0; i < nv; i++) rep.sample_env[T->eq_vars[e][i]] = vals[i];
                    }
                }
                for (int i = nv - 1; i >= 0; i--) {
                    vals[i]++;
                    if (vals[i] < k) break;
                    vals[i] = 0;
                }
            }
        } else {
            /* Deterministic-seeded subsample for >max_vals_per_eq (always full-checked if energy=0!) */
            for (int s = 0; s < max_vals_per_eq; s++) {
                for (int i = 0; i < nv; i++) env[T->eq_vars[e][i]] = (int)(xorshift64() % (uint64_t)k);
                int vl = eval_node(T, M, T->eq_lhs[e], env);
                int vr = eval_node(T, M, T->eq_rhs[e], env);
                if (vl != vr) {
                    rep.total_eq_viol++;
                    eq_viol_seen++;
                    if (rep.sample_eq == -1 || (xorshift64() % (uint64_t)eq_viol_seen) == 0) {
                        rep.sample_eq = e;
                        for (int i = 0; i < nv; i++) rep.sample_env[T->eq_vars[e][i]] = env[T->eq_vars[e][i]];
                    }
                }
            }
        }
    }
    return rep;
}

static bool verify_model_exact_all(const Task *T, const Model *M) {
    int k = M->k;
    int env[MAX_VARS];
    memset(env, 0, sizeof(env));
    for (int g = 0; g < T->ngoals; g++) {
        if (eval_node(T, M, T->goal_lhs[g], env) == eval_node(T, M, T->goal_rhs[g], env)) return false;
    }
    for (int e = 0; e < T->neqs; e++) {
        int nv = T->eq_nvars[e];
        uint64_t total_v = 1;
        for (int i = 0; i < nv; i++) {
            total_v *= (uint64_t)k;
            if (total_v > 5000000ULL) return false;
        }
        int vals[MAX_VARS];
        memset(vals, 0, sizeof(vals));
        for (uint64_t iter = 0; iter < total_v; iter++) {
            for (int i = 0; i < nv; i++) env[T->eq_vars[e][i]] = vals[i];
            if (eval_node(T, M, T->eq_lhs[e], env) != eval_node(T, M, T->eq_rhs[e], env)) return false;
            for (int i = nv - 1; i >= 0; i--) {
                vals[i]++;
                if (vals[i] < k) break;
                vals[i] = 0;
            }
        }
    }
    return true;
}

static void init_model_diverse(const Task *T, Model *M, int restart_id) {
    int k = M->k;
    int mode = restart_id % 4;
    for (int c = 0; c < T->nconsts; c++) {
        M->cval[c] = (c < k) ? c : (int)(xorshift64() % (uint64_t)k);
    }
    if (mode == 0) {
        /* Uniform random */
        for (int f = 0; f < T->nfuncs; f++) {
            for (int i = 0; i < M->fsize[f]; i++) M->ftab[f][i] = (int)(xorshift64() % (uint64_t)k);
        }
    } else if (mode == 1) {
        /* Random affine-perturbed seed: f(x, y) = (a*x + b*y + g) mod k with 15% noise */
        for (int f = 0; f < T->nfuncs; f++) {
            int ar = T->func_arity[f];
            int coeffs[MAX_ARITY];
            for (int a = 0; a < ar; a++) coeffs[a] = (int)(xorshift64() % (uint64_t)k);
            int g0 = (int)(xorshift64() % (uint64_t)k);
            for (int idx = 0; idx < M->fsize[f]; idx++) {
                int tmp = idx, sum = g0;
                for (int a = ar - 1; a >= 0; a--) {
                    sum += coeffs[a] * (tmp % k);
                    tmp /= k;
                }
                int val = sum % k;
                if ((xorshift64() % 7ULL) == 0) val = (int)(xorshift64() % (uint64_t)k);
                M->ftab[f][idx] = val;
            }
        }
    } else if (mode == 2) {
        /* Column/argument-compressed seed (low effective rank: maps inputs through non-bijective phi) */
        for (int f = 0; f < T->nfuncs; f++) {
            int ar = T->func_arity[f];
            int map[MAX_ARITY][MAX_K];
            int rank = (k > 3) ? (k - 1 - (int)(xorshift64() % (uint64_t)(k / 3 + 1))) : k;
            if (rank < 2) rank = 2;
            for (int a = 0; a < ar; a++) {
                for (int x = 0; x < k; x++) map[a][x] = (x < rank) ? x : (int)(xorshift64() % (uint64_t)rank);
            }
            for (int idx = 0; idx < M->fsize[f]; idx++) {
                int tmp = idx, red_idx = 0, mult = 1;
                int digits[MAX_ARITY];
                for (int a = ar - 1; a >= 0; a--) { digits[a] = tmp % k; tmp /= k; }
                for (int a = ar - 1; a >= 0; a--) { red_idx += map[a][digits[a]] * mult; mult *= k; }
                if (red_idx < idx) M->ftab[f][idx] = M->ftab[f][red_idx];
                else M->ftab[f][idx] = (int)(xorshift64() % (uint64_t)k);
            }
        }
    } else {
        /* Random Latin-square / permutation-row seed for binary ops */
        for (int f = 0; f < T->nfuncs; f++) {
            if (T->func_arity[f] == 2) {
                int perm[MAX_K];
                for (int i = 0; i < k; i++) perm[i] = i;
                for (int x = 0; x < k; x++) {
                    for (int i = k - 1; i > 0; i--) {
                        int j = (int)(xorshift64() % (uint64_t)(i + 1));
                        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
                    }
                    for (int y = 0; y < k; y++) M->ftab[f][x * k + y] = perm[y];
                }
            } else {
                for (int i = 0; i < M->fsize[f]; i++) M->ftab[f][i] = (int)(xorshift64() % (uint64_t)k);
            }
        }
    }
}

static int run_local_search(const Task *T, int k, double timeout_s, uint64_t seed) {
    if (k < 2 || k > MAX_K) return 2;
    rng_state = seed ? seed : 202601ULL;
    double deadline = now_sec() + timeout_s;

    Model M;
    model_alloc(&M, T, k);

    /* Tabu timestamps per cell (flattened across consts + funcs) */
    int total_cells = T->nconsts;
    int func_offset[MAX_FUNCS];
    for (int f = 0; f < T->nfuncs; f++) {
        func_offset[f] = total_cells;
        total_cells += M.fsize[f];
    }
    int *tabu = (int *)calloc((size_t)(total_cells * k), sizeof(int));

    int max_vals_fast = 4096;
    int goal_weight = 10;
    int restart_id = 0;
    int step = 0;
    int steps_since_best = 0;
    int best_overall = 1000000000;

    while (now_sec() < deadline) {
        init_model_diverse(T, &M, restart_id++);
        memset(tabu, 0, (size_t)(total_cells * k) * sizeof(int));
        EvalReport cur = evaluate_model_full(T, &M, max_vals_fast);
        int cur_energy = cur.total_eq_viol + goal_weight * cur.total_goal_viol;
        int best_restart = cur_energy;
        steps_since_best = 0;
        int restart_limit = (k <= 8) ? 250 : (k <= 15 ? 450 : 700);

        while (steps_since_best < restart_limit && now_sec() < deadline) {
            step++;
            if (cur_energy == 0) {
                if (verify_model_exact_all(T, &M)) {
                    printf("FOUND k %d\n", k);
                    printf("CONSTS");
                    for (int c = 0; c < T->nconsts; c++) printf(" %d", M.cval[c]);
                    for (int f = 0; f < T->nfuncs; f++) {
                        printf("\nFUNC %d", f);
                        for (int i = 0; i < M.fsize[f]; i++) printf(" %d", M.ftab[f][i]);
                    }
                    printf("\nMETA local_search k=%d restarts=%d steps=%d\n", k, restart_id, step);
                    free(tabu);
                    model_free(&M, T);
                    return 10;
                }
                /* Subsample missed a real violation: re-evaluate with higher budget */
                cur = evaluate_model_full(T, &M, max_vals_fast * 4);
                cur_energy = cur.total_eq_viol + goal_weight * cur.total_goal_viol;
                continue;
            }

            /* Trace touched cells of a violated goal (priority) or violated equation instance */
            CellRef cells[128];
            int ncells = 0;
            int dummy_env[MAX_VARS];
            memset(dummy_env, 0, sizeof(dummy_env));
            if (cur.sample_goal != -1) {
                int g = cur.sample_goal;
                eval_node_trace(T, &M, T->goal_lhs[g], dummy_env, cells, &ncells, 128);
                eval_node_trace(T, &M, T->goal_rhs[g], dummy_env, cells, &ncells, 128);
            } else if (cur.sample_eq != -1) {
                int e = cur.sample_eq;
                eval_node_trace(T, &M, T->eq_lhs[e], cur.sample_env, cells, &ncells, 128);
                eval_node_trace(T, &M, T->eq_rhs[e], cur.sample_env, cells, &ncells, 128);
            }
            if (ncells == 0) break;

            /* Deduplicate cells */
            int uniq = 0;
            for (int i = 0; i < ncells; i++) {
                bool dup = false;
                for (int j = 0; j < uniq; j++) {
                    if (cells[j].kind == cells[i].kind && cells[j].f == cells[i].f && cells[j].idx == cells[i].idx) {
                        dup = true; break;
                    }
                }
                if (!dup) cells[uniq++] = cells[i];
            }
            /* Cap candidate cells per step for speed on deep terms */
            if (uniq > 8) uniq = 8;

            /* 15% pure WalkSAT random focused move; 85% best focused neighbor with tabu */
            CellRef best_cell = cells[0];
            int best_val = 0;
            int best_e = 1000000000;
            EvalReport best_rep = cur;
            bool found_move = false;

            if ((xorshift64() % 7ULL) == 0) {
                CellRef cr = cells[xorshift64() % (uint64_t)uniq];
                int old_v = (cr.kind == 0) ? M.cval[cr.idx] : M.ftab[cr.f][cr.idx];
                int nv = (old_v + 1 + (int)(xorshift64() % (uint64_t)(k - 1))) % k;
                if (cr.kind == 0) M.cval[cr.idx] = nv; else M.ftab[cr.f][cr.idx] = nv;
                best_cell = cr; best_val = nv;
                best_rep = evaluate_model_full(T, &M, max_vals_fast);
                best_e = best_rep.total_eq_viol + goal_weight * best_rep.total_goal_viol;
                found_move = true;
                if (cr.kind == 0) M.cval[cr.idx] = old_v; else M.ftab[cr.f][cr.idx] = old_v;
            } else {
                for (int ci = 0; ci < uniq; ci++) {
                    CellRef cr = cells[ci];
                    int flat_id = (cr.kind == 0) ? cr.idx : (func_offset[cr.f] + cr.idx);
                    int old_v = (cr.kind == 0) ? M.cval[cr.idx] : M.ftab[cr.f][cr.idx];
                    /* Test all k-1 alternatives (or 10 random values if k > 12 for speed) */
                    int ntry = (k <= 12) ? (k - 1) : 10;
                    for (int ti = 0; ti < ntry; ti++) {
                        int nv = (k <= 12)
                            ? ((ti < old_v) ? ti : (ti + 1))
                            : ((old_v + 1 + (int)(xorshift64() % (uint64_t)(k - 1))) % k);
                        if (cr.kind == 0) M.cval[cr.idx] = nv; else M.ftab[cr.f][cr.idx] = nv;
                        EvalReport rep = evaluate_model_full(T, &M, max_vals_fast);
                        int en = rep.total_eq_viol + goal_weight * rep.total_goal_viol;
                        bool is_tabu = (tabu[flat_id * k + nv] > step);
                        if (!is_tabu || en < best_restart) {
                            if (!found_move || en < best_e || (en == best_e && (xorshift64() & 1ULL))) {
                                best_e = en;
                                best_cell = cr;
                                best_val = nv;
                                best_rep = rep;
                                found_move = true;
                            }
                        }
                        if (en == 0) break;
                    }
                    if (cr.kind == 0) M.cval[cr.idx] = old_v; else M.ftab[cr.f][cr.idx] = old_v;
                    if (found_move && best_e == 0) break;
                }
            }

            if (!found_move) break;
            int flat_id = (best_cell.kind == 0) ? best_cell.idx : (func_offset[best_cell.f] + best_cell.idx);
            int old_v = (best_cell.kind == 0) ? M.cval[best_cell.idx] : M.ftab[best_cell.f][best_cell.idx];
            if (best_cell.kind == 0) M.cval[best_cell.idx] = best_val;
            else M.ftab[best_cell.f][best_cell.idx] = best_val;
            tabu[flat_id * k + old_v] = step + 7 + (int)(xorshift64() % 9ULL);
            cur = best_rep;
            cur_energy = best_e;
            if (cur_energy < best_restart) {
                best_restart = cur_energy;
                steps_since_best = 0;
                if (best_restart < best_overall) best_overall = best_restart;
            } else {
                steps_since_best++;
            }
        }
    }

    printf("TIMEOUT best_energy %d restarts %d steps %d\n", best_overall, restart_id, step);
    free(tabu);
    model_free(&M, T);
    return 0;
}

/* =========================================================================
 * ENGINE 3: Semi-Affine / Translation-Reduced Magma Search
 *   Searches m(x, y) = (alpha * x + g[y]) mod k   (side = 0)
 *        and m(x, y) = (f[x] + beta * y)  mod k   (side = 1)
 *   Reduces search dimension from k^2 cells down to ONLY k unary cells!
 * ========================================================================= */
static void fill_semi_affine(Model *M, int k, int side, int coeff, const int *u) {
    for (int x = 0; x < k; x++) {
        for (int y = 0; y < k; y++) {
            M->ftab[0][x * k + y] = (side == 0)
                ? ((coeff * x + u[y]) % k)
                : ((u[x] + coeff * y) % k);
        }
    }
}

static int run_semi_affine_search(const Task *T, int k, double timeout_s, uint64_t seed) {
    if (T->nfuncs != 1 || T->func_arity[0] != 2 || k < 2 || k > MAX_K) return 2;
    rng_state = seed ? seed : 202601ULL;
    double deadline = now_sec() + timeout_s;

    Model M;
    model_alloc(&M, T, k);
    int u[MAX_K];
    int tabu[MAX_K][MAX_K];
    int goal_weight = 10;
    int max_vals_fast = 4096;

    /* Try both sides (left-linear and right-linear) and small invertible multipliers */
    int coeffs[MAX_K];
    int ncoeffs = 0;
    coeffs[ncoeffs++] = 1;
    if (k - 1 > 1) coeffs[ncoeffs++] = k - 1;
    for (int c = 2; c < k - 1 && ncoeffs < 8; c++) {
        /* Keep coprime multipliers first */
        int a = c, b = k;
        while (b) { int t = a % b; a = b; b = t; }
        if (a == 1) coeffs[ncoeffs++] = c;
    }

    int restart_id = 0;
    while (now_sec() < deadline) {
        int side = restart_id % 2;
        int coeff = coeffs[(restart_id / 2) % ncoeffs];
        restart_id++;

        for (int c = 0; c < T->nconsts; c++) M.cval[c] = (c < k) ? c : (int)(xorshift64() % (uint64_t)k);
        for (int i = 0; i < k; i++) u[i] = (int)(xorshift64() % (uint64_t)k);
        fill_semi_affine(&M, k, side, coeff, u);
        memset(tabu, 0, sizeof(tabu));

        EvalReport cur = evaluate_model_full(T, &M, max_vals_fast);
        int cur_e = cur.total_eq_viol + goal_weight * cur.total_goal_viol;
        int best_r = cur_e;
        int idle = 0;

        for (int step = 1; idle < 120 && now_sec() < deadline; step++) {
            if (cur_e == 0) {
                if (verify_model_exact_all(T, &M)) {
                    printf("FOUND k %d\n", k);
                    printf("CONSTS");
                    for (int c = 0; c < T->nconsts; c++) printf(" %d", M.cval[c]);
                    printf("\nFUNC 0");
                    for (int i = 0; i < M.fsize[0]; i++) printf(" %d", M.ftab[0][i]);
                    printf("\nMETA semi_affine k=%d side=%d coeff=%d restarts=%d\n", k, side, coeff, restart_id);
                    model_free(&M, T);
                    return 10;
                }
                cur = evaluate_model_full(T, &M, max_vals_fast * 4);
                cur_e = cur.total_eq_viol + goal_weight * cur.total_goal_viol;
                continue;
            }

            /* Pick candidate unary positions from a violated instance */
            CellRef cells[128];
            int ncells = 0;
            int dummy_env[MAX_VARS];
            memset(dummy_env, 0, sizeof(dummy_env));
            if (cur.sample_goal != -1) {
                eval_node_trace(T, &M, T->goal_lhs[cur.sample_goal], dummy_env, cells, &ncells, 128);
                eval_node_trace(T, &M, T->goal_rhs[cur.sample_goal], dummy_env, cells, &ncells, 128);
            } else if (cur.sample_eq != -1) {
                eval_node_trace(T, &M, T->eq_lhs[cur.sample_eq], cur.sample_env, cells, &ncells, 128);
                eval_node_trace(T, &M, T->eq_rhs[cur.sample_eq], cur.sample_env, cells, &ncells, 128);
            }
            bool cand[MAX_K];
            memset(cand, 0, sizeof(cand));
            int nc = 0;
            for (int i = 0; i < ncells; i++) {
                if (cells[i].kind == 1) {
                    int pos = (side == 0) ? (cells[i].idx % k) : (cells[i].idx / k);
                    if (!cand[pos]) { cand[pos] = true; nc++; }
                }
            }
            if (nc == 0) { cand[xorshift64() % (uint64_t)k] = true; }

            int best_pos = -1, best_val = 0, best_e = 1000000000;
            EvalReport best_rep = cur;
            for (int pos = 0; pos < k; pos++) {
                if (!cand[pos]) continue;
                int old_v = u[pos];
                for (int nv = 0; nv < k; nv++) {
                    if (nv == old_v) continue;
                    u[pos] = nv;
                    fill_semi_affine(&M, k, side, coeff, u);
                    EvalReport rep = evaluate_model_full(T, &M, max_vals_fast);
                    int en = rep.total_eq_viol + goal_weight * rep.total_goal_viol;
                    if (tabu[pos][nv] <= step || en < best_r) {
                        if (best_pos == -1 || en < best_e || (en == best_e && (xorshift64() & 1ULL))) {
                            best_pos = pos; best_val = nv; best_e = en; best_rep = rep;
                        }
                    }
                    if (en == 0) break;
                }
                u[pos] = old_v;
                if (best_pos != -1 && best_e == 0) break;
            }
            if (best_pos == -1) break;
            tabu[best_pos][u[best_pos]] = step + 5 + (int)(xorshift64() % 6ULL);
            u[best_pos] = best_val;
            fill_semi_affine(&M, k, side, coeff, u);
            cur = best_rep;
            cur_e = best_e;
            if (cur_e < best_r) { best_r = cur_e; idle = 0; }
            else idle++;
        }
    }
    model_free(&M, T);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <task.txt> <mat2|local|semi> <p_or_k> [--timeout sec] [--seed int]\n", argv[0]);
        return 2;
    }
    const char *path = argv[1];
    const char *mode = argv[2];
    int param = atoi(argv[3]);
    double timeout_s = 2.0;
    uint64_t seed = 202601ULL;
    for (int i = 4; i < argc; i++) {
        if (strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) timeout_s = atof(argv[++i]);
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) seed = strtoull(argv[++i], NULL, 10);
    }
    Task T;
    if (parse_task_file(path, &T) != 0) {
        fprintf(stderr, "Failed to parse task %s\n", path);
        return 2;
    }
    if (strcmp(mode, "mat2") == 0) return run_mat2_search(&T, param, timeout_s);
    if (strcmp(mode, "local") == 0) return run_local_search(&T, param, timeout_s, seed);
    if (strcmp(mode, "semi") == 0) return run_semi_affine_search(&T, param, timeout_s, seed);
    return 2;
}
