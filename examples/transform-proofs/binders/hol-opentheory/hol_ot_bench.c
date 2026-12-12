/* hol_ot_bench.c: Binder-native HOL Light / OpenTheory kernel & article replay
 * harness on tcalc/reference ((store set) + (native-binder lam)).
 *
 * Routes 100% of HOL type/term/theorem inferences and OpenTheory signature &
 * definitional extensions (declareTypeOp, declareConst, defineConst, defineTypeOp)
 * through tr_fire_ext on hol_binder_kernel.tcalc.
 *
 * Supports:
 *   --backend c|x86|checked   (default: c)
 *   --verify-ref              (cross-check every fixpoint against tc_find_matches)
 *   --controls                (run 7 declaration-soundness controls covering H1-H5)
 *   --audit DIR               (run 24 adversarial audit articles + 7 hand controls)
 *   --base ORDER_FILE         (replay linked OpenTheory session, e.g. 95 base articles)
 *   --article FILE            (replay a single .art file)
 */
#define _POSIX_C_SOURCE 200809L
#include "tcalc_engine.h"
#include "tcalc_ref.h"

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void die(const char *msg) {
  fprintf(stderr, "FATAL: %s\n", msg);
  exit(2);
}

static void *xmalloc(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p) die("out of memory");
  return p;
}

static void *xcalloc(size_t nm, size_t sz) {
  void *p = calloc(nm ? nm : 1, sz ? sz : 1);
  if (!p) die("out of memory");
  return p;
}

static void *xrealloc(void *p, size_t n) {
  void *q = realloc(p, n ? n : 1);
  if (!q) die("out of memory");
  return q;
}

static char *xstrdup(const char *s) {
  size_t n = strlen(s);
  char *p = (char *)xmalloc(n + 1);
  memcpy(p, s, n + 1);
  return p;
}

static char *read_entire_file(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) return NULL;
  if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
  long sz = ftell(f);
  if (sz < 0) { fclose(f); return NULL; }
  rewind(f);
  char *buf = (char *)xmalloc((size_t)sz + 1);
  size_t rd = fread(buf, 1, (size_t)sz, f);
  fclose(f);
  buf[rd] = '\0';
  if (out_len) *out_len = rd;
  return buf;
}

/* ============================================================================
 * 1. S-expression AST & .tcalc loader
 * ========================================================================== */

typedef enum { SX_ATOM, SX_STR, SX_LIST } sx_kind;

typedef struct sx sx;
struct sx {
  sx_kind kind;
  char *text;
  size_t len;
  sx **kids;
  size_t nkids, cap;
};

typedef struct {
  const char *s;
  size_t pos, len;
} sx_lexer;

static void sx_skip(sx_lexer *L) {
  while (L->pos < L->len) {
    char c = L->s[L->pos];
    if (isspace((unsigned char)c)) { L->pos++; continue; }
    if (c == ';') {
      while (L->pos < L->len && L->s[L->pos] != '\n') L->pos++;
      continue;
    }
    break;
  }
}

static sx *sx_parse_one(sx_lexer *L) {
  sx_skip(L);
  if (L->pos >= L->len) return NULL;
  char c = L->s[L->pos];
  if (c == '(') {
    L->pos++;
    sx *node = (sx *)xcalloc(1, sizeof(sx));
    node->kind = SX_LIST;
    for (;;) {
      sx_skip(L);
      if (L->pos >= L->len) die("unterminated '(' in .tcalc");
      if (L->s[L->pos] == ')') { L->pos++; break; }
      sx *kid = sx_parse_one(L);
      if (!kid) die("unexpected EOF in list");
      if (node->nkids == node->cap) {
        node->cap = node->cap ? node->cap * 2 : 4;
        node->kids = (sx **)xrealloc(node->kids, node->cap * sizeof(sx *));
      }
      node->kids[node->nkids++] = kid;
    }
    return node;
  }
  if (c == ')') die("unexpected ')' in .tcalc");
  if (c == '"') {
    L->pos++;
    size_t cap = 32, len = 0;
    char *buf = (char *)xmalloc(cap);
    while (L->pos < L->len && L->s[L->pos] != '"') {
      char ch = L->s[L->pos++];
      if (ch == '\\' && L->pos < L->len) {
        char e = L->s[L->pos++];
        if (e == 'n') ch = '\n';
        else if (e == 't') ch = '\t';
        else ch = e;
      }
      if (len + 1 >= cap) { cap *= 2; buf = (char *)xrealloc(buf, cap); }
      buf[len++] = ch;
    }
    if (L->pos >= L->len) die("unterminated string in .tcalc");
    L->pos++;
    buf[len] = '\0';
    sx *node = (sx *)xcalloc(1, sizeof(sx));
    node->kind = SX_STR;
    node->text = buf;
    node->len = len;
    return node;
  }
  size_t start = L->pos;
  while (L->pos < L->len) {
    char ch = L->s[L->pos];
    if (isspace((unsigned char)ch) || ch == '(' || ch == ')' || ch == ';') break;
    L->pos++;
  }
  size_t len = L->pos - start;
  sx *node = (sx *)xcalloc(1, sizeof(sx));
  node->kind = SX_ATOM;
  node->text = (char *)xmalloc(len + 1);
  memcpy(node->text, L->s + start, len);
  node->text[len] = '\0';
  node->len = len;
  return node;
}

static void sx_free(sx *n) {
  if (!n) return;
  free(n->text);
  for (size_t i = 0; i < n->nkids; i++) sx_free(n->kids[i]);
  free(n->kids);
  free(n);
}

typedef struct {
  char **names;
  uint32_t count, cap;
} local_env;

static uint32_t local_intern(local_env *env, const char *name) {
  for (uint32_t i = 0; i < env->count; i++) {
    if (strcmp(env->names[i], name) == 0) return i;
  }
  if (env->count == env->cap) {
    env->cap = env->cap ? env->cap * 2 : 16;
    env->names = (char **)xrealloc(env->names, env->cap * sizeof(char *));
  }
  env->names[env->count] = xstrdup(name);
  return env->count++;
}

static void local_env_free(local_env *env) {
  for (uint32_t i = 0; i < env->count; i++) free(env->names[i]);
  free(env->names);
}

static tr_term sx_to_term(tr_ctx *ctx, const sx *n, local_env *env, bool allow_locals) {
  if (n->kind == SX_STR) return tr_string(ctx, n->text, n->len);
  if (n->kind == SX_ATOM) {
    if (n->text[0] == '$') {
      if (!allow_locals) die("local variable not allowed in ground row");
      return tr_local(ctx, local_intern(env, n->text));
    }
    if (n->text[0] == '^') {
      char *end = NULL;
      unsigned long long idx = strtoull(n->text + 1, &end, 10);
      if (end && *end == '\0') return tr_bvar(ctx, (uint64_t)idx);
    }
    /* Integer code literal */
    char *end = NULL;
    if ((n->text[0] >= '0' && n->text[0] <= '9') ||
        (n->text[0] == '-' && n->text[1] >= '0' && n->text[1] <= '9')) {
      long long v = strtoll(n->text, &end, 10);
      if (end && *end == '\0') return tr_code(ctx, (int64_t)v);
    }
    return tr_const(ctx, n->text);
  }
  /* SX_LIST */
  if (n->nkids == 0) die("empty () in .tcalc");
  if (n->kids[0]->kind != SX_ATOM) die("non-atom head in .tcalc");
  const char *hd = n->kids[0]->text;
  if (strcmp(hd, "lam") == 0) {
    if (n->nkids != 2) die("lam expects 1 child");
    return tr_lam(ctx, sx_to_term(ctx, n->kids[1], env, allow_locals));
  }
  if (strcmp(hd, "@apply") == 0) {
    if (n->nkids < 3) die("@apply expects fn and >=1 arg");
    tr_term fn = sx_to_term(ctx, n->kids[1], env, allow_locals);
    uint32_t nargs = (uint32_t)(n->nkids - 2);
    tr_term *args = (tr_term *)xmalloc(nargs * sizeof(tr_term));
    for (uint32_t i = 0; i < nargs; i++)
      args[i] = sx_to_term(ctx, n->kids[i + 2], env, allow_locals);
    tr_term r = tr_apply(ctx, fn, args, nargs);
    free(args);
    return r;
  }
  if (strcmp(hd, "@text") == 0) {
    if (n->nkids != 2) die("@text expects 1 child");
    return tr_text(ctx, sx_to_term(ctx, n->kids[1], env, allow_locals));
  }
  uint32_t arity = (uint32_t)(n->nkids - 1);
  uint32_t sym = tr_symbol(ctx, hd, arity);
  tr_term *args = arity ? (tr_term *)xmalloc(arity * sizeof(tr_term)) : NULL;
  for (uint32_t i = 0; i < arity; i++)
    args[i] = sx_to_term(ctx, n->kids[i + 1], env, allow_locals);
  tr_term r = tr_app(ctx, sym, args);
  free(args);
  return r;
}

/* ============================================================================
 * 2. Compiled Rule Representation + Fast Semi-Naive Engine over tr_fire_ext
 * ========================================================================== */

#define MAX_READS 16
#define MAX_MAKES 16
#define MAX_GUARDS 8
#define MAX_LOCALS 64

typedef struct {
  char *name;
  uint32_t nlocals;
  tr_term reads[MAX_READS];
  uint32_t read_syms[MAX_READS];
  uint32_t nreads;
  tr_term makes[MAX_MAKES];
  uint32_t nmakes;
  tr_guard guards[MAX_GUARDS];
  uint32_t nguards;
  bool has_apply;
  bool has_text;
  bool has_absent;
  /* Also mirrored as tc_rule for --verify-ref */
  tc_pat tc_reads[MAX_READS];
  tc_make_pat tc_makes[MAX_MAKES];
} HolRule;

typedef struct {
  HolRule *rules;
  uint32_t nrules, cap;
  tr_term *init_rows;
  uint32_t ninit, init_cap;
  /* Trigger table: sym -> list of (rule_idx, read_leg) */
  uint32_t max_sym;
  struct {
    uint32_t *rule_idx;
    uint32_t *leg_idx;
    uint32_t count, cap;
  } *triggers;
  /* tc_program mirror for --verify-ref */
  tc_rule *tc_rules;
  tc_program tc_prog;
  /* Special symbols for detecting (@apply ...) / (@text ...) in pattern terms */
  uint32_t sym_apply;
  uint32_t sym_text;
} HolProg;

static bool term_has_apply_or_text(const tr_ctx *ctx, tr_term t, uint32_t *has_apply, uint32_t *has_text) {
  tr_kind k = tr_term_kind(ctx, t);
  if (k == TR_APP) {
    uint32_t s = tr_term_symbol(ctx, t);
    const char *nm = tr_symbol_name(ctx, s);
    if (nm && strcmp(nm, "@apply") == 0) *has_apply = 1;
    if (nm && strcmp(nm, "@text") == 0) *has_text = 1;
    uint32_t ar = tr_term_arity(ctx, t);
    for (uint32_t i = 0; i < ar; i++)
      term_has_apply_or_text(ctx, tr_term_arg(ctx, t, i), has_apply, has_text);
  } else if (k == TR_LAM) {
    term_has_apply_or_text(ctx, tr_term_arg(ctx, t, 0), has_apply, has_text);
  }
  return (*has_apply || *has_text);
}

static void prog_add_trigger(HolProg *P, uint32_t sym, uint32_t ridx, uint32_t leg) {
  if (sym >= P->max_sym) {
    uint32_t old = P->max_sym;
    uint32_t nw = sym + 256;
    P->triggers = xrealloc(P->triggers, nw * sizeof(*P->triggers));
    memset(P->triggers + old, 0, (nw - old) * sizeof(*P->triggers));
    P->max_sym = nw;
  }
  if (P->triggers[sym].count == P->triggers[sym].cap) {
    uint32_t nc = P->triggers[sym].cap ? P->triggers[sym].cap * 2 : 8;
    P->triggers[sym].rule_idx = (uint32_t *)xrealloc(P->triggers[sym].rule_idx, nc * sizeof(uint32_t));
    P->triggers[sym].leg_idx = (uint32_t *)xrealloc(P->triggers[sym].leg_idx, nc * sizeof(uint32_t));
    P->triggers[sym].cap = nc;
  }
  uint32_t idx = P->triggers[sym].count++;
  P->triggers[sym].rule_idx[idx] = ridx;
  P->triggers[sym].leg_idx[idx] = leg;
}

static void load_tcalc_program(tr_ctx *ctx, const char *path, HolProg *P) {
  memset(P, 0, sizeof(*P));
  size_t len = 0;
  char *src = read_entire_file(path, &len);
  if (!src) {
    fprintf(stderr, "Cannot open %s\n", path);
    exit(2);
  }
  sx_lexer L = {src, 0, len};
  sx *form = NULL;
  while ((form = sx_parse_one(&L)) != NULL) {
    if (form->kind != SX_LIST || form->nkids == 0 || form->kids[0]->kind != SX_ATOM)
      die("unexpected top-level form in .tcalc");
    const char *hd = form->kids[0]->text;
    if (strcmp(hd, "store") == 0 || strcmp(hd, "native-binder") == 0) {
      sx_free(form);
      continue;
    }
    if (strcmp(hd, "rule") == 0) {
      if (form->nkids < 3 || form->kids[1]->kind != SX_ATOM)
        die("malformed rule");
      if (P->nrules == P->cap) {
        P->cap = P->cap ? P->cap * 2 : 256;
        P->rules = (HolRule *)xrealloc(P->rules, P->cap * sizeof(HolRule));
      }
      HolRule *R = &P->rules[P->nrules];
      memset(R, 0, sizeof(*R));
      R->name = xstrdup(form->kids[1]->text);
      local_env env = {0};
      for (size_t i = 2; i < form->nkids; i++) {
        sx *cl = form->kids[i];
        if (cl->kind != SX_LIST || cl->nkids == 0 || cl->kids[0]->kind != SX_ATOM)
          die("malformed rule clause");
        const char *ck = cl->kids[0]->text;
        if (strcmp(ck, "read") == 0) {
          for (size_t j = 1; j < cl->nkids; j++) {
            if (R->nreads >= MAX_READS) die("MAX_READS exceeded");
            tr_term p = sx_to_term(ctx, cl->kids[j], &env, true);
            if (tr_term_kind(ctx, p) != TR_APP) die("read pattern must be APP");
            R->reads[R->nreads] = p;
            R->read_syms[R->nreads] = tr_term_symbol(ctx, p);
            R->tc_reads[R->nreads].space = TR_SPACE_DEFAULT;
            R->tc_reads[R->nreads].pattern = p;
            R->nreads++;
          }
        } else if (strcmp(ck, "make") == 0) {
          for (size_t j = 1; j < cl->nkids; j++) {
            if (R->nmakes >= MAX_MAKES) die("MAX_MAKES exceeded");
            tr_term m = sx_to_term(ctx, cl->kids[j], &env, true);
            R->makes[R->nmakes] = m;
            R->tc_makes[R->nmakes].space = TR_SPACE_DEFAULT;
            R->tc_makes[R->nmakes].label = m;
            R->tc_makes[R->nmakes].schema_locals = 0;
            R->nmakes++;
          }
        } else if (strcmp(ck, "check") == 0) {
          for (size_t j = 1; j < cl->nkids; j++) {
            sx *g = cl->kids[j];
            if (g->kind != SX_LIST || g->nkids != 3 || g->kids[0]->kind != SX_ATOM)
              die("malformed check clause");
            if (R->nguards >= MAX_GUARDS) die("MAX_GUARDS exceeded");
            const char *op = g->kids[0]->text;
            tr_term a = sx_to_term(ctx, g->kids[1], &env, true);
            tr_term b = sx_to_term(ctx, g->kids[2], &env, true);
            tr_guard *gd = &R->guards[R->nguards++];
            memset(gd, 0, sizeof(*gd));
            if (strcmp(op, "/=") == 0) gd->kind = TR_G_DIFFERENT;
            else if (strcmp(op, "=") == 0) gd->kind = TR_G_EQUAL;
            else if (strcmp(op, "<") == 0) gd->kind = TR_G_LESS;
            else if (strcmp(op, "<=") == 0) gd->kind = TR_G_LE;
            else die("unsupported check op");
            gd->a = a; gd->b = b;
          }
        } else if (strcmp(ck, "absent") == 0) {
          if (cl->nkids != 2) die("absent expects 1 pattern");
          if (R->nguards >= MAX_GUARDS) die("MAX_GUARDS exceeded");
          tr_term a = sx_to_term(ctx, cl->kids[1], &env, true);
          tr_guard *gd = &R->guards[R->nguards++];
          memset(gd, 0, sizeof(*gd));
          gd->kind = TR_G_ABSENT;
          gd->a = a;
          R->has_absent = true;
        } else {
          fprintf(stderr, "Unknown rule clause: %s\n", ck);
          die("unknown rule clause");
        }
      }
      if (env.count > MAX_LOCALS) die("MAX_LOCALS exceeded");
      R->nlocals = env.count;
      uint32_t ha = 0, ht = 0;
      for (uint32_t i = 0; i < R->nreads; i++) term_has_apply_or_text(ctx, R->reads[i], &ha, &ht);
      for (uint32_t i = 0; i < R->nmakes; i++) term_has_apply_or_text(ctx, R->makes[i], &ha, &ht);
      R->has_apply = ha != 0;
      R->has_text = ht != 0;
      local_env_free(&env);
      P->nrules++;
    } else {
      /* Initial ground fact row */
      tr_term fact = sx_to_term(ctx, form, NULL, false);
      if (P->ninit == P->init_cap) {
        P->init_cap = P->init_cap ? P->init_cap * 2 : 32;
        P->init_rows = (tr_term *)xrealloc(P->init_rows, P->init_cap * sizeof(tr_term));
      }
      P->init_rows[P->ninit++] = fact;
    }
    sx_free(form);
  }
  free(src);

  /* Build trigger index and tc_program mirror */
  P->tc_rules = (tc_rule *)xcalloc(P->nrules, sizeof(tc_rule));
  for (uint32_t r = 0; r < P->nrules; r++) {
    HolRule *R = &P->rules[r];
    for (uint32_t leg = 0; leg < R->nreads; leg++) {
      prog_add_trigger(P, R->read_syms[leg], r, leg);
    }
    tc_rule *tr = &P->tc_rules[r];
    tr->name = R->name;
    tr->locals = R->nlocals;
    tr->reads = R->tc_reads;
    tr->nreads = R->nreads;
    tr->makes = R->tc_makes;
    tr->nmakes = R->nmakes;
    tr->guards = R->nguards ? R->guards : NULL;
    tr->nguards = R->nguards;
  }
  P->tc_prog.rules = P->tc_rules;
  P->tc_prog.nrules = P->nrules;
  /* Resolve @apply / @text internal symbol IDs */
  P->sym_text = tr_symbol(ctx, "@text", 1);
  P->sym_apply = tr_symbol(ctx, "@apply", 2);
}

/* ============================================================================
 * 3. Fast Dirty-Bucket Indexed Store + Semi-Naive Executor
 * ========================================================================== */

typedef struct {
  tr_term *terms;
  tr_occ *occs;
  uint32_t count, cap;
  bool dirty;
} SymBucket;

typedef struct {
  tr_term key;
  tr_occ occ;
} RowSlot;

typedef struct {
  SymBucket *buckets;
  uint32_t nbuckets;
  uint32_t *dirty_syms;
  uint32_t ndirty_syms, dirty_syms_cap;

  /* Open-addressing hash set of present ground row terms -> tr_occ */
  RowSlot *ht;
  uint32_t ht_cap;
  uint32_t ht_count;
  uint32_t *dirty_ht;
  uint32_t ndirty_ht, dirty_ht_cap;

  /* Delta worklist queue */
  tr_term *q_terms;
  tr_occ *q_occs;
  uint32_t q_head, q_tail, q_cap;
} StoreIdx;

static inline uint32_t hash_u32(uint32_t x) {
  x ^= x >> 16;
  x *= 0x7feb352du;
  x ^= x >> 15;
  x *= 0x846ca68bu;
  x ^= x >> 16;
  return x;
}

static void sidx_init(StoreIdx *I, uint32_t init_ht_cap) {
  memset(I, 0, sizeof(*I));
  I->ht_cap = init_ht_cap ? init_ht_cap : 1024;
  I->ht = (RowSlot *)xcalloc(I->ht_cap, sizeof(RowSlot));
  I->q_cap = 512;
  I->q_terms = (tr_term *)xmalloc(I->q_cap * sizeof(tr_term));
  I->q_occs = (tr_occ *)xmalloc(I->q_cap * sizeof(tr_occ));
}

static void sidx_free(StoreIdx *I) {
  for (uint32_t i = 0; i < I->nbuckets; i++) {
    free(I->buckets[i].terms);
    free(I->buckets[i].occs);
  }
  free(I->buckets);
  free(I->dirty_syms);
  free(I->ht);
  free(I->dirty_ht);
  free(I->q_terms);
  free(I->q_occs);
}

static void sidx_reset(StoreIdx *I) {
  for (uint32_t i = 0; i < I->ndirty_syms; i++) {
    uint32_t s = I->dirty_syms[i];
    I->buckets[s].count = 0;
    I->buckets[s].dirty = false;
  }
  I->ndirty_syms = 0;
  if (I->ndirty_ht * 4 < I->ht_cap) {
    for (uint32_t i = 0; i < I->ndirty_ht; i++) {
      I->ht[I->dirty_ht[i]].key = TR_NONE;
      I->ht[I->dirty_ht[i]].occ = 0;
    }
  } else {
    memset(I->ht, 0, I->ht_cap * sizeof(RowSlot));
  }
  I->ndirty_ht = 0;
  I->ht_count = 0;
  I->q_head = 0;
  I->q_tail = 0;
}

static void sidx_ht_grow(StoreIdx *I) {
  uint32_t old_cap = I->ht_cap;
  RowSlot *old_ht = I->ht;
  uint32_t new_cap = old_cap * 2;
  RowSlot *new_ht = (RowSlot *)xcalloc(new_cap, sizeof(RowSlot));
  uint32_t mask = new_cap - 1;
  I->ndirty_ht = 0;
  for (uint32_t i = 0; i < old_cap; i++) {
    if (old_ht[i].key != TR_NONE) {
      uint32_t h = hash_u32(old_ht[i].key) & mask;
      while (new_ht[h].key != TR_NONE) h = (h + 1) & mask;
      new_ht[h] = old_ht[i];
      if (I->ndirty_ht == I->dirty_ht_cap) {
        I->dirty_ht_cap = I->dirty_ht_cap ? I->dirty_ht_cap * 2 : 1024;
        I->dirty_ht = (uint32_t *)xrealloc(I->dirty_ht, I->dirty_ht_cap * sizeof(uint32_t));
      }
      I->dirty_ht[I->ndirty_ht++] = h;
    }
  }
  free(old_ht);
  I->ht = new_ht;
  I->ht_cap = new_cap;
}

static inline tr_occ sidx_lookup(const StoreIdx *I, tr_term key) {
  uint32_t mask = I->ht_cap - 1;
  uint32_t h = hash_u32(key) & mask;
  while (I->ht[h].key != TR_NONE) {
    if (I->ht[h].key == key) return I->ht[h].occ;
    h = (h + 1) & mask;
  }
  return 0;
}

static bool sidx_add_row(StoreIdx *I, const tr_ctx *ctx, tr_term t, tr_occ occ, bool enqueue) {
  if ((I->ht_count + 1) * 10 >= I->ht_cap * 7) sidx_ht_grow(I);
  uint32_t mask = I->ht_cap - 1;
  uint32_t h = hash_u32(t) & mask;
  while (I->ht[h].key != TR_NONE) {
    if (I->ht[h].key == t) return false;
    h = (h + 1) & mask;
  }
  I->ht[h].key = t;
  I->ht[h].occ = occ;
  I->ht_count++;
  if (I->ndirty_ht == I->dirty_ht_cap) {
    I->dirty_ht_cap = I->dirty_ht_cap ? I->dirty_ht_cap * 2 : 1024;
    I->dirty_ht = (uint32_t *)xrealloc(I->dirty_ht, I->dirty_ht_cap * sizeof(uint32_t));
  }
  I->dirty_ht[I->ndirty_ht++] = h;

  if (tr_term_kind(ctx, t) == TR_APP) {
    uint32_t sym = tr_term_symbol(ctx, t);
    if (sym >= I->nbuckets) {
      uint32_t old = I->nbuckets;
      uint32_t nw = sym + 256;
      I->buckets = (SymBucket *)xrealloc(I->buckets, nw * sizeof(SymBucket));
      memset(I->buckets + old, 0, (nw - old) * sizeof(SymBucket));
      I->nbuckets = nw;
    }
    SymBucket *b = &I->buckets[sym];
    if (!b->dirty) {
      b->dirty = true;
      if (I->ndirty_syms == I->dirty_syms_cap) {
        I->dirty_syms_cap = I->dirty_syms_cap ? I->dirty_syms_cap * 2 : 128;
        I->dirty_syms = (uint32_t *)xrealloc(I->dirty_syms, I->dirty_syms_cap * sizeof(uint32_t));
      }
      I->dirty_syms[I->ndirty_syms++] = sym;
    }
    if (b->count == b->cap) {
      b->cap = b->cap ? b->cap * 2 : 16;
      b->terms = (tr_term *)xrealloc(b->terms, b->cap * sizeof(tr_term));
      b->occs = (tr_occ *)xrealloc(b->occs, b->cap * sizeof(tr_occ));
    }
    b->terms[b->count] = t;
    b->occs[b->count] = occ;
    b->count++;
  }
  if (enqueue) {
    if (I->q_tail == I->q_cap) {
      I->q_cap *= 2;
      I->q_terms = (tr_term *)xrealloc(I->q_terms, I->q_cap * sizeof(tr_term));
      I->q_occs = (tr_occ *)xrealloc(I->q_occs, I->q_cap * sizeof(tr_occ));
    }
    I->q_terms[I->q_tail] = t;
    I->q_occs[I->q_tail] = occ;
    I->q_tail++;
  }
  return true;
}

typedef struct {
  uint64_t total_firings;
  uint64_t firings_fo;
  uint64_t firings_apply;
  uint64_t firings_text;
  uint64_t firings_absent;
  uint64_t total_derived_atoms;
  uint64_t fire_ns;
  uint64_t route_host;
  uint64_t route_x86;
  uint64_t route_checked;
  uint64_t route_other;
  uint64_t ref_checks;
  uint64_t ref_mismatches;
  uint64_t *per_rule_firings;
} EngineStats;

/* Fast ground-store pattern matcher matching TR_APP, TR_LAM, (@text $x),
 * and (lam (@apply $f ^0)) — every accepted candidate is verified by tr_fire_ext! */
static bool pat_match(const tr_ctx *ctx, const HolProg *P, tr_term pat, tr_term val,
                      tr_term *env, bool *bound) {
  tr_kind pk = tr_term_kind(ctx, pat);
  if (pk == TR_LOCAL) {
    uint32_t idx = tr_term_index(ctx, pat);
    if (bound[idx]) return env[idx] == val;
    env[idx] = val;
    bound[idx] = true;
    return true;
  }
  if (pk == TR_LAM) {
    if (tr_term_kind(ctx, val) != TR_LAM) return false;
    tr_term pbody = tr_term_arg(ctx, pat, 0);
    if (tr_term_kind(ctx, pbody) == TR_APP) {
      uint32_t ps = tr_term_symbol(ctx, pbody);
      if (ps == P->sym_text) {
        tr_term sub = tr_term_arg(ctx, pbody, 0);
        return pat_match(ctx, P, sub, tr_term_arg(ctx, val, 0), env, bound);
      }
      if (ps == P->sym_apply && tr_term_arity(ctx, pbody) == 2 &&
          tr_term_kind(ctx, tr_term_arg(ctx, pbody, 1)) == TR_BVAR &&
          tr_bvar_index(ctx, tr_term_arg(ctx, pbody, 1)) == 0) {
        /* (lam (@apply $f ^0)) matches any TR_LAM by binding $f := val */
        tr_term fn_pat = tr_term_arg(ctx, pbody, 0);
        return pat_match(ctx, P, fn_pat, val, env, bound);
      }
    }
    return pat_match(ctx, P, pbody, tr_term_arg(ctx, val, 0), env, bound);
  }
  if (pk == TR_APP) {
    if (tr_term_kind(ctx, val) != TR_APP) return false;
    if (tr_term_symbol(ctx, pat) != tr_term_symbol(ctx, val)) return false;
    uint32_t ar = tr_term_arity(ctx, pat);
    for (uint32_t i = 0; i < ar; i++) {
      if (!pat_match(ctx, P, tr_term_arg(ctx, pat, i), tr_term_arg(ctx, val, i), env, bound))
        return false;
    }
    return true;
  }
  return pat == val;
}

/* Instantiate a make/guard pattern in C ONLY for O(1) pre-filtering (set-store
 * duplicate skip & guard pre-check). Returns TR_NONE if pattern contains @apply
 * or @text (in which case we always delegate directly to tr_fire_ext). */
static tr_term inst_fo_preview(tr_ctx *ctx, const HolProg *P, tr_term pat,
                               const tr_term *env, const bool *bound) {
  tr_kind pk = tr_term_kind(ctx, pat);
  if (pk == TR_LOCAL) {
    uint32_t idx = tr_term_index(ctx, pat);
    return bound[idx] ? env[idx] : TR_NONE;
  }
  if (pk == TR_LAM) {
    tr_term b = tr_term_arg(ctx, pat, 0);
    if (tr_term_kind(ctx, b) == TR_APP) {
      uint32_t s = tr_term_symbol(ctx, b);
      if (s == P->sym_text) {
        tr_term inner = inst_fo_preview(ctx, P, tr_term_arg(ctx, b, 0), env, bound);
        return inner == TR_NONE ? TR_NONE : tr_lam(ctx, inner);
      }
    }
    /* Lifting under lam without @text: let tr_fire_ext compute it */
    return TR_NONE;
  }
  if (pk == TR_APP) {
    uint32_t s = tr_term_symbol(ctx, pat);
    if (s == P->sym_apply || s == P->sym_text) return TR_NONE;
    uint32_t ar = tr_term_arity(ctx, pat);
    if (ar == 0) return pat;
    tr_term stack_args[16];
    tr_term *args = ar <= 16 ? stack_args : (tr_term *)xmalloc(ar * sizeof(tr_term));
    bool ok = true;
    for (uint32_t i = 0; i < ar; i++) {
      args[i] = inst_fo_preview(ctx, P, tr_term_arg(ctx, pat, i), env, bound);
      if (args[i] == TR_NONE) { ok = false; break; }
    }
    tr_term r = ok ? tr_app(ctx, s, args) : TR_NONE;
    if (ar > 16) free(args);
    return r;
  }
  return pat;
}

typedef struct {
  tr_ctx *ctx;
  tr_state *st;
  const HolProg *P;
  StoreIdx *idx;
  EngineStats *stats;
  uint32_t ridx;
  const HolRule *R;
  uint32_t fixed_leg;
  tr_occ chosen_occs[MAX_READS];
  /* Optional callback for newly emitted rows in THIS run_to_fixpoint call */
  void (*on_new_row)(tr_term row, void *ud);
  void *on_new_ud;
} JoinCtx;

static void try_fire_rule(JoinCtx *J, const tr_term *env, const bool *bound) {
  const HolRule *R = J->R;
  /* Fast guard pre-filter (all guards still verified by tr_fire_ext!) */
  for (uint32_t g = 0; g < R->nguards; g++) {
    const tr_guard *gd = &R->guards[g];
    if (gd->kind == TR_G_DIFFERENT) {
      tr_term a = inst_fo_preview(J->ctx, J->P, gd->a, env, bound);
      tr_term b = inst_fo_preview(J->ctx, J->P, gd->b, env, bound);
      if (a != TR_NONE && b != TR_NONE && a == b) return;
    } else if (gd->kind == TR_G_ABSENT) {
      tr_term a = inst_fo_preview(J->ctx, J->P, gd->a, env, bound);
      if (a != TR_NONE && sidx_lookup(J->idx, a) != 0) return;
    }
  }
  /* Fast set-store duplicate pre-filter: if all makes preview cleanly and are
   * already present in the set store, firing would produce zero new rows. */
  bool all_present = true;
  for (uint32_t m = 0; m < R->nmakes; m++) {
    tr_term mt = inst_fo_preview(J->ctx, J->P, R->makes[m], env, bound);
    if (mt == TR_NONE || sidx_lookup(J->idx, mt) == 0) {
      all_present = false;
      break;
    }
  }
  if (all_present) return;

  tr_use reads[MAX_READS];
  for (uint32_t i = 0; i < R->nreads; i++) {
    reads[i].pattern = R->reads[i];
    reads[i].occ = J->chosen_occs[i];
  }
  tr_make makes[MAX_MAKES];
  for (uint32_t i = 0; i < R->nmakes; i++) {
    makes[i].label = R->makes[i];
    makes[i].id = 0;
    makes[i].schema_locals = 0;
  }
  tr_firing f;
  memset(&f, 0, sizeof(f));
  f.locals = R->nlocals;
  f.reads = reads;
  f.nreads = R->nreads;
  f.makes = makes;
  f.nmakes = R->nmakes;
  f.guards = R->nguards ? R->guards : NULL;
  f.nguards = R->nguards;

  tr_firing_ext ext;
  memset(&ext, 0, sizeof(ext));
  tr_occ made_buf[MAX_MAKES];
  tr_result res;
  memset(&res, 0, sizeof(res));
  res.made = made_buf;

  uint64_t t0 = now_ns();
  tr_verdict v = tr_fire_ext(J->st, &f, &ext, &res);
  uint64_t t1 = now_ns();
  J->stats->fire_ns += (t1 - t0);

  if (v == TR_ADMITTED) {
    J->stats->total_firings++;
    if (J->stats->per_rule_firings) J->stats->per_rule_firings[J->ridx]++;
    if (R->has_apply) J->stats->firings_apply++;
    else if (R->has_text) J->stats->firings_text++;
    else J->stats->firings_fo++;
    if (R->has_absent) J->stats->firings_absent++;
    switch (res.decision_route) {
      case TR_DECISION_HOST:
      case TR_DECISION_HOST_RESUME: J->stats->route_host++; break;
      case TR_DECISION_X86:
      case TR_DECISION_VERICORE:    J->stats->route_x86++; break;
      case TR_DECISION_CHECKED:     J->stats->route_checked++; break;
      default:                      J->stats->route_other++; break;
    }
    for (uint32_t m = 0; m < R->nmakes; m++) {
      tr_occ mo = made_buf[m];
      tr_term lbl = TR_NONE;
      if (tr_present(J->st, mo, &lbl)) {
        if (sidx_add_row(J->idx, J->ctx, lbl, mo, true)) {
          J->stats->total_derived_atoms++;
          if (J->on_new_row) J->on_new_row(lbl, J->on_new_ud);
        }
      }
    }
  }
}

static void join_rec(JoinCtx *J, uint32_t leg, const tr_term *env_in, const bool *bound_in) {
  const HolRule *R = J->R;
  if (leg == R->nreads) {
    try_fire_rule(J, env_in, bound_in);
    return;
  }
  if (leg == J->fixed_leg) {
    join_rec(J, leg + 1, env_in, bound_in);
    return;
  }
  /* Fast O(1) exact lookup when leg pattern is already fully ground under env_in! */
  tr_term ground_pat = inst_fo_preview(J->ctx, J->P, R->reads[leg], env_in, bound_in);
  if (ground_pat != TR_NONE) {
    tr_occ occ = sidx_lookup(J->idx, ground_pat);
    if (occ != 0) {
      J->chosen_occs[leg] = occ;
      join_rec(J, leg + 1, env_in, bound_in);
    }
    return;
  }

  uint32_t sym = R->read_syms[leg];
  if (sym >= J->idx->nbuckets || J->idx->buckets[sym].count == 0) return;
  /* Snapshot bucket (terms, occs) before recursing so sidx_add_row reallocs are safe! */
  uint32_t cnt = J->idx->buckets[sym].count;
  tr_term stack_t[64];
  tr_occ stack_o[64];
  tr_term *ts = cnt <= 64 ? stack_t : (tr_term *)xmalloc(cnt * sizeof(tr_term));
  tr_occ *os = cnt <= 64 ? stack_o : (tr_occ *)xmalloc(cnt * sizeof(tr_occ));
  memcpy(ts, J->idx->buckets[sym].terms, cnt * sizeof(tr_term));
  memcpy(os, J->idx->buckets[sym].occs, cnt * sizeof(tr_occ));

  for (uint32_t i = 0; i < cnt; i++) {
    tr_term env[MAX_LOCALS];
    bool bound[MAX_LOCALS];
    memcpy(env, env_in, R->nlocals * sizeof(tr_term));
    memcpy(bound, bound_in, R->nlocals * sizeof(bool));
    if (pat_match(J->ctx, J->P, R->reads[leg], ts[i], env, bound)) {
      J->chosen_occs[leg] = os[i];
      join_rec(J, leg + 1, env, bound);
    }
  }
  if (cnt > 64) { free(ts); free(os); }
}

static void seed_rows(tr_state *st, StoreIdx *idx, const tr_term *rows, uint32_t nrows,
                      bool enqueue) {
  if (nrows == 0) return;
  tr_ctx *ctx = tr_state_ctx(st);
  /* Filter out rows already in set store */
  tr_make stack_m[32];
  tr_make *makes = nrows <= 32 ? stack_m : (tr_make *)xmalloc(nrows * sizeof(tr_make));
  uint32_t nnew = 0;
  for (uint32_t i = 0; i < nrows; i++) {
    if (sidx_lookup(idx, rows[i]) == 0) {
      bool dup = false;
      for (uint32_t j = 0; j < nnew; j++) {
        if (makes[j].label == rows[i]) { dup = true; break; }
      }
      if (!dup) {
        makes[nnew].label = rows[i];
        makes[nnew].id = 0;
        makes[nnew].schema_locals = 0;
        nnew++;
      }
    }
  }
  if (nnew > 0) {
    tr_occ stack_o[32];
    tr_occ *made_o = nnew <= 32 ? stack_o : (tr_occ *)xmalloc(nnew * sizeof(tr_occ));
    tr_firing f;
    memset(&f, 0, sizeof(f));
    f.makes = makes;
    f.nmakes = nnew;
    tr_firing_ext ext;
    memset(&ext, 0, sizeof(ext));
    tr_result res;
    memset(&res, 0, sizeof(res));
    res.made = made_o;
    tr_verdict v = tr_fire_ext(st, &f, &ext, &res);
    if (v != TR_ADMITTED) die("seed_rows failed");
    for (uint32_t i = 0; i < nnew; i++) {
      tr_term lbl = TR_NONE;
      if (tr_present(st, made_o[i], &lbl)) {
        sidx_add_row(idx, ctx, lbl, made_o[i], enqueue);
      }
    }
    if (nnew > 32) free(made_o);
  }
  if (nrows > 32) free(makes);
}

static void run_to_fixpoint(tr_state *st, const HolProg *P, StoreIdx *idx,
                            EngineStats *stats,
                            void (*on_new_row)(tr_term, void *), void *ud) {
  tr_ctx *ctx = tr_state_ctx(st);
  while (idx->q_head < idx->q_tail) {
    tr_term row = idx->q_terms[idx->q_head];
    tr_occ occ = idx->q_occs[idx->q_head];
    idx->q_head++;
    if (tr_term_kind(ctx, row) != TR_APP) continue;
    uint32_t sym = tr_term_symbol(ctx, row);
    if (sym >= P->max_sym) continue;
    uint32_t ntrig = P->triggers[sym].count;
    for (uint32_t t = 0; t < ntrig; t++) {
      uint32_t ridx = P->triggers[sym].rule_idx[t];
      uint32_t leg = P->triggers[sym].leg_idx[t];
      const HolRule *R = &P->rules[ridx];
      tr_term env[MAX_LOCALS];
      bool bound[MAX_LOCALS];
      memset(bound, 0, R->nlocals * sizeof(bool));
      if (!pat_match(ctx, P, R->reads[leg], row, env, bound)) continue;
      JoinCtx J;
      J.ctx = ctx;
      J.st = st;
      J.P = P;
      J.idx = idx;
      J.stats = stats;
      J.ridx = ridx;
      J.R = R;
      J.fixed_leg = leg;
      J.chosen_occs[leg] = occ;
      J.on_new_row = on_new_row;
      J.on_new_ud = ud;
      join_rec(&J, 0, env, bound);
    }
  }
}

/* Cross-check fixpoint against tc_find_matches (ground-truth reference matcher) */
static void verify_fixpoint_ref(const tr_state *st, const HolProg *P,
                                const StoreIdx *idx, EngineStats *stats) {
  stats->ref_checks++;
  tc_match_list ml = {0};
  tc_find_matches(st, &P->tc_prog, &ml);
  for (size_t i = 0; i < ml.count; i++) {
    const tc_match *m = &ml.items[i];
    for (size_t j = 0; j < m->nmakes; j++) {
      tr_term lbl = TR_NONE;
      if (tr_present(m->next, m->made_ids[j], &lbl)) {
        if (sidx_lookup(idx, lbl) == 0) {
          stats->ref_mismatches++;
          fprintf(stderr, "REF MISMATCH on rule %s: missed row ", P->rules[m->rule_idx].name);
          tc_print_sexpr(stderr, tr_state_ctx(st), lbl);
          fprintf(stderr, "\n");
        }
      }
    }
  }
  tc_match_list_free(&ml);
}

/* ============================================================================
 * 4. HOL Kernel Session: Persistent Signature Board + Verified Caches + Rules
 * ========================================================================== */

typedef struct {
  uint32_t *ids;
  uint32_t n;
} DepSet;

static DepSet deps_empty(void) { DepSet d = {NULL, 0}; return d; }

static DepSet deps_single(uint32_t id) {
  DepSet d;
  d.ids = (uint32_t *)xmalloc(sizeof(uint32_t));
  d.ids[0] = id;
  d.n = 1;
  return d;
}

static DepSet deps_clone(DepSet a) {
  if (a.n == 0) return deps_empty();
  DepSet d;
  d.ids = (uint32_t *)xmalloc(a.n * sizeof(uint32_t));
  memcpy(d.ids, a.ids, a.n * sizeof(uint32_t));
  d.n = a.n;
  return d;
}

static DepSet deps_union(DepSet a, DepSet b) {
  if (a.n == 0) return deps_clone(b);
  if (b.n == 0) return deps_clone(a);
  uint32_t *out = (uint32_t *)xmalloc((a.n + b.n) * sizeof(uint32_t));
  uint32_t i = 0, j = 0, k = 0;
  while (i < a.n && j < b.n) {
    if (a.ids[i] < b.ids[j]) out[k++] = a.ids[i++];
    else if (b.ids[j] < a.ids[i]) out[k++] = b.ids[j++];
    else { out[k++] = a.ids[i++]; j++; }
  }
  while (i < a.n) out[k++] = a.ids[i++];
  while (j < b.n) out[k++] = b.ids[j++];
  DepSet d = {out, k};
  return d;
}

/* Simple tr_term -> tr_term open-addressing hash map */
typedef struct {
  tr_term key;
  tr_term val;
} TermMapSlot;

typedef struct {
  TermMapSlot *slots;
  uint32_t cap, count;
} TermMap;

static void tmap_init(TermMap *M, uint32_t cap) {
  M->cap = cap ? cap : 1024;
  M->count = 0;
  M->slots = (TermMapSlot *)xcalloc(M->cap, sizeof(TermMapSlot));
}

static void tmap_free(TermMap *M) { free(M->slots); M->slots = NULL; }

static void tmap_grow(TermMap *M) {
  uint32_t old_cap = M->cap;
  TermMapSlot *old = M->slots;
  M->cap = old_cap * 2;
  M->slots = (TermMapSlot *)xcalloc(M->cap, sizeof(TermMapSlot));
  uint32_t mask = M->cap - 1;
  for (uint32_t i = 0; i < old_cap; i++) {
    if (old[i].key != TR_NONE) {
      uint32_t h = hash_u32(old[i].key) & mask;
      while (M->slots[h].key != TR_NONE) h = (h + 1) & mask;
      M->slots[h] = old[i];
    }
  }
  free(old);
}

static void tmap_put(TermMap *M, tr_term key, tr_term val) {
  if ((M->count + 1) * 10 >= M->cap * 7) tmap_grow(M);
  uint32_t mask = M->cap - 1;
  uint32_t h = hash_u32(key) & mask;
  while (M->slots[h].key != TR_NONE) {
    if (M->slots[h].key == key) { M->slots[h].val = val; return; }
    h = (h + 1) & mask;
  }
  M->slots[h].key = key;
  M->slots[h].val = val;
  M->count++;
}

static tr_term tmap_get(const TermMap *M, tr_term key) {
  uint32_t mask = M->cap - 1;
  uint32_t h = hash_u32(key) & mask;
  while (M->slots[h].key != TR_NONE) {
    if (M->slots[h].key == key) return M->slots[h].val;
    h = (h + 1) & mask;
  }
  return TR_NONE;
}

/* Canonical sequent key: (concl, sorted distinct hyps) for session axiom linking */
typedef struct {
  tr_term concl;
  tr_term *hyps;
  uint32_t nhyps;
  uint64_t hash;
  DepSet deps;
  uint32_t open_ax_id; /* used in open_assumptions */
} SeqEntry;

static int cmp_tr_term(const void *a, const void *b) {
  tr_term x = *(const tr_term *)a, y = *(const tr_term *)b;
  return (x < y) ? -1 : (x > y ? 1 : 0);
}

static uint64_t seq_hash(tr_term concl, const tr_term *hyps, uint32_t nhyps) {
  uint64_t h = (uint64_t)hash_u32(concl) * 0x9e3779b97f4a7c15ULL;
  for (uint32_t i = 0; i < nhyps; i++) {
    h ^= (uint64_t)hash_u32(hyps[i]) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
  }
  return h ? h : 1;
}

static bool seq_eq(const SeqEntry *e, tr_term concl, const tr_term *hyps, uint32_t nhyps) {
  if (e->concl != concl || e->nhyps != nhyps) return false;
  for (uint32_t i = 0; i < nhyps; i++) if (e->hyps[i] != hyps[i]) return false;
  return true;
}

typedef struct {
  SeqEntry **buckets;
  uint32_t cap, count;
} SeqTable;

static void seqtab_init(SeqTable *T, uint32_t cap) {
  T->cap = cap ? cap : 2048;
  T->count = 0;
  T->buckets = (SeqEntry **)xcalloc(T->cap, sizeof(SeqEntry *));
}

static void seqtab_free(SeqTable *T) {
  for (uint32_t i = 0; i < T->cap; i++) {
    if (T->buckets[i]) {
      free(T->buckets[i]->hyps);
      free(T->buckets[i]->deps.ids);
      free(T->buckets[i]);
    }
  }
  free(T->buckets);
}

static void seqtab_grow(SeqTable *T) {
  uint32_t old_cap = T->cap;
  SeqEntry **old = T->buckets;
  T->cap = old_cap * 2;
  T->buckets = (SeqEntry **)xcalloc(T->cap, sizeof(SeqEntry *));
  uint32_t mask = T->cap - 1;
  for (uint32_t i = 0; i < old_cap; i++) {
    if (old[i]) {
      uint32_t h = (uint32_t)(old[i]->hash & mask);
      while (T->buckets[h]) h = (h + 1) & mask;
      T->buckets[h] = old[i];
    }
  }
  free(old);
}

static SeqEntry *seqtab_find(const SeqTable *T, tr_term concl, const tr_term *hyps, uint32_t nhyps) {
  uint64_t hv = seq_hash(concl, hyps, nhyps);
  uint32_t mask = T->cap - 1;
  uint32_t h = (uint32_t)(hv & mask);
  while (T->buckets[h]) {
    if (T->buckets[h]->hash == hv && seq_eq(T->buckets[h], concl, hyps, nhyps))
      return T->buckets[h];
    h = (h + 1) & mask;
  }
  return NULL;
}

static SeqEntry *seqtab_insert(SeqTable *T, tr_term concl, const tr_term *hyps, uint32_t nhyps, DepSet deps) {
  if ((T->count + 1) * 10 >= T->cap * 7) seqtab_grow(T);
  uint64_t hv = seq_hash(concl, hyps, nhyps);
  uint32_t mask = T->cap - 1;
  uint32_t h = (uint32_t)(hv & mask);
  while (T->buckets[h]) {
    if (T->buckets[h]->hash == hv && seq_eq(T->buckets[h], concl, hyps, nhyps)) {
      free(deps.ids);
      return T->buckets[h];
    }
    h = (h + 1) & mask;
  }
  SeqEntry *e = (SeqEntry *)xcalloc(1, sizeof(SeqEntry));
  e->concl = concl;
  e->nhyps = nhyps;
  if (nhyps) {
    e->hyps = (tr_term *)xmalloc(nhyps * sizeof(tr_term));
    memcpy(e->hyps, hyps, nhyps * sizeof(tr_term));
  }
  e->hash = hv;
  e->deps = deps;
  T->buckets[h] = e;
  T->count++;
  return e;
}

/* Cached symbol IDs for constructing/deconstructing HOL terms */
typedef struct {
  uint32_t g, q;
  uint32_t tyvar, tyapp, tnil, tcons;
  uint32_t var, kconst, comb, kabs;
  uint32_t hnil, hcons, snil, scons, nnil, ncons;
  uint32_t z, s;
  uint32_t sch_lam, sch_body;
  uint32_t is_bvar;
  uint32_t hol_ty, hol_tm, hol_thm;
  uint32_t tyop_taken, tyop_arity, const_taken, const_scheme;
  uint32_t cmd_tyvar, cmd_tyop, cmd_var, cmd_const, cmd_comb, cmd_abs;
  uint32_t cmd_refl, cmd_trans, cmd_mkcomb, cmd_absthm, cmd_beta;
  uint32_t cmd_assume, cmd_eqmp, cmd_deduct, cmd_inst, cmd_inst_type;
  uint32_t cmd_decl_tyop, cmd_decl_const, cmd_def_const, cmd_def_typeop;
  uint32_t cmd_axiom, cmd_export;
  uint32_t out_ty, out_tm, out_thm, out_export;
  uint32_t out_decl_tyop, out_decl_const, out_def_const, out_typeop;
  /* Prebuilt constants */
  tr_term t_bvar0, t_is_bvar0;
  tr_term t_tnil, t_hnil, t_snil, t_nnil, t_z;
  tr_term t_nm_bool, t_nm_arrow, t_nm_eq;
  tr_term t_ty_bool;
} HolSyms;

static void hol_syms_init(tr_ctx *ctx, HolSyms *S) {
  S->g = tr_symbol(ctx, "g", 1);
  S->q = tr_symbol(ctx, "q", 1);
  S->tyvar = tr_symbol(ctx, "tyvar", 1);
  S->tyapp = tr_symbol(ctx, "tyapp", 2);
  S->tnil = tr_symbol(ctx, "tnil", 0);
  S->tcons = tr_symbol(ctx, "tcons", 2);
  S->var = tr_symbol(ctx, "var", 2);
  S->kconst = tr_symbol(ctx, "const", 2);
  S->comb = tr_symbol(ctx, "comb", 2);
  S->kabs = tr_symbol(ctx, "abs", 2);
  S->hnil = tr_symbol(ctx, "hnil", 0);
  S->hcons = tr_symbol(ctx, "hcons", 2);
  S->snil = tr_symbol(ctx, "snil", 0);
  S->scons = tr_symbol(ctx, "scons", 3);
  S->nnil = tr_symbol(ctx, "nnil", 0);
  S->ncons = tr_symbol(ctx, "ncons", 2);
  S->z = tr_symbol(ctx, "z", 0);
  S->s = tr_symbol(ctx, "s", 1);
  S->sch_lam = tr_symbol(ctx, "sch-lam", 1);
  S->sch_body = tr_symbol(ctx, "sch-body", 1);
  S->is_bvar = tr_symbol(ctx, "is-bvar", 1);
  S->hol_ty = tr_symbol(ctx, "hol-ty", 1);
  S->hol_tm = tr_symbol(ctx, "hol-tm", 2);
  S->hol_thm = tr_symbol(ctx, "hol-thm", 2);
  S->tyop_taken = tr_symbol(ctx, "tyop-taken", 1);
  S->tyop_arity = tr_symbol(ctx, "tyop-arity", 2);
  S->const_taken = tr_symbol(ctx, "const-taken", 1);
  S->const_scheme = tr_symbol(ctx, "const-scheme", 2);
  S->cmd_tyvar = tr_symbol(ctx, "cmd-tyvar", 1);
  S->cmd_tyop = tr_symbol(ctx, "cmd-tyop", 2);
  S->cmd_var = tr_symbol(ctx, "cmd-var", 2);
  S->cmd_const = tr_symbol(ctx, "cmd-const", 3);
  S->cmd_comb = tr_symbol(ctx, "cmd-comb", 2);
  S->cmd_abs = tr_symbol(ctx, "cmd-abs", 2);
  S->cmd_refl = tr_symbol(ctx, "cmd-refl", 1);
  S->cmd_trans = tr_symbol(ctx, "cmd-trans", 4);
  S->cmd_mkcomb = tr_symbol(ctx, "cmd-mkcomb", 4);
  S->cmd_absthm = tr_symbol(ctx, "cmd-absthm", 3);
  S->cmd_beta = tr_symbol(ctx, "cmd-beta", 1);
  S->cmd_assume = tr_symbol(ctx, "cmd-assume", 1);
  S->cmd_eqmp = tr_symbol(ctx, "cmd-eqmp", 4);
  S->cmd_deduct = tr_symbol(ctx, "cmd-deduct", 4);
  S->cmd_inst = tr_symbol(ctx, "cmd-inst", 3);
  S->cmd_inst_type = tr_symbol(ctx, "cmd-inst-type", 3);
  S->cmd_decl_tyop = tr_symbol(ctx, "cmd-decl-tyop", 2);
  S->cmd_decl_const = tr_symbol(ctx, "cmd-decl-const", 1);
  S->cmd_def_const = tr_symbol(ctx, "cmd-def-const", 5);
  S->cmd_def_typeop = tr_symbol(ctx, "cmd-def-typeop", 8);
  S->cmd_axiom = tr_symbol(ctx, "cmd-axiom", 2);
  S->cmd_export = tr_symbol(ctx, "cmd-export", 3);
  S->out_ty = tr_symbol(ctx, "out-ty", 1);
  S->out_tm = tr_symbol(ctx, "out-tm", 2);
  S->out_thm = tr_symbol(ctx, "out-thm", 2);
  S->out_export = tr_symbol(ctx, "out-export", 2);
  S->out_decl_tyop = tr_symbol(ctx, "out-decl-tyop", 2);
  S->out_decl_const = tr_symbol(ctx, "out-decl-const", 1);
  S->out_def_const = tr_symbol(ctx, "out-def-const", 4);
  S->out_typeop = tr_symbol(ctx, "out-typeop", 8);

  S->t_bvar0 = tr_bvar(ctx, 0);
  S->t_is_bvar0 = tr_app(ctx, S->is_bvar, &S->t_bvar0);
  S->t_tnil = tr_app(ctx, S->tnil, NULL);
  S->t_hnil = tr_app(ctx, S->hnil, NULL);
  S->t_snil = tr_app(ctx, S->snil, NULL);
  S->t_nnil = tr_app(ctx, S->nnil, NULL);
  S->t_z = tr_app(ctx, S->z, NULL);

  tr_term s_bool = tr_string(ctx, "bool", 4);
  tr_term s_arr = tr_string(ctx, "->", 2);
  tr_term s_eq = tr_string(ctx, "=", 1);
  S->t_nm_bool = tr_app(ctx, S->g, &s_bool);
  S->t_nm_arrow = tr_app(ctx, S->g, &s_arr);
  S->t_nm_eq = tr_app(ctx, S->g, &s_eq);
  tr_term ba[2] = {S->t_nm_bool, S->t_tnil};
  S->t_ty_bool = tr_app(ctx, S->tyapp, ba);
}

static inline tr_term mk1(tr_ctx *c, uint32_t s, tr_term a) { return tr_app(c, s, &a); }
static inline tr_term mk2(tr_ctx *c, uint32_t s, tr_term a, tr_term b) { tr_term x[2] = {a, b}; return tr_app(c, s, x); }
static inline tr_term mk3(tr_ctx *c, uint32_t s, tr_term a, tr_term b, tr_term d) { tr_term x[3] = {a, b, d}; return tr_app(c, s, x); }
static inline tr_term mk4(tr_ctx *c, uint32_t s, tr_term a, tr_term b, tr_term d, tr_term e) { tr_term x[4] = {a, b, d, e}; return tr_app(c, s, x); }

static tr_term mk_nat(tr_ctx *ctx, const HolSyms *S, uint32_t k) {
  tr_term t = S->t_z;
  for (uint32_t i = 0; i < k; i++) t = mk1(ctx, S->s, t);
  return t;
}

static tr_term mk_fun_ty(tr_ctx *ctx, const HolSyms *S, tr_term a, tr_term b) {
  tr_term l1 = mk2(ctx, S->tcons, b, S->t_tnil);
  tr_term l2 = mk2(ctx, S->tcons, a, l1);
  return mk2(ctx, S->tyapp, S->t_nm_arrow, l2);
}

static tr_term mk_eq_ty(tr_ctx *ctx, const HolSyms *S, tr_term ty) {
  return mk_fun_ty(ctx, S, ty, mk_fun_ty(ctx, S, ty, S->t_ty_bool));
}

typedef struct {
  tr_term g;
  tr_term p;
  DepSet deps;
} HolThm;

typedef struct {
  tr_ctx *ctx;
  const HolProg *P;
  HolSyms S;
  tr_backend backend;
  bool verify_ref;
  EngineStats stats;

  /* Persistent signature & declaration board (runs on decl_state!) */
  tr_state *decl_st;
  StoreIdx decl_idx;
  int64_t next_decl_cid;
  uint64_t def_const_fresh, def_const_idemp;
  uint64_t def_typeop_fresh, def_typeop_idemp;
  /* Exact mirrors of committed signature rows on decl_st */
  TermMap tyop_arities;   /* op_nm -> peano nat term */
  TermMap const_schemes;  /* c_nm  -> sch term */

  /* Reusable scratch index for per-inference tr_state */
  StoreIdx scratch_idx;

  /* Verified type/term caches (ONLY populated from out-ty / out-tm of tr_fire_ext!) */
  TermMap verified_ty;    /* ty -> ty */
  TermMap verified_tm;    /* tm -> ty */

  /* Session theorem linking & open assumptions */
  SeqTable exported;
  SeqTable open_ax;
  SeqEntry **open_ax_list;
  uint32_t n_open_ax, open_ax_cap;
  uint64_t total_exports;
  uint64_t total_passed;
  uint64_t total_axioms_linked;
  uint64_t total_axioms_open;
} HolSession;

static void session_init(HolSession *H, tr_ctx *ctx, const HolProg *P,
                         tr_backend backend, bool verify_ref) {
  memset(H, 0, sizeof(*H));
  H->ctx = ctx;
  H->P = P;
  hol_syms_init(ctx, &H->S);
  H->backend = backend;
  H->verify_ref = verify_ref;
  H->stats.per_rule_firings = (uint64_t *)xcalloc(P->nrules, sizeof(uint64_t));

  H->decl_st = tr_state_new(ctx);
  tr_state_set_backend(H->decl_st, backend);
  sidx_init(&H->decl_idx, 4096);
  sidx_init(&H->scratch_idx, 1024);

  tmap_init(&H->tyop_arities, 128);
  tmap_init(&H->const_schemes, 512);
  tmap_init(&H->verified_ty, 4096);
  tmap_init(&H->verified_tm, 65536);
  seqtab_init(&H->exported, 4096);
  seqtab_init(&H->open_ax, 64);

  /* Seed initial rows from .tcalc onto decl_st (no enqueue needed: ground signature) */
  seed_rows(H->decl_st, &H->decl_idx, P->init_rows, P->ninit, false);
  /* Sync mirrors directly from decl_st's seeded rows */
  for (uint32_t i = 0; i < P->ninit; i++) {
    tr_term r = P->init_rows[i];
    if (tr_term_kind(ctx, r) != TR_APP) continue;
    uint32_t sym = tr_term_symbol(ctx, r);
    if (sym == H->S.tyop_arity) {
      tmap_put(&H->tyop_arities, tr_term_arg(ctx, r, 0), tr_term_arg(ctx, r, 1));
    } else if (sym == H->S.const_scheme) {
      tmap_put(&H->const_schemes, tr_term_arg(ctx, r, 0), tr_term_arg(ctx, r, 1));
    }
  }
}

static void session_free(HolSession *H) {
  tr_state_free(H->decl_st);
  sidx_free(&H->decl_idx);
  sidx_free(&H->scratch_idx);
  tmap_free(&H->tyop_arities);
  tmap_free(&H->const_schemes);
  tmap_free(&H->verified_ty);
  tmap_free(&H->verified_tm);
  seqtab_free(&H->exported);
  seqtab_free(&H->open_ax);
  free(H->open_ax_list);
  free(H->stats.per_rule_firings);
}

/* Capture newly emitted row matching target_sym during a single fixpoint run */
typedef struct {
  const tr_ctx *ctx;
  uint32_t target_sym;
  tr_term found;
} RowCatcher;

static void catch_row_cb(tr_term row, void *ud) {
  RowCatcher *C = (RowCatcher *)ud;
  if (C->found == TR_NONE && tr_term_kind(C->ctx, row) == TR_APP &&
      tr_term_symbol(C->ctx, row) == C->target_sym) {
    C->found = row;
  }
}

/* Run a single scratch inference on a fresh tr_state */
static tr_term run_scratch_cmd(HolSession *H, const tr_term *seeds, uint32_t nseeds,
                               uint32_t want_out_sym) {
  tr_state *st = tr_state_new(H->ctx);
  tr_state_set_backend(st, H->backend);
  sidx_reset(&H->scratch_idx);

  /* Always include (is-bvar ^0) as base witness */
  tr_term stack_rows[64];
  tr_term *all = (nseeds + 1) <= 64 ? stack_rows : (tr_term *)xmalloc((nseeds + 1) * sizeof(tr_term));
  all[0] = H->S.t_is_bvar0;
  for (uint32_t i = 0; i < nseeds; i++) all[i + 1] = seeds[i];
  seed_rows(st, &H->scratch_idx, all, nseeds + 1, true);
  if (nseeds + 1 > 64) free(all);

  RowCatcher rc = {H->ctx, want_out_sym, TR_NONE};
  run_to_fixpoint(st, H->P, &H->scratch_idx, &H->stats, catch_row_cb, &rc);
  if (H->verify_ref) verify_fixpoint_ref(st, H->P, &H->scratch_idx, &H->stats);
  tr_state_free(st);
  return rc.found;
}

/* ---- Signature / Declaration Operations on persistent decl_st ---- */

static bool kernel_decl_tyop(HolSession *H, tr_term op_nm, uint32_t arity) {
  tr_term k_tm = mk_nat(H->ctx, &H->S, arity);
  tr_term want_out = mk2(H->ctx, H->S.out_decl_tyop, op_nm, k_tm);
  if (sidx_lookup(&H->decl_idx, want_out) != 0) return true;

  tr_term cmd = mk2(H->ctx, H->S.cmd_decl_tyop, op_nm, k_tm);
  seed_rows(H->decl_st, &H->decl_idx, &cmd, 1, true);
  run_to_fixpoint(H->decl_st, H->P, &H->decl_idx, &H->stats, NULL, NULL);
  if (H->verify_ref) verify_fixpoint_ref(H->decl_st, H->P, &H->decl_idx, &H->stats);

  if (sidx_lookup(&H->decl_idx, want_out) == 0) return false;
  tmap_put(&H->tyop_arities, op_nm, k_tm);
  return true;
}

static bool kernel_decl_const(HolSession *H, tr_term c_nm) {
  tr_term want_out = mk1(H->ctx, H->S.out_decl_const, c_nm);
  if (sidx_lookup(&H->decl_idx, want_out) != 0) return true;

  tr_term cmd = mk1(H->ctx, H->S.cmd_decl_const, c_nm);
  seed_rows(H->decl_st, &H->decl_idx, &cmd, 1, true);
  run_to_fixpoint(H->decl_st, H->P, &H->decl_idx, &H->stats, NULL, NULL);
  if (H->verify_ref) verify_fixpoint_ref(H->decl_st, H->P, &H->decl_idx, &H->stats);

  if (sidx_lookup(&H->decl_idx, want_out) == 0) return false;
  if (tmap_get(&H->const_schemes, c_nm) == TR_NONE) {
    /* Read committed const-scheme directly from decl_idx bucket */
    uint32_t sym = H->S.const_scheme;
    if (sym < H->decl_idx.nbuckets) {
      SymBucket *b = &H->decl_idx.buckets[sym];
      for (uint32_t i = 0; i < b->count; i++) {
        if (tr_term_arg(H->ctx, b->terms[i], 0) == c_nm) {
          tmap_put(&H->const_schemes, c_nm, tr_term_arg(H->ctx, b->terms[i], 1));
          break;
        }
      }
    }
  }
  return true;
}

/* ---- Core Type & Term Formation Rules (all via tr_fire_ext!) ---- */

static bool kernel_tyvar(HolSession *H, tr_term nm, tr_term *out_ty) {
  tr_term cand = mk1(H->ctx, H->S.tyvar, nm);
  if (tmap_get(&H->verified_ty, cand) != TR_NONE) { *out_ty = cand; return true; }
  tr_term cmd = mk1(H->ctx, H->S.cmd_tyvar, nm);
  tr_term out = run_scratch_cmd(H, &cmd, 1, H->S.out_ty);
  if (out == TR_NONE) return false;
  tr_term ty = tr_term_arg(H->ctx, out, 0);
  tmap_put(&H->verified_ty, ty, ty);
  *out_ty = ty;
  return true;
}

static bool kernel_tyop(HolSession *H, tr_term op_nm, const tr_term *args, uint32_t nargs, tr_term *out_ty) {
  if (!kernel_decl_tyop(H, op_nm, nargs)) return false;
  tr_term k_tm = tmap_get(&H->tyop_arities, op_nm);
  if (k_tm == TR_NONE) return false;

  tr_term arg_list = H->S.t_tnil;
  for (uint32_t i = nargs; i > 0; i--)
    arg_list = mk2(H->ctx, H->S.tcons, args[i - 1], arg_list);
  tr_term cand = mk2(H->ctx, H->S.tyapp, op_nm, arg_list);
  if (tmap_get(&H->verified_ty, cand) != TR_NONE) { *out_ty = cand; return true; }

  tr_term stack_seeds[32];
  tr_term *seeds = (nargs + 2) <= 32 ? stack_seeds : (tr_term *)xmalloc((nargs + 2) * sizeof(tr_term));
  uint32_t ns = 0;
  seeds[ns++] = mk2(H->ctx, H->S.tyop_arity, op_nm, k_tm);
  for (uint32_t i = 0; i < nargs; i++) {
    if (tmap_get(&H->verified_ty, args[i]) == TR_NONE) {
      if (nargs + 2 > 32) free(seeds);
      return false;
    }
    seeds[ns++] = mk1(H->ctx, H->S.hol_ty, args[i]);
  }
  seeds[ns++] = mk2(H->ctx, H->S.cmd_tyop, op_nm, arg_list);

  tr_term out = run_scratch_cmd(H, seeds, ns, H->S.out_ty);
  if (nargs + 2 > 32) free(seeds);
  if (out == TR_NONE) return false;
  tr_term ty = tr_term_arg(H->ctx, out, 0);
  tmap_put(&H->verified_ty, ty, ty);
  *out_ty = ty;
  return true;
}

static bool ensure_verified_ty(HolSession *H, tr_term ty) {
  if (tmap_get(&H->verified_ty, ty) != TR_NONE) return true;
  if (tr_term_kind(H->ctx, ty) != TR_APP) return false;
  uint32_t sym = tr_term_symbol(H->ctx, ty);
  if (sym == H->S.tyvar) {
    tr_term out = TR_NONE;
    return kernel_tyvar(H, tr_term_arg(H->ctx, ty, 0), &out);
  }
  if (sym == H->S.tyapp) {
    tr_term op = tr_term_arg(H->ctx, ty, 0);
    tr_term al = tr_term_arg(H->ctx, ty, 1);
    tr_term args[32];
    uint32_t n = 0;
    while (tr_term_kind(H->ctx, al) == TR_APP && tr_term_symbol(H->ctx, al) == H->S.tcons) {
      if (n >= 32) die("too many type args");
      args[n] = tr_term_arg(H->ctx, al, 0);
      if (!ensure_verified_ty(H, args[n])) return false;
      n++;
      al = tr_term_arg(H->ctx, al, 1);
    }
    tr_term out = TR_NONE;
    return kernel_tyop(H, op, args, n, &out);
  }
  return false;
}

/* Untrusted witness finder: match polymorphic scheme against target type to
 * produce type argument list; hol/tm.const + sch/step independently verify it! */
static bool match_sch_body(const tr_ctx *ctx, const HolSyms *S, tr_term pat, tr_term tgt,
                           uint32_t depth, tr_term *bound, bool *has_bound) {
  tr_kind pk = tr_term_kind(ctx, pat);
  if (pk == TR_BVAR) {
    uint64_t idx = tr_bvar_index(ctx, pat);
    if (idx >= depth) return false;
    uint32_t slot = (uint32_t)(depth - 1 - idx);
    if (has_bound[slot]) return bound[slot] == tgt;
    bound[slot] = tgt;
    has_bound[slot] = true;
    return true;
  }
  if (pk == TR_APP) {
    if (tr_term_kind(ctx, tgt) != TR_APP) return false;
    if (tr_term_symbol(ctx, pat) != tr_term_symbol(ctx, tgt)) return false;
    uint32_t ar = tr_term_arity(ctx, pat);
    for (uint32_t i = 0; i < ar; i++) {
      if (!match_sch_body(ctx, S, tr_term_arg(ctx, pat, i), tr_term_arg(ctx, tgt, i),
                          depth, bound, has_bound))
        return false;
    }
    return true;
  }
  return pat == tgt;
}

static bool kernel_tm_var(HolSession *H, tr_term nm, tr_term ty, tr_term *out_tm) {
  tr_term cand = mk2(H->ctx, H->S.var, nm, ty);
  if (tmap_get(&H->verified_tm, cand) == ty) { *out_tm = cand; return true; }
  if (!ensure_verified_ty(H, ty)) return false;
  tr_term seeds[2] = { mk1(H->ctx, H->S.hol_ty, ty), mk2(H->ctx, H->S.cmd_var, nm, ty) };
  tr_term out = run_scratch_cmd(H, seeds, 2, H->S.out_tm);
  if (out == TR_NONE) return false;
  tr_term tm = tr_term_arg(H->ctx, out, 0);
  tr_term rty = tr_term_arg(H->ctx, out, 1);
  tmap_put(&H->verified_tm, tm, rty);
  *out_tm = tm;
  return true;
}

static bool kernel_tm_const(HolSession *H, tr_term c_nm, tr_term ty, tr_term *out_tm) {
  if (!kernel_decl_const(H, c_nm)) return false;
  tr_term cand = mk2(H->ctx, H->S.kconst, c_nm, ty);
  if (tmap_get(&H->verified_tm, cand) == ty) { *out_tm = cand; return true; }
  if (!ensure_verified_ty(H, ty)) return false;
  tr_term sch = tmap_get(&H->const_schemes, c_nm);
  if (sch == TR_NONE) return false;

  /* Unwrap sch-lam layers to find depth and body */
  tr_term cur = sch;
  uint32_t depth = 0;
  while (tr_term_kind(H->ctx, cur) == TR_APP && tr_term_symbol(H->ctx, cur) == H->S.sch_lam) {
    tr_term lam = tr_term_arg(H->ctx, cur, 0);
    if (tr_term_kind(H->ctx, lam) != TR_LAM) return false;
    cur = tr_term_arg(H->ctx, lam, 0);
    depth++;
  }
  if (tr_term_kind(H->ctx, cur) != TR_APP || tr_term_symbol(H->ctx, cur) != H->S.sch_body)
    return false;
  tr_term pat = tr_term_arg(H->ctx, cur, 0);
  if (depth > 32) die("scheme depth > 32");
  tr_term bound[32];
  bool has_bound[32];
  memset(has_bound, 0, sizeof(has_bound));
  if (!match_sch_body(H->ctx, &H->S, pat, ty, depth, bound, has_bound))
    return false;
  /* Any unconstrained type parameter defaults to bool */
  for (uint32_t i = 0; i < depth; i++) {
    if (!has_bound[i]) bound[i] = H->S.t_ty_bool;
    if (!ensure_verified_ty(H, bound[i])) return false;
  }
  tr_term tyargs = H->S.t_tnil;
  for (uint32_t i = depth; i > 0; i--)
    tyargs = mk2(H->ctx, H->S.tcons, bound[i - 1], tyargs);

  tr_term seeds[40];
  uint32_t ns = 0;
  seeds[ns++] = mk2(H->ctx, H->S.const_scheme, c_nm, sch);
  seeds[ns++] = mk1(H->ctx, H->S.hol_ty, ty);
  for (uint32_t i = 0; i < depth; i++)
    seeds[ns++] = mk1(H->ctx, H->S.hol_ty, bound[i]);
  seeds[ns++] = mk3(H->ctx, H->S.cmd_const, c_nm, ty, tyargs);

  tr_term out = run_scratch_cmd(H, seeds, ns, H->S.out_tm);
  if (out == TR_NONE) return false;
  tr_term tm = tr_term_arg(H->ctx, out, 0);
  tr_term rty = tr_term_arg(H->ctx, out, 1);
  tmap_put(&H->verified_tm, tm, rty);
  *out_tm = tm;
  return true;
}

static bool kernel_tm_comb(HolSession *H, tr_term f, tr_term tf, tr_term x, tr_term tx,
                           tr_term *out_tm, tr_term *out_ty) {
  if (tmap_get(&H->verified_tm, f) != tf || tmap_get(&H->verified_tm, x) != tx) return false;
  tr_term cand = mk2(H->ctx, H->S.comb, f, x);
  tr_term cached_ty = tmap_get(&H->verified_tm, cand);
  if (cached_ty != TR_NONE) { *out_tm = cand; *out_ty = cached_ty; return true; }

  tr_term seeds[3] = {
    mk2(H->ctx, H->S.hol_tm, f, tf),
    mk2(H->ctx, H->S.hol_tm, x, tx),
    mk2(H->ctx, H->S.cmd_comb, f, x)
  };
  tr_term out = run_scratch_cmd(H, seeds, 3, H->S.out_tm);
  if (out == TR_NONE) return false;
  tr_term tm = tr_term_arg(H->ctx, out, 0);
  tr_term ty = tr_term_arg(H->ctx, out, 1);
  tmap_put(&H->verified_tm, tm, ty);
  *out_tm = tm;
  *out_ty = ty;
  return true;
}

static bool kernel_tm_abs(HolSession *H, tr_term v_nm, tr_term v_ty, tr_term body, tr_term body_ty,
                          tr_term *out_tm, tr_term *out_ty) {
  tr_term v_tm = TR_NONE;
  if (!kernel_tm_var(H, v_nm, v_ty, &v_tm)) return false;
  if (tmap_get(&H->verified_tm, body) != body_ty) return false;
  tr_term seeds[3] = {
    mk2(H->ctx, H->S.hol_tm, v_tm, v_ty),
    mk2(H->ctx, H->S.hol_tm, body, body_ty),
    mk2(H->ctx, H->S.cmd_abs, v_tm, body)
  };
  tr_term out = run_scratch_cmd(H, seeds, 3, H->S.out_tm);
  if (out == TR_NONE) return false;
  tr_term tm = tr_term_arg(H->ctx, out, 0);
  tr_term ty = tr_term_arg(H->ctx, out, 1);
  tmap_put(&H->verified_tm, tm, ty);
  *out_tm = tm;
  *out_ty = ty;
  return true;
}

static bool var_occurs_free(const tr_ctx *ctx, const HolSyms *S, tr_term v, tr_term t) {
  tr_kind k = tr_term_kind(ctx, t);
  if (k == TR_LAM) return var_occurs_free(ctx, S, v, tr_term_arg(ctx, t, 0));
  if (k != TR_APP) return false;
  uint32_t sym = tr_term_symbol(ctx, t);
  if (sym == S->var) return t == v;
  if (sym == S->kconst) return false;
  if (sym == S->comb)
    return var_occurs_free(ctx, S, v, tr_term_arg(ctx, t, 0)) ||
           var_occurs_free(ctx, S, v, tr_term_arg(ctx, t, 1));
  if (sym == S->kabs)
    return var_occurs_free(ctx, S, v, tr_term_arg(ctx, t, 1));
  return false;
}

/* Recursively verify (hol-tm tm ty) via hol/tm.* rules if not yet in verified_tm cache */
static bool ensure_verified_tm(HolSession *H, tr_term tm, tr_term *out_ty) {
  tr_term cached = tmap_get(&H->verified_tm, tm);
  if (cached != TR_NONE) { if (out_ty) *out_ty = cached; return true; }
  if (tr_term_kind(H->ctx, tm) != TR_APP) return false;
  uint32_t sym = tr_term_symbol(H->ctx, tm);
  if (sym == H->S.var) {
    tr_term nm = tr_term_arg(H->ctx, tm, 0);
    tr_term ty = tr_term_arg(H->ctx, tm, 1);
    tr_term res = TR_NONE;
    if (!kernel_tm_var(H, nm, ty, &res)) return false;
    if (out_ty) *out_ty = ty;
    return true;
  }
  if (sym == H->S.kconst) {
    tr_term nm = tr_term_arg(H->ctx, tm, 0);
    tr_term ty = tr_term_arg(H->ctx, tm, 1);
    tr_term res = TR_NONE;
    if (!kernel_tm_const(H, nm, ty, &res)) return false;
    if (out_ty) *out_ty = ty;
    return true;
  }
  if (sym == H->S.comb) {
    tr_term f = tr_term_arg(H->ctx, tm, 0);
    tr_term x = tr_term_arg(H->ctx, tm, 1);
    tr_term tf = TR_NONE, tx = TR_NONE, rtm = TR_NONE, rty = TR_NONE;
    if (!ensure_verified_tm(H, f, &tf)) return false;
    if (!ensure_verified_tm(H, x, &tx)) return false;
    if (!kernel_tm_comb(H, f, tf, x, tx, &rtm, &rty)) return false;
    if (out_ty) *out_ty = rty;
    return true;
  }
  if (sym == H->S.kabs) {
    tr_term a = tr_term_arg(H->ctx, tm, 0);
    tr_term lam = tr_term_arg(H->ctx, tm, 1);
    if (tr_term_kind(H->ctx, lam) != TR_LAM) return false;
    if (!ensure_verified_ty(H, a)) return false;
    /* Pick a fresh global variable name not occurring free in lam */
    char buf[32];
    tr_term fv_nm = TR_NONE, fv_tm = TR_NONE;
    for (uint32_t id = 0; ; id++) {
      snprintf(buf, sizeof(buf), "__fv_%u", id);
      tr_term s = tr_string(H->ctx, buf, strlen(buf));
      fv_nm = mk1(H->ctx, H->S.g, s);
      fv_tm = mk2(H->ctx, H->S.var, fv_nm, a);
      if (!var_occurs_free(H->ctx, &H->S, fv_tm, lam)) break;
    }
    tr_term opened = tr_beta_reduce(H->ctx, lam, &fv_tm, 1);
    tr_term bty = TR_NONE, rtm = TR_NONE, rty = TR_NONE;
    if (!ensure_verified_tm(H, opened, &bty)) return false;
    if (!kernel_tm_abs(H, fv_nm, a, opened, bty, &rtm, &rty)) return false;
    if (rtm != tm) return false;
    if (out_ty) *out_ty = rty;
    return true;
  }
  return false;
}

/* ---- Core HOL Theorem Inference Rules (all via tr_fire_ext!) ---- */

static bool dest_eq(const tr_ctx *ctx, const HolSyms *S, tr_term t,
                    tr_term *out_ty, tr_term *out_l, tr_term *out_r) {
  if (tr_term_kind(ctx, t) != TR_APP || tr_term_symbol(ctx, t) != S->comb) return false;
  tr_term fl = tr_term_arg(ctx, t, 0);
  tr_term r = tr_term_arg(ctx, t, 1);
  if (tr_term_kind(ctx, fl) != TR_APP || tr_term_symbol(ctx, fl) != S->comb) return false;
  tr_term eqc = tr_term_arg(ctx, fl, 0);
  tr_term l = tr_term_arg(ctx, fl, 1);
  if (tr_term_kind(ctx, eqc) != TR_APP || tr_term_symbol(ctx, eqc) != S->kconst) return false;
  if (tr_term_arg(ctx, eqc, 0) != S->t_nm_eq) return false;
  tr_term eqty = tr_term_arg(ctx, eqc, 1);
  if (tr_term_kind(ctx, eqty) != TR_APP || tr_term_symbol(ctx, eqty) != S->tyapp) return false;
  if (tr_term_arg(ctx, eqty, 0) != S->t_nm_arrow) return false;
  tr_term args = tr_term_arg(ctx, eqty, 1);
  if (tr_term_kind(ctx, args) != TR_APP || tr_term_symbol(ctx, args) != S->tcons) return false;
  if (out_ty) *out_ty = tr_term_arg(ctx, args, 0);
  if (out_l) *out_l = l;
  if (out_r) *out_r = r;
  return true;
}

static bool kernel_refl(HolSession *H, tr_term t, HolThm *out) {
  tr_term ty = TR_NONE;
  if (!ensure_verified_tm(H, t, &ty)) return false;
  tr_term seeds[2] = { mk2(H->ctx, H->S.hol_tm, t, ty), mk1(H->ctx, H->S.cmd_refl, t) };
  tr_term r = run_scratch_cmd(H, seeds, 2, H->S.out_thm);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_empty();
  return true;
}

static bool kernel_assume(HolSession *H, tr_term p, HolThm *out) {
  tr_term ty = TR_NONE;
  if (!ensure_verified_tm(H, p, &ty)) return false;
  tr_term seeds[2] = { mk2(H->ctx, H->S.hol_tm, p, ty), mk1(H->ctx, H->S.cmd_assume, p) };
  tr_term r = run_scratch_cmd(H, seeds, 2, H->S.out_thm);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_empty();
  return true;
}

static bool kernel_eq_mp(HolSession *H, const HolThm *a, const HolThm *b, HolThm *out) {
  tr_term seeds[3] = {
    mk2(H->ctx, H->S.hol_thm, a->g, a->p),
    mk2(H->ctx, H->S.hol_thm, b->g, b->p),
    mk4(H->ctx, H->S.cmd_eqmp, a->g, a->p, b->g, b->p)
  };
  tr_term r = run_scratch_cmd(H, seeds, 3, H->S.out_thm);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_union(a->deps, b->deps);
  return true;
}

static bool kernel_mk_comb(HolSession *H, const HolThm *a, const HolThm *b, HolThm *out) {
  tr_term seeds[3] = {
    mk2(H->ctx, H->S.hol_thm, a->g, a->p),
    mk2(H->ctx, H->S.hol_thm, b->g, b->p),
    mk4(H->ctx, H->S.cmd_mkcomb, a->g, a->p, b->g, b->p)
  };
  tr_term r = run_scratch_cmd(H, seeds, 3, H->S.out_thm);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_union(a->deps, b->deps);
  return true;
}

static bool kernel_trans(HolSession *H, const HolThm *a, const HolThm *b, HolThm *out) {
  /* If a is an equation, use hol/TRANS directly; else OpenTheory non-eq trans:
   * eqMp (mkComb (refl f) b) a */
  if (dest_eq(H->ctx, &H->S, a->p, NULL, NULL, NULL)) {
    tr_term seeds[3] = {
      mk2(H->ctx, H->S.hol_thm, a->g, a->p),
      mk2(H->ctx, H->S.hol_thm, b->g, b->p),
      mk4(H->ctx, H->S.cmd_trans, a->g, a->p, b->g, b->p)
    };
    tr_term r = run_scratch_cmd(H, seeds, 3, H->S.out_thm);
    if (r == TR_NONE) return false;
    out->g = tr_term_arg(H->ctx, r, 0);
    out->p = tr_term_arg(H->ctx, r, 1);
    out->deps = deps_union(a->deps, b->deps);
    return true;
  }
  if (tr_term_kind(H->ctx, a->p) != TR_APP || tr_term_symbol(H->ctx, a->p) != H->S.comb)
    return false;
  tr_term f = tr_term_arg(H->ctx, a->p, 0);
  HolThm rf = {0}, mc = {0};
  if (!kernel_refl(H, f, &rf)) return false;
  bool ok = kernel_mk_comb(H, &rf, b, &mc);
  free(rf.deps.ids);
  if (!ok) return false;
  ok = kernel_eq_mp(H, &mc, a, out);
  free(mc.deps.ids);
  return ok;
}

static bool kernel_abs_thm(HolSession *H, tr_term v_nm, tr_term v_ty, const HolThm *a, HolThm *out) {
  tr_term v_tm = TR_NONE;
  if (!kernel_tm_var(H, v_nm, v_ty, &v_tm)) return false;
  tr_term seeds[3] = {
    mk2(H->ctx, H->S.hol_tm, v_tm, v_ty),
    mk2(H->ctx, H->S.hol_thm, a->g, a->p),
    mk3(H->ctx, H->S.cmd_absthm, v_tm, a->g, a->p)
  };
  tr_term r = run_scratch_cmd(H, seeds, 3, H->S.out_thm);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_clone(a->deps);
  return true;
}

static bool kernel_beta(HolSession *H, tr_term redex, HolThm *out) {
  tr_term ty = TR_NONE;
  if (!ensure_verified_tm(H, redex, &ty)) return false;
  tr_term seeds[2] = { mk2(H->ctx, H->S.hol_tm, redex, ty), mk1(H->ctx, H->S.cmd_beta, redex) };
  tr_term r = run_scratch_cmd(H, seeds, 2, H->S.out_thm);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_empty();
  return true;
}

static bool kernel_deduct(HolSession *H, const HolThm *a, const HolThm *b, HolThm *out) {
  tr_term seeds[3] = {
    mk2(H->ctx, H->S.hol_thm, a->g, a->p),
    mk2(H->ctx, H->S.hol_thm, b->g, b->p),
    mk4(H->ctx, H->S.cmd_deduct, a->g, a->p, b->g, b->p)
  };
  tr_term r = run_scratch_cmd(H, seeds, 3, H->S.out_thm);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_union(a->deps, b->deps);
  return true;
}

/* Derived sym using ONLY hol/REFL, hol/MK_COMB, hol/EQ_MP! */
static bool kernel_sym(HolSession *H, const HolThm *a, HolThm *out) {
  tr_term ty = TR_NONE, l = TR_NONE, r = TR_NONE;
  if (!dest_eq(H->ctx, &H->S, a->p, &ty, &l, &r)) return false;
  tr_term eq_c = TR_NONE;
  if (!kernel_tm_const(H, H->S.t_nm_eq, mk_eq_ty(H->ctx, &H->S, ty), &eq_c)) return false;
  HolThm req = {0}, rl = {0}, mc1 = {0}, mc2 = {0};
  if (!kernel_refl(H, eq_c, &req)) return false;
  if (!kernel_refl(H, l, &rl)) { free(req.deps.ids); return false; }
  bool ok = kernel_mk_comb(H, &req, a, &mc1);
  free(req.deps.ids);
  if (!ok) { free(rl.deps.ids); return false; }
  ok = kernel_mk_comb(H, &mc1, &rl, &mc2);
  free(mc1.deps.ids);
  if (!ok) { free(rl.deps.ids); return false; }
  ok = kernel_eq_mp(H, &mc2, &rl, out);
  free(mc2.deps.ids);
  free(rl.deps.ids);
  return ok;
}

/* Derived proveHyp using ONLY hol/DEDUCT + hol/EQ_MP! */
static bool kernel_prove_hyp(HolSession *H, const HolThm *a, const HolThm *b, HolThm *out) {
  HolThm ded = {0};
  if (!kernel_deduct(H, a, b, &ded)) return false;
  bool ok = kernel_eq_mp(H, &ded, a, out);
  free(ded.deps.ids);
  return ok;
}

static bool kernel_inst_type(HolSession *H, const HolThm *a,
                             const tr_term *keys, const tr_term *vals, uint32_t npairs,
                             HolThm *out) {
  if (npairs == 0) {
    out->g = a->g; out->p = a->p; out->deps = deps_clone(a->deps);
    return true;
  }
  tr_term s = H->S.t_snil;
  for (uint32_t i = npairs; i > 0; i--)
    s = mk3(H->ctx, H->S.scons, keys[i - 1], vals[i - 1], s);

  tr_term stack_seeds[64];
  tr_term *seeds = (npairs + 2) <= 64 ? stack_seeds : (tr_term *)xmalloc((npairs + 2) * sizeof(tr_term));
  uint32_t ns = 0;
  seeds[ns++] = mk2(H->ctx, H->S.hol_thm, a->g, a->p);
  for (uint32_t i = 0; i < npairs; i++) {
    if (!ensure_verified_ty(H, vals[i])) {
      if (npairs + 2 > 64) free(seeds);
      return false;
    }
    seeds[ns++] = mk1(H->ctx, H->S.hol_ty, vals[i]);
  }
  seeds[ns++] = mk3(H->ctx, H->S.cmd_inst_type, s, a->g, a->p);

  tr_term r = run_scratch_cmd(H, seeds, ns, H->S.out_thm);
  if (npairs + 2 > 64) free(seeds);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_clone(a->deps);
  return true;
}

static bool kernel_inst(HolSession *H, const HolThm *a,
                        const tr_term *vars, const tr_term *vals, uint32_t npairs,
                        HolThm *out) {
  if (npairs == 0) {
    out->g = a->g; out->p = a->p; out->deps = deps_clone(a->deps);
    return true;
  }
  tr_term s = H->S.t_snil;
  for (uint32_t i = npairs; i > 0; i--)
    s = mk3(H->ctx, H->S.scons, vars[i - 1], vals[i - 1], s);

  tr_term stack_seeds[128];
  uint32_t cap = npairs * 2 + 2;
  tr_term *seeds = cap <= 128 ? stack_seeds : (tr_term *)xmalloc(cap * sizeof(tr_term));
  uint32_t ns = 0;
  seeds[ns++] = mk2(H->ctx, H->S.hol_thm, a->g, a->p);
  for (uint32_t i = 0; i < npairs; i++) {
    tr_term vty = TR_NONE, uty = TR_NONE;
    if (!ensure_verified_tm(H, vars[i], &vty) || !ensure_verified_tm(H, vals[i], &uty)) {
      if (cap > 128) free(seeds);
      return false;
    }
    seeds[ns++] = mk2(H->ctx, H->S.hol_tm, vars[i], vty);
    seeds[ns++] = mk2(H->ctx, H->S.hol_tm, vals[i], uty);
  }
  seeds[ns++] = mk3(H->ctx, H->S.cmd_inst, s, a->g, a->p);

  tr_term r = run_scratch_cmd(H, seeds, ns, H->S.out_thm);
  if (cap > 128) free(seeds);
  if (r == TR_NONE) return false;
  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);
  out->deps = deps_clone(a->deps);
  return true;
}

/* Collect distinct tyvars of a type in order of first occurrence */
static void collect_tyvars_ty(const tr_ctx *ctx, const HolSyms *S, tr_term ty,
                              tr_term *out, uint32_t *n, uint32_t cap) {
  if (tr_term_kind(ctx, ty) != TR_APP) return;
  uint32_t sym = tr_term_symbol(ctx, ty);
  if (sym == S->tyvar) {
    tr_term a = tr_term_arg(ctx, ty, 0);
    for (uint32_t i = 0; i < *n; i++) if (out[i] == a) return;
    if (*n >= cap) die("too many tyvars in defineConst");
    out[(*n)++] = a;
    return;
  }
  if (sym == S->tyapp) {
    tr_term l = tr_term_arg(ctx, ty, 1);
    while (tr_term_kind(ctx, l) == TR_APP && tr_term_symbol(ctx, l) == S->tcons) {
      collect_tyvars_ty(ctx, S, tr_term_arg(ctx, l, 0), out, n, cap);
      l = tr_term_arg(ctx, l, 1);
    }
  }
}

/* defineConst on persistent decl_st: one definition per name enforced on step;
 * identical re-definition matches sealed def-const-rec with zero new signature rows. */
static bool kernel_def_const(HolSession *H, tr_term c_nm, tr_term rhs, tr_term ty, HolThm *out) {
  tr_term rty = TR_NONE;
  if (!ensure_verified_tm(H, rhs, &rty) || rty != ty) return false;

  tr_term tvs[32];
  uint32_t ntv = 0;
  collect_tyvars_ty(H->ctx, &H->S, ty, tvs, &ntv, 32);
  tr_term al = H->S.t_nnil;
  for (uint32_t i = ntv; i > 0; i--)
    al = mk2(H->ctx, H->S.ncons, tvs[i - 1], al);

  bool was_taken = (sidx_lookup(&H->decl_idx, mk1(H->ctx, H->S.const_taken, c_nm)) != 0);
  tr_term cid = tr_code(H->ctx, H->next_decl_cid++);
  tr_term cmd_args[5] = { cid, c_nm, rhs, ty, al };
  tr_term seeds[2] = {
    mk2(H->ctx, H->S.hol_tm, rhs, ty),
    tr_app(H->ctx, H->S.cmd_def_const, cmd_args)
  };
  seed_rows(H->decl_st, &H->decl_idx, seeds, 2, true);
  RowCatcher rc = {H->ctx, H->S.out_def_const, TR_NONE};
  run_to_fixpoint(H->decl_st, H->P, &H->decl_idx, &H->stats, catch_row_cb, &rc);
  if (H->verify_ref) verify_fixpoint_ref(H->decl_st, H->P, &H->decl_idx, &H->stats);

  if (rc.found == TR_NONE) return false;
  if (tr_term_arg(H->ctx, rc.found, 0) != cid || tr_term_arg(H->ctx, rc.found, 1) != c_nm)
    return false;
  tr_term sch = tr_term_arg(H->ctx, rc.found, 2);
  tr_term eq = tr_term_arg(H->ctx, rc.found, 3);
  if (was_taken) H->def_const_idemp++; else H->def_const_fresh++;
  tmap_put(&H->const_schemes, c_nm, sch);
  out->g = H->S.t_hnil;
  out->p = eq;
  out->deps = deps_empty();
  return true;
}

/* defineTypeOp on persistent decl_st: one definition per op/abs/rep enforced on step;
 * identical re-definition matches sealed def-typeop-rec + fresh witness with zero new rows. */
static bool kernel_def_typeop(HolSession *H, tr_term op_nm, tr_term abs_nm, tr_term rep_nm,
                              const tr_term *tyvars, uint32_t ntv,
                              const HolThm *wit,
                              tr_term *out_aty, tr_term *out_rty,
                              HolThm *out_ar, HolThm *out_ra) {
  if (wit->g != H->S.t_hnil) return false;
  if (tr_term_kind(H->ctx, wit->p) != TR_APP || tr_term_symbol(H->ctx, wit->p) != H->S.comb)
    return false;
  tr_term pred = tr_term_arg(H->ctx, wit->p, 0);
  tr_term x = tr_term_arg(H->ctx, wit->p, 1);
  tr_term pty = TR_NONE;
  if (!ensure_verified_tm(H, pred, &pty)) return false;
  /* Extract rty from pty == (rty -> bool) */
  if (tr_term_kind(H->ctx, pty) != TR_APP || tr_term_symbol(H->ctx, pty) != H->S.tyapp) return false;
  if (tr_term_arg(H->ctx, pty, 0) != H->S.t_nm_arrow) return false;
  tr_term pargs = tr_term_arg(H->ctx, pty, 1);
  if (tr_term_kind(H->ctx, pargs) != TR_APP || tr_term_symbol(H->ctx, pargs) != H->S.tcons) return false;
  tr_term rty = tr_term_arg(H->ctx, pargs, 0);

  tr_term al = H->S.t_nnil;
  for (uint32_t i = ntv; i > 0; i--)
    al = mk2(H->ctx, H->S.ncons, tyvars[i - 1], al);

  bool was_taken = (sidx_lookup(&H->decl_idx, mk1(H->ctx, H->S.tyop_taken, op_nm)) != 0);
  tr_term cid = tr_code(H->ctx, H->next_decl_cid++);
  tr_term cmd_args[8] = { cid, op_nm, abs_nm, rep_nm, al, pred, rty, x };
  tr_term seeds[3] = {
    mk2(H->ctx, H->S.hol_tm, pred, pty),
    mk2(H->ctx, H->S.hol_thm, wit->g, wit->p),
    tr_app(H->ctx, H->S.cmd_def_typeop, cmd_args)
  };
  seed_rows(H->decl_st, &H->decl_idx, seeds, 3, true);
  RowCatcher rc = {H->ctx, H->S.out_typeop, TR_NONE};
  run_to_fixpoint(H->decl_st, H->P, &H->decl_idx, &H->stats, catch_row_cb, &rc);
  if (H->verify_ref) verify_fixpoint_ref(H->decl_st, H->P, &H->decl_idx, &H->stats);

  if (rc.found == TR_NONE) return false;
  if (tr_term_arg(H->ctx, rc.found, 0) != cid || tr_term_arg(H->ctx, rc.found, 1) != op_nm)
    return false;
  tr_term k_tm = tr_term_arg(H->ctx, rc.found, 2);
  tr_term aty = tr_term_arg(H->ctx, rc.found, 3);
  tr_term abs_sch = tr_term_arg(H->ctx, rc.found, 4);
  tr_term rep_sch = tr_term_arg(H->ctx, rc.found, 5);
  tr_term ar_eq = tr_term_arg(H->ctx, rc.found, 6);
  tr_term ra_eq = tr_term_arg(H->ctx, rc.found, 7);

  if (was_taken) H->def_typeop_idemp++; else H->def_typeop_fresh++;
  tmap_put(&H->tyop_arities, op_nm, k_tm);
  tmap_put(&H->const_schemes, abs_nm, abs_sch);
  tmap_put(&H->const_schemes, rep_nm, rep_sch);

  *out_aty = aty;
  *out_rty = rty;
  out_ar->g = H->S.t_hnil;
  out_ar->p = ar_eq;
  out_ar->deps = deps_clone(wit->deps);
  out_ra->g = H->S.t_hnil;
  out_ra->p = ra_eq;
  out_ra->deps = deps_clone(wit->deps);
  return true;
}

/* Convert hnil/hcons list into canonical sorted array */
static uint32_t hlist_to_sorted(const tr_ctx *ctx, const HolSyms *S, tr_term hs,
                                tr_term *buf, uint32_t cap) {
  uint32_t n = 0;
  while (tr_term_kind(ctx, hs) == TR_APP && tr_term_symbol(ctx, hs) == S->hcons) {
    if (n >= cap) die("too many hypotheses in sequent");
    buf[n++] = tr_term_arg(ctx, hs, 0);
    hs = tr_term_arg(ctx, hs, 1);
  }
  if (n > 1) qsort(buf, n, sizeof(tr_term), cmp_tr_term);
  return n;
}

static bool hlist_contains(const tr_ctx *ctx, const HolSyms *S, tr_term hs, tr_term x) {
  while (tr_term_kind(ctx, hs) == TR_APP && tr_term_symbol(ctx, hs) == S->hcons) {
    if (tr_term_arg(ctx, hs, 0) == x) return true;
    hs = tr_term_arg(ctx, hs, 1);
  }
  return false;
}

static bool kernel_axiom(HolSession *H, const tr_term *hyps, uint32_t nhyps, tr_term concl, HolThm *out) {
  tr_term hs = H->S.t_hnil;
  for (uint32_t i = nhyps; i > 0; i--) hs = mk2(H->ctx, H->S.hcons, hyps[i - 1], hs);

  tr_term stack_seeds[64];
  tr_term *seeds = (nhyps + 2) <= 64 ? stack_seeds : (tr_term *)xmalloc((nhyps + 2) * sizeof(tr_term));
  uint32_t ns = 0;
  tr_term cty = TR_NONE;
  if (!ensure_verified_tm(H, concl, &cty)) { if (nhyps + 2 > 64) free(seeds); return false; }
  seeds[ns++] = mk2(H->ctx, H->S.hol_tm, concl, cty);
  for (uint32_t i = 0; i < nhyps; i++) {
    tr_term hty = TR_NONE;
    if (!ensure_verified_tm(H, hyps[i], &hty)) { if (nhyps + 2 > 64) free(seeds); return false; }
    seeds[ns++] = mk2(H->ctx, H->S.hol_tm, hyps[i], hty);
  }
  seeds[ns++] = mk2(H->ctx, H->S.cmd_axiom, hs, concl);

  tr_term r = run_scratch_cmd(H, seeds, ns, H->S.out_thm);
  if (nhyps + 2 > 64) free(seeds);
  if (r == TR_NONE) return false;

  out->g = tr_term_arg(H->ctx, r, 0);
  out->p = tr_term_arg(H->ctx, r, 1);

  /* Link against session exported theorems, or record distinct open assumption */
  tr_term sorted[256];
  uint32_t nsorted = hlist_to_sorted(H->ctx, &H->S, out->g, sorted, 256);
  SeqEntry *prev = seqtab_find(&H->exported, out->p, sorted, nsorted);
  if (prev) {
    out->deps = deps_clone(prev->deps);
    H->total_axioms_linked++;
  } else {
    SeqEntry *ax = seqtab_find(&H->open_ax, out->p, sorted, nsorted);
    if (!ax) {
      uint32_t ax_id = H->n_open_ax;
      ax = seqtab_insert(&H->open_ax, out->p, sorted, nsorted, deps_single(ax_id));
      ax->open_ax_id = ax_id;
      if (H->n_open_ax == H->open_ax_cap) {
        H->open_ax_cap = H->open_ax_cap ? H->open_ax_cap * 2 : 16;
        H->open_ax_list = (SeqEntry **)xrealloc(H->open_ax_list, H->open_ax_cap * sizeof(SeqEntry *));
      }
      H->open_ax_list[H->n_open_ax++] = ax;
    }
    out->deps = deps_single(ax->open_ax_id);
    H->total_axioms_open++;
  }
  return true;
}

static bool kernel_export(HolSession *H, const HolThm *th0,
                          const tr_term *stated_hyps, uint32_t nhyps, tr_term stated_concl) {
  if (th0->p != stated_concl) return false;

  /* Validate all stated hyps are bool and weaken th0 for any extra stated hyp
   * via ASSUME + DEDUCT_ANTISYM + EQ_MP (matching OpenTheory Rule.alpha!) */
  HolThm cur = { th0->g, th0->p, deps_clone(th0->deps) };
  for (uint32_t i = 0; i < nhyps; i++) {
    tr_term h = stated_hyps[i];
    tr_term hty = TR_NONE;
    if (!ensure_verified_tm(H, h, &hty) || hty != H->S.t_ty_bool) {
      free(cur.deps.ids);
      return false;
    }
    if (!hlist_contains(H->ctx, &H->S, cur.g, h)) {
      HolThm ah = {0}, ded = {0}, wk = {0};
      if (!kernel_assume(H, h, &ah)) { free(cur.deps.ids); return false; }
      bool ok = kernel_deduct(H, &ah, &cur, &ded);
      free(cur.deps.ids);
      if (!ok) { free(ah.deps.ids); return false; }
      ok = kernel_eq_mp(H, &ded, &ah, &wk);
      free(ded.deps.ids);
      free(ah.deps.ids);
      if (!ok) return false;
      cur = wk;
    }
  }

  tr_term stated = H->S.t_hnil;
  for (uint32_t i = nhyps; i > 0; i--) stated = mk2(H->ctx, H->S.hcons, stated_hyps[i - 1], stated);

  tr_term stack_seeds[64];
  tr_term *seeds = (nhyps + 3) <= 64 ? stack_seeds : (tr_term *)xmalloc((nhyps + 3) * sizeof(tr_term));
  uint32_t ns = 0;
  seeds[ns++] = mk2(H->ctx, H->S.hol_thm, cur.g, cur.p);
  tr_term cty = TR_NONE;
  if (!ensure_verified_tm(H, cur.p, &cty)) {
    if (nhyps + 3 > 64) free(seeds);
    free(cur.deps.ids);
    return false;
  }
  seeds[ns++] = mk2(H->ctx, H->S.hol_tm, cur.p, cty);
  for (uint32_t i = 0; i < nhyps; i++)
    seeds[ns++] = mk2(H->ctx, H->S.hol_tm, stated_hyps[i], H->S.t_ty_bool);
  seeds[ns++] = mk3(H->ctx, H->S.cmd_export, cur.g, cur.p, stated);

  tr_term r = run_scratch_cmd(H, seeds, ns, H->S.out_export);
  if (nhyps + 3 > 64) free(seeds);
  if (r == TR_NONE) { free(cur.deps.ids); return false; }

  tr_term sorted[256];
  uint32_t nsorted = hlist_to_sorted(H->ctx, &H->S, stated, sorted, 256);
  seqtab_insert(&H->exported, cur.p, sorted, nsorted, cur.deps);
  return true;
}

/* ============================================================================
 * 5. OpenTheory v5/v6 Article Stack Machine
 * ========================================================================== */

typedef enum {
  OT_NUM, OT_NAME, OT_LIST, OT_TYPEOP, OT_TYPE, OT_CONST, OT_VAR, OT_TERM, OT_THM
} OtKind;

typedef struct OtObj OtObj;
struct OtObj {
  OtKind kind;
  int64_t num;
  tr_term t1;      /* nm, ty, tm, thm.g */
  tr_term t2;      /* var.ty, term.ty, thm.p */
  bool qualified;  /* OT_NAME */
  DepSet deps;     /* OT_THM */
  OtObj *hd, *tl;  /* OT_LIST (NULL hd => nil) */
  OtObj *arena_next;
};

typedef struct {
  OtObj *arena;
  OtObj **stack;
  uint32_t sp, stack_cap;
  /* Dictionary keyed by integer id */
  OtObj **dict;
  uint32_t dict_cap;
  int version;
  uint64_t exports, passed, errors, commands;
  char last_err[256];
} OtVm;

static OtObj *vm_alloc(OtVm *V, OtKind k) {
  OtObj *o = (OtObj *)xcalloc(1, sizeof(OtObj));
  o->kind = k;
  o->arena_next = V->arena;
  V->arena = o;
  return o;
}

static void vm_init(OtVm *V) {
  memset(V, 0, sizeof(*V));
  V->version = 5;
  V->stack_cap = 256;
  V->stack = (OtObj **)xmalloc(V->stack_cap * sizeof(OtObj *));
  V->dict_cap = 1024;
  V->dict = (OtObj **)xcalloc(V->dict_cap, sizeof(OtObj *));
}

static void vm_free(OtVm *V) {
  OtObj *p = V->arena;
  while (p) {
    OtObj *nxt = p->arena_next;
    free(p->deps.ids);
    free(p);
    p = nxt;
  }
  free(V->stack);
  free(V->dict);
}

static void vm_push(OtVm *V, OtObj *o) {
  if (V->sp == V->stack_cap) {
    V->stack_cap *= 2;
    V->stack = (OtObj **)xrealloc(V->stack, V->stack_cap * sizeof(OtObj *));
  }
  V->stack[V->sp++] = o;
}

static OtObj *vm_pop(OtVm *V) {
  if (V->sp == 0) return NULL;
  return V->stack[--V->sp];
}

static void vm_fail(OtVm *V, const char *why) {
  V->errors++;
  snprintf(V->last_err, sizeof(V->last_err), "%s", why);
}

static void vm_dict_put(OtVm *V, uint32_t k, OtObj *o) {
  if (k >= V->dict_cap) {
    uint32_t old = V->dict_cap;
    while (k >= V->dict_cap) V->dict_cap *= 2;
    V->dict = (OtObj **)xrealloc(V->dict, V->dict_cap * sizeof(OtObj *));
    memset(V->dict + old, 0, (V->dict_cap - old) * sizeof(OtObj *));
  }
  V->dict[k] = o;
}

/* Decode OpenTheory quoted name line matching tools/article_commands.sh exactly */
static tr_term decode_ot_name(HolSession *H, const char *line, size_t len, bool *out_qual) {
  if (len < 2 || line[0] != '"' || line[len - 1] != '"') return TR_NONE;
  char *buf = (char *)xmalloc(len * 2 + 4);
  size_t out = 0;
  bool qual = false;
  for (size_t i = 1; i + 1 < len; ) {
    char c = line[i++];
    if (c == '\\' && i + 1 < len) {
      char d = line[i++];
      if (d == '"') { buf[out++] = '"'; }
      else if (d == '\\') { buf[out++] = '\\'; buf[out++] = '\\'; }
      else { buf[out++] = '\\'; buf[out++] = d; }
    } else {
      if (c == '.') qual = true;
      buf[out++] = c;
    }
  }
  buf[out] = '\0';
  tr_term s = tr_string(H->ctx, buf, out);
  free(buf);
  *out_qual = qual;
  return mk1(H->ctx, qual ? H->S.q : H->S.g, s);
}

static uint32_t ot_list_len(const OtObj *l) {
  uint32_t n = 0;
  while (l && l->kind == OT_LIST && l->hd != NULL) { n++; l = l->tl; }
  return n;
}

static bool replay_article(HolSession *H, const char *path, OtVm *V) {
  vm_init(V);
  size_t flen = 0;
  char *src = read_entire_file(path, &flen);
  if (!src) { vm_fail(V, "cannot open article"); return false; }

  size_t pos = 0;
  while (pos < flen && V->errors == 0) {
    size_t start = pos;
    while (pos < flen && src[pos] != '\n' && src[pos] != '\r') pos++;
    size_t end = pos;
    while (pos < flen && (src[pos] == '\n' || src[pos] == '\r')) pos++;
    /* Trim trailing whitespace */
    while (end > start && (src[end - 1] == ' ' || src[end - 1] == '\t')) end--;
    size_t lstart = start;
    while (lstart < end && (src[lstart] == ' ' || src[lstart] == '\t')) lstart++;
    if (lstart == end || src[lstart] == '#') continue;

    const char *line = src + start;
    size_t len = end - start;
    V->commands++;

    if (line[0] == '"') {
      bool qual = false;
      tr_term nm = decode_ot_name(H, line, len, &qual);
      if (nm == TR_NONE) { vm_fail(V, "bad quoted name"); break; }
      OtObj *o = vm_alloc(V, OT_NAME);
      o->t1 = nm;
      o->qualified = qual;
      vm_push(V, o);
      continue;
    }
    if (line[0] >= '0' && line[0] <= '9') {
      int64_t val = 0;
      bool all_digits = true;
      for (size_t i = 0; i < len; i++) {
        if (line[i] < '0' || line[i] > '9') { all_digits = false; break; }
        val = val * 10 + (line[i] - '0');
      }
      if (!all_digits) { vm_fail(V, "bad number"); break; }
      OtObj *o = vm_alloc(V, OT_NUM);
      o->num = val;
      vm_push(V, o);
      continue;
    }

    /* Command dispatch */
    char cmd[64];
    if (len >= sizeof(cmd)) { vm_fail(V, "unknown long command"); break; }
    memcpy(cmd, line, len);
    cmd[len] = '\0';

    if (strcmp(cmd, "nil") == 0) {
      vm_push(V, vm_alloc(V, OT_LIST));
    } else if (strcmp(cmd, "cons") == 0) {
      OtObj *tl = vm_pop(V), *hd = vm_pop(V);
      if (!tl || !hd || tl->kind != OT_LIST) { vm_fail(V, "cons"); break; }
      OtObj *o = vm_alloc(V, OT_LIST);
      o->hd = hd; o->tl = tl;
      vm_push(V, o);
    } else if (strcmp(cmd, "hdTl") == 0) {
      OtObj *l = vm_pop(V);
      if (!l || l->kind != OT_LIST || !l->hd) { vm_fail(V, "hdTl"); break; }
      vm_push(V, l->hd);
      vm_push(V, l->tl);
    } else if (strcmp(cmd, "pop") == 0) {
      if (!vm_pop(V)) { vm_fail(V, "pop"); break; }
    } else if (strcmp(cmd, "pragma") == 0) {
      if (!vm_pop(V)) { vm_fail(V, "pragma"); break; }
    } else if (strcmp(cmd, "version") == 0) {
      OtObj *n = vm_pop(V);
      if (!n || n->kind != OT_NUM || (n->num != 5 && n->num != 6)) {
        vm_fail(V, "unsupported version"); break;
      }
      V->version = (int)n->num;
    } else if (strcmp(cmd, "def") == 0) {
      OtObj *k = vm_pop(V);
      if (!k || k->kind != OT_NUM || k->num < 0 || V->sp == 0) { vm_fail(V, "def"); break; }
      vm_dict_put(V, (uint32_t)k->num, V->stack[V->sp - 1]);
    } else if (strcmp(cmd, "ref") == 0) {
      OtObj *k = vm_pop(V);
      if (!k || k->kind != OT_NUM || k->num < 0 || (uint32_t)k->num >= V->dict_cap || !V->dict[k->num]) {
        vm_fail(V, "ref"); break;
      }
      vm_push(V, V->dict[k->num]);
    } else if (strcmp(cmd, "remove") == 0) {
      OtObj *k = vm_pop(V);
      if (!k || k->kind != OT_NUM || k->num < 0 || (uint32_t)k->num >= V->dict_cap || !V->dict[k->num]) {
        vm_fail(V, "remove"); break;
      }
      OtObj *o = V->dict[k->num];
      V->dict[k->num] = NULL;
      vm_push(V, o);
    } else if (strcmp(cmd, "typeOp") == 0) {
      OtObj *nm = vm_pop(V);
      if (!nm || nm->kind != OT_NAME) { vm_fail(V, "typeOp"); break; }
      OtObj *o = vm_alloc(V, OT_TYPEOP);
      o->t1 = nm->t1;
      vm_push(V, o);
    } else if (strcmp(cmd, "varType") == 0) {
      OtObj *nm = vm_pop(V);
      if (!nm || nm->kind != OT_NAME) { vm_fail(V, "varType"); break; }
      tr_term ty = TR_NONE;
      if (!kernel_tyvar(H, nm->t1, &ty)) { vm_fail(V, "varType kernel"); break; }
      OtObj *o = vm_alloc(V, OT_TYPE);
      o->t1 = ty;
      vm_push(V, o);
    } else if (strcmp(cmd, "opType") == 0) {
      OtObj *al = vm_pop(V), *op = vm_pop(V);
      if (!al || !op || al->kind != OT_LIST || op->kind != OT_TYPEOP) { vm_fail(V, "opType"); break; }
      tr_term args[32];
      uint32_t n = 0;
      for (OtObj *c = al; c && c->hd; c = c->tl) {
        if (c->hd->kind != OT_TYPE || n >= 32) { vm_fail(V, "opType arg"); break; }
        args[n++] = c->hd->t1;
      }
      if (V->errors) break;
      tr_term ty = TR_NONE;
      if (!kernel_tyop(H, op->t1, args, n, &ty)) { vm_fail(V, "opType kernel/arity"); break; }
      OtObj *o = vm_alloc(V, OT_TYPE);
      o->t1 = ty;
      vm_push(V, o);
    } else if (strcmp(cmd, "var") == 0) {
      OtObj *ty = vm_pop(V), *nm = vm_pop(V);
      if (!ty || !nm || ty->kind != OT_TYPE || nm->kind != OT_NAME) { vm_fail(V, "var"); break; }
      if (nm->qualified) { vm_fail(V, "namespaced variable"); break; }
      OtObj *o = vm_alloc(V, OT_VAR);
      o->t1 = nm->t1; o->t2 = ty->t1;
      vm_push(V, o);
    } else if (strcmp(cmd, "varTerm") == 0) {
      OtObj *v = vm_pop(V);
      if (!v || v->kind != OT_VAR) { vm_fail(V, "varTerm"); break; }
      tr_term tm = TR_NONE;
      if (!kernel_tm_var(H, v->t1, v->t2, &tm)) { vm_fail(V, "varTerm kernel"); break; }
      OtObj *o = vm_alloc(V, OT_TERM);
      o->t1 = tm; o->t2 = v->t2;
      vm_push(V, o);
    } else if (strcmp(cmd, "const") == 0) {
      OtObj *nm = vm_pop(V);
      if (!nm || nm->kind != OT_NAME) { vm_fail(V, "const"); break; }
      OtObj *o = vm_alloc(V, OT_CONST);
      o->t1 = nm->t1;
      vm_push(V, o);
    } else if (strcmp(cmd, "constTerm") == 0) {
      OtObj *ty = vm_pop(V), *c = vm_pop(V);
      if (!ty || !c || ty->kind != OT_TYPE || c->kind != OT_CONST) { vm_fail(V, "constTerm"); break; }
      tr_term tm = TR_NONE;
      if (!kernel_tm_const(H, c->t1, ty->t1, &tm)) { vm_fail(V, "constTerm kernel"); break; }
      OtObj *o = vm_alloc(V, OT_TERM);
      o->t1 = tm; o->t2 = ty->t1;
      vm_push(V, o);
    } else if (strcmp(cmd, "appTerm") == 0) {
      OtObj *x = vm_pop(V), *f = vm_pop(V);
      if (!x || !f || x->kind != OT_TERM || f->kind != OT_TERM) { vm_fail(V, "appTerm"); break; }
      tr_term rtm = TR_NONE, rty = TR_NONE;
      if (!kernel_tm_comb(H, f->t1, f->t2, x->t1, x->t2, &rtm, &rty)) { vm_fail(V, "appTerm kernel"); break; }
      OtObj *o = vm_alloc(V, OT_TERM);
      o->t1 = rtm; o->t2 = rty;
      vm_push(V, o);
    } else if (strcmp(cmd, "absTerm") == 0) {
      OtObj *b = vm_pop(V), *v = vm_pop(V);
      if (!b || !v || b->kind != OT_TERM || v->kind != OT_VAR) { vm_fail(V, "absTerm"); break; }
      tr_term rtm = TR_NONE, rty = TR_NONE;
      if (!kernel_tm_abs(H, v->t1, v->t2, b->t1, b->t2, &rtm, &rty)) { vm_fail(V, "absTerm kernel"); break; }
      OtObj *o = vm_alloc(V, OT_TERM);
      o->t1 = rtm; o->t2 = rty;
      vm_push(V, o);
    } else if (strcmp(cmd, "refl") == 0) {
      OtObj *t = vm_pop(V);
      if (!t || t->kind != OT_TERM) { vm_fail(V, "refl"); break; }
      HolThm th = {0};
      if (!kernel_refl(H, t->t1, &th)) { vm_fail(V, "refl kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = th.g; o->t2 = th.p; o->deps = th.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "assume") == 0) {
      OtObj *t = vm_pop(V);
      if (!t || t->kind != OT_TERM) { vm_fail(V, "assume"); break; }
      HolThm th = {0};
      if (!kernel_assume(H, t->t1, &th)) { vm_fail(V, "assume kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = th.g; o->t2 = th.p; o->deps = th.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "eqMp") == 0) {
      OtObj *b = vm_pop(V), *a = vm_pop(V);
      if (!a || !b || a->kind != OT_THM || b->kind != OT_THM) { vm_fail(V, "eqMp"); break; }
      HolThm ta = {a->t1, a->t2, a->deps}, tb = {b->t1, b->t2, b->deps}, out = {0};
      if (!kernel_eq_mp(H, &ta, &tb, &out)) { vm_fail(V, "eqMp kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "appThm") == 0) {
      OtObj *b = vm_pop(V), *a = vm_pop(V);
      if (!a || !b || a->kind != OT_THM || b->kind != OT_THM) { vm_fail(V, "appThm"); break; }
      HolThm ta = {a->t1, a->t2, a->deps}, tb = {b->t1, b->t2, b->deps}, out = {0};
      if (!kernel_mk_comb(H, &ta, &tb, &out)) { vm_fail(V, "appThm kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "trans") == 0) {
      OtObj *b = vm_pop(V), *a = vm_pop(V);
      if (!a || !b || a->kind != OT_THM || b->kind != OT_THM) { vm_fail(V, "trans"); break; }
      HolThm ta = {a->t1, a->t2, a->deps}, tb = {b->t1, b->t2, b->deps}, out = {0};
      if (!kernel_trans(H, &ta, &tb, &out)) { vm_fail(V, "trans kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "absThm") == 0) {
      OtObj *a = vm_pop(V), *v = vm_pop(V);
      if (!a || !v || a->kind != OT_THM || v->kind != OT_VAR) { vm_fail(V, "absThm"); break; }
      HolThm ta = {a->t1, a->t2, a->deps}, out = {0};
      if (!kernel_abs_thm(H, v->t1, v->t2, &ta, &out)) { vm_fail(V, "absThm kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "betaConv") == 0) {
      OtObj *t = vm_pop(V);
      if (!t || t->kind != OT_TERM) { vm_fail(V, "betaConv"); break; }
      HolThm out = {0};
      if (!kernel_beta(H, t->t1, &out)) { vm_fail(V, "betaConv kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "deductAntisym") == 0) {
      OtObj *b = vm_pop(V), *a = vm_pop(V);
      if (!a || !b || a->kind != OT_THM || b->kind != OT_THM) { vm_fail(V, "deductAntisym"); break; }
      HolThm ta = {a->t1, a->t2, a->deps}, tb = {b->t1, b->t2, b->deps}, out = {0};
      if (!kernel_deduct(H, &ta, &tb, &out)) { vm_fail(V, "deductAntisym kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "proveHyp") == 0) {
      OtObj *b = vm_pop(V), *a = vm_pop(V);
      if (!a || !b || a->kind != OT_THM || b->kind != OT_THM) { vm_fail(V, "proveHyp"); break; }
      HolThm ta = {a->t1, a->t2, a->deps}, tb = {b->t1, b->t2, b->deps}, out = {0};
      if (!kernel_prove_hyp(H, &ta, &tb, &out)) { vm_fail(V, "proveHyp kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "sym") == 0) {
      OtObj *a = vm_pop(V);
      if (!a || a->kind != OT_THM) { vm_fail(V, "sym"); break; }
      HolThm ta = {a->t1, a->t2, a->deps}, out = {0};
      if (!kernel_sym(H, &ta, &out)) { vm_fail(V, "sym kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "subst") == 0) {
      OtObj *a = vm_pop(V), *sub = vm_pop(V);
      if (!a || !sub || a->kind != OT_THM || sub->kind != OT_LIST || !sub->hd || !sub->tl || !sub->tl->hd) {
        vm_fail(V, "subst"); break;
      }
      OtObj *ty_list = sub->hd;
      OtObj *tm_list = sub->tl->hd;
      if (ty_list->kind != OT_LIST || tm_list->kind != OT_LIST) { vm_fail(V, "subst lists"); break; }

      /* Parse type pairs with last-wins deduplication + drop identity maplets */
      uint32_t raw_nty = ot_list_len(ty_list);
      tr_term *tk = raw_nty ? (tr_term *)xmalloc(raw_nty * sizeof(tr_term)) : NULL;
      tr_term *tv = raw_nty ? (tr_term *)xmalloc(raw_nty * sizeof(tr_term)) : NULL;
      uint32_t nty = 0;
      for (OtObj *c = ty_list; c && c->hd; c = c->tl) {
        OtObj *p = c->hd;
        if (p->kind != OT_LIST || !p->hd || !p->tl || !p->tl->hd ||
            p->hd->kind != OT_NAME || p->tl->hd->kind != OT_TYPE) {
          vm_fail(V, "subst ty pair"); break;
        }
        tk[nty] = p->hd->t1;
        tv[nty] = p->tl->hd->t1;
        nty++;
      }
      if (V->errors) { free(tk); free(tv); break; }
      /* Keep last pair for each key and drop identity (a := tyvar a) */
      uint32_t f_nty = 0;
      for (uint32_t i = 0; i < nty; i++) {
        bool later = false;
        for (uint32_t j = i + 1; j < nty; j++) if (tk[j] == tk[i]) { later = true; break; }
        if (later) continue;
        if (tv[i] == mk1(H->ctx, H->S.tyvar, tk[i])) continue;
        tk[f_nty] = tk[i]; tv[f_nty] = tv[i]; f_nty++;
      }

      /* Parse term pairs with last-wins deduplication + drop identity maplets */
      uint32_t raw_ntm = ot_list_len(tm_list);
      tr_term *vk = raw_ntm ? (tr_term *)xmalloc(raw_ntm * sizeof(tr_term)) : NULL;
      tr_term *vv = raw_ntm ? (tr_term *)xmalloc(raw_ntm * sizeof(tr_term)) : NULL;
      uint32_t ntm = 0;
      for (OtObj *c = tm_list; c && c->hd; c = c->tl) {
        OtObj *p = c->hd;
        if (p->kind != OT_LIST || !p->hd || !p->tl || !p->tl->hd ||
            p->hd->kind != OT_VAR || p->tl->hd->kind != OT_TERM) {
          vm_fail(V, "subst tm pair"); break;
        }
        vk[ntm] = mk2(H->ctx, H->S.var, p->hd->t1, p->hd->t2);
        vv[ntm] = p->tl->hd->t1;
        ntm++;
      }
      if (V->errors) { free(tk); free(tv); free(vk); free(vv); break; }
      uint32_t lw_ntm = 0;
      for (uint32_t i = 0; i < ntm; i++) {
        bool later = false;
        for (uint32_t j = i + 1; j < ntm; j++) if (vk[j] == vk[i]) { later = true; break; }
        if (later) continue;
        if (vv[i] == vk[i]) continue;
        vk[lw_ntm] = vk[i]; vv[lw_ntm] = vv[i]; lw_ntm++;
      }

      /* Step 1: Type substitution first! */
      HolThm ta = {a->t1, a->t2, a->deps}, mid = {0}, out = {0};
      bool ok = kernel_inst_type(H, &ta, tk, tv, f_nty, &mid);
      free(tk); free(tv);
      if (!ok) { free(vk); free(vv); vm_fail(V, "subst INST_TYPE kernel"); break; }

      /* Step 2: Filter term pairs to variables actually occurring free in mid! */
      uint32_t used_ntm = 0;
      for (uint32_t i = 0; i < lw_ntm; i++) {
        bool occ = var_occurs_free(H->ctx, &H->S, vk[i], mid.p);
        if (!occ) {
          for (tr_term hs = mid.g;
               tr_term_kind(H->ctx, hs) == TR_APP && tr_term_symbol(H->ctx, hs) == H->S.hcons;
               hs = tr_term_arg(H->ctx, hs, 1)) {
            if (var_occurs_free(H->ctx, &H->S, vk[i], tr_term_arg(H->ctx, hs, 0))) {
              occ = true; break;
            }
          }
        }
        if (occ) { vk[used_ntm] = vk[i]; vv[used_ntm] = vv[i]; used_ntm++; }
      }
      ok = kernel_inst(H, &mid, vk, vv, used_ntm, &out);
      free(mid.deps.ids);
      free(vk); free(vv);
      if (!ok) { vm_fail(V, "subst INST kernel"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "defineConst") == 0) {
      OtObj *rhs = vm_pop(V), *nm = vm_pop(V);
      if (!rhs || !nm || rhs->kind != OT_TERM || nm->kind != OT_NAME) { vm_fail(V, "defineConst"); break; }
      HolThm def_th = {0};
      if (!kernel_def_const(H, nm->t1, rhs->t1, rhs->t2, &def_th)) {
        vm_fail(V, "defineConst refused on step"); break;
      }
      OtObj *co = vm_alloc(V, OT_CONST);
      co->t1 = nm->t1;
      OtObj *tho = vm_alloc(V, OT_THM);
      tho->t1 = def_th.g; tho->t2 = def_th.p; tho->deps = def_th.deps;
      vm_push(V, co);
      vm_push(V, tho);
    } else if (strcmp(cmd, "defineConstList") == 0) {
      OtObj *a = vm_pop(V), *list = vm_pop(V);
      if (!a || !list || a->kind != OT_THM || list->kind != OT_LIST) { vm_fail(V, "defineConstList"); break; }
      /* Verify EVERY hypothesis in a is (var = t), and count matches list length */
      tr_term hyp_vars[64], hyp_rhs[64], hyp_ty[64];
      uint32_t nh = 0;
      for (tr_term hs = a->t1;
           tr_term_kind(H->ctx, hs) == TR_APP && tr_term_symbol(H->ctx, hs) == H->S.hcons;
           hs = tr_term_arg(H->ctx, hs, 1)) {
        tr_term h = tr_term_arg(H->ctx, hs, 0);
        tr_term ty = TR_NONE, l = TR_NONE, r = TR_NONE;
        if (!dest_eq(H->ctx, &H->S, h, &ty, &l, &r) ||
            tr_term_kind(H->ctx, l) != TR_APP || tr_term_symbol(H->ctx, l) != H->S.var ||
            nh >= 64) {
          vm_fail(V, "defineConstList non-definition hypothesis"); break;
        }
        hyp_vars[nh] = l; hyp_rhs[nh] = r; hyp_ty[nh] = ty;
        nh++;
      }
      if (V->errors) break;
      uint32_t nl = ot_list_len(list);
      if (nl != nh) { vm_fail(V, "defineConstList hypothesis count mismatch"); break; }

      tr_term c_nms[64], pair_vars[64], pair_consts[64];
      HolThm def_thms[64];
      uint32_t idx = 0;
      for (OtObj *c = list; c && c->hd; c = c->tl) {
        OtObj *p = c->hd;
        if (p->kind != OT_LIST || !p->hd || !p->tl || !p->tl->hd ||
            p->hd->kind != OT_NAME || p->tl->hd->kind != OT_VAR) {
          vm_fail(V, "defineConstList pair"); break;
        }
        tr_term v_tm = mk2(H->ctx, H->S.var, p->tl->hd->t1, p->tl->hd->t2);
        int found = -1;
        for (uint32_t j = 0; j < nh; j++) if (hyp_vars[j] == v_tm) { found = (int)j; break; }
        if (found < 0) { vm_fail(V, "defineConstList var not in hyps"); break; }
        c_nms[idx] = p->hd->t1;
        pair_vars[idx] = v_tm;
        if (!kernel_def_const(H, c_nms[idx], hyp_rhs[found], hyp_ty[found], &def_thms[idx])) {
          vm_fail(V, "defineConstList defineConst refused"); break;
        }
        if (!kernel_tm_const(H, c_nms[idx], hyp_ty[found], &pair_consts[idx])) {
          vm_fail(V, "defineConstList constTerm failed"); break;
        }
        idx++;
      }
      if (V->errors) {
        for (uint32_t j = 0; j < idx; j++) free(def_thms[j].deps.ids);
        break;
      }
      HolThm ta = {a->t1, a->t2, a->deps}, cur = {0};
      bool ok = kernel_inst(H, &ta, pair_vars, pair_consts, nl, &cur);
      if (!ok) {
        for (uint32_t j = 0; j < nl; j++) free(def_thms[j].deps.ids);
        vm_fail(V, "defineConstList INST failed"); break;
      }
      for (uint32_t j = 0; j < nl; j++) {
        HolThm next = {0};
        ok = kernel_prove_hyp(H, &def_thms[j], &cur, &next);
        free(cur.deps.ids);
        free(def_thms[j].deps.ids);
        if (!ok) {
          for (uint32_t k = j + 1; k < nl; k++) free(def_thms[k].deps.ids);
          vm_fail(V, "defineConstList proveHyp failed"); break;
        }
        cur = next;
      }
      if (V->errors) break;
      /* Build OT_LIST of constants preserving order */
      OtObj *cl = vm_alloc(V, OT_LIST);
      for (uint32_t j = nl; j > 0; j--) {
        OtObj *co = vm_alloc(V, OT_CONST);
        co->t1 = c_nms[j - 1];
        OtObj *cell = vm_alloc(V, OT_LIST);
        cell->hd = co; cell->tl = cl;
        cl = cell;
      }
      OtObj *tho = vm_alloc(V, OT_THM);
      tho->t1 = cur.g; tho->t2 = cur.p; tho->deps = cur.deps;
      vm_push(V, cl);
      vm_push(V, tho);
    } else if (strcmp(cmd, "defineTypeOp") == 0) {
      OtObj *wit = vm_pop(V), *tvl = vm_pop(V), *rep = vm_pop(V), *ab = vm_pop(V), *op = vm_pop(V);
      if (!wit || !tvl || !rep || !ab || !op ||
          wit->kind != OT_THM || tvl->kind != OT_LIST ||
          rep->kind != OT_NAME || ab->kind != OT_NAME || op->kind != OT_NAME) {
        vm_fail(V, "defineTypeOp args"); break;
      }
      tr_term tvs[32];
      uint32_t ntv = 0;
      for (OtObj *c = tvl; c && c->hd; c = c->tl) {
        if (c->hd->kind != OT_NAME || ntv >= 32) { vm_fail(V, "defineTypeOp tyvar"); break; }
        tvs[ntv++] = c->hd->t1;
      }
      if (V->errors) break;
      HolThm tw = {wit->t1, wit->t2, wit->deps}, ar = {0}, ra = {0};
      tr_term aty = TR_NONE, rty = TR_NONE;
      if (!kernel_def_typeop(H, op->t1, ab->t1, rep->t1, tvs, ntv, &tw, &aty, &rty, &ar, &ra)) {
        vm_fail(V, "defineTypeOp refused on step"); break;
      }
      OtObj *o_op = vm_alloc(V, OT_TYPEOP); o_op->t1 = op->t1;
      OtObj *o_ab = vm_alloc(V, OT_CONST);  o_ab->t1 = ab->t1;
      OtObj *o_rp = vm_alloc(V, OT_CONST);  o_rp->t1 = rep->t1;
      vm_push(V, o_op);
      vm_push(V, o_ab);
      vm_push(V, o_rp);
      if (V->version < 6) {
        OtObj *o1 = vm_alloc(V, OT_THM); o1->t1 = ar.g; o1->t2 = ar.p; o1->deps = ar.deps;
        OtObj *o2 = vm_alloc(V, OT_THM); o2->t1 = ra.g; o2->t2 = ra.p; o2->deps = ra.deps;
        vm_push(V, o1);
        vm_push(V, o2);
      } else {
        tr_term a_nm = mk1(H->ctx, H->S.g, tr_string(H->ctx, "a", 1));
        tr_term r_nm = mk1(H->ctx, H->S.g, tr_string(H->ctx, "r", 1));
        HolThm ar6 = {0}, ra_sym = {0}, ra6 = {0};
        bool ok1 = kernel_abs_thm(H, a_nm, aty, &ar, &ar6);
        free(ar.deps.ids);
        bool ok2 = ok1 && kernel_sym(H, &ra, &ra_sym);
        free(ra.deps.ids);
        bool ok3 = ok2 && kernel_abs_thm(H, r_nm, rty, &ra_sym, &ra6);
        free(ra_sym.deps.ids);
        if (!ok3) {
          free(ar6.deps.ids); free(ra6.deps.ids);
          vm_fail(V, "defineTypeOp v6 abs/sym failed"); break;
        }
        OtObj *o1 = vm_alloc(V, OT_THM); o1->t1 = ar6.g; o1->t2 = ar6.p; o1->deps = ar6.deps;
        OtObj *o2 = vm_alloc(V, OT_THM); o2->t1 = ra6.g; o2->t2 = ra6.p; o2->deps = ra6.deps;
        vm_push(V, o1);
        vm_push(V, o2);
      }
    } else if (strcmp(cmd, "axiom") == 0) {
      OtObj *concl = vm_pop(V), *hlist = vm_pop(V);
      if (!concl || !hlist || concl->kind != OT_TERM || hlist->kind != OT_LIST) { vm_fail(V, "axiom"); break; }
      tr_term hyps[256];
      uint32_t nh = 0;
      for (OtObj *c = hlist; c && c->hd; c = c->tl) {
        if (c->hd->kind != OT_TERM || nh >= 256) { vm_fail(V, "axiom hyp"); break; }
        hyps[nh++] = c->hd->t1;
      }
      if (V->errors) break;
      HolThm out = {0};
      if (!kernel_axiom(H, hyps, nh, concl->t1, &out)) { vm_fail(V, "axiom kernel refused"); break; }
      OtObj *o = vm_alloc(V, OT_THM);
      o->t1 = out.g; o->t2 = out.p; o->deps = out.deps;
      vm_push(V, o);
    } else if (strcmp(cmd, "thm") == 0) {
      OtObj *concl = vm_pop(V), *hlist = vm_pop(V), *th = vm_pop(V);
      V->exports++;
      H->total_exports++;
      if (!concl || !hlist || !th || concl->kind != OT_TERM || hlist->kind != OT_LIST || th->kind != OT_THM) {
        vm_fail(V, "thm args"); break;
      }
      tr_term hyps[256];
      uint32_t nh = 0;
      for (OtObj *c = hlist; c && c->hd; c = c->tl) {
        if (c->hd->kind != OT_TERM || nh >= 256) { vm_fail(V, "thm hyp"); break; }
        hyps[nh++] = c->hd->t1;
      }
      if (V->errors) break;
      HolThm t0 = {th->t1, th->t2, th->deps};
      if (!kernel_export(H, &t0, hyps, nh, concl->t1)) {
        vm_fail(V, "thm export refused"); break;
      }
      V->passed++;
      H->total_passed++;
    } else {
      fprintf(stderr, "Unknown OpenTheory command: %s\n", cmd);
      vm_fail(V, "unknown command");
      break;
    }
  }
  free(src);
  return V->errors == 0 && V->passed == V->exports;
}

/* ============================================================================
 * 6. Declaration-Soundness Controls, Audit Suite, Base Library & Main
 * ========================================================================== */

static bool run_decl_controls_on(tr_ctx *ctx, const HolProg *P, tr_backend backend, bool verify_ref) {
  printf("=== Declaration-Soundness Controls (7 controls covering H1-H5) ===\n");
  uint32_t pass = 0, total = 7;

  /* Helper: create a fresh session with a closed predicate (\r:bool. r = r) and witness |- P (\x.x = \x.x) */
  HolSession H;
  session_init(&H, ctx, P, backend, verify_ref);

  /* Build pred = \r:bool. r = r, witness_x = (\x:bool. x) = (\x:bool. x), and wit : |- pred witness_x */
  tr_term r_nm = mk1(ctx, H.S.g, tr_string(ctx, "r", 1));
  tr_term r_tm = TR_NONE;
  if (!kernel_tm_var(&H, r_nm, H.S.t_ty_bool, &r_tm)) die("ctrl r_tm");
  HolThm rr = {0};
  if (!kernel_refl(&H, r_tm, &rr)) die("ctrl refl r");
  /* Ensure rr.p (r = r) is verified tm */
  tr_term rreq_ty = TR_NONE;
  if (!ensure_verified_tm(&H, rr.p, &rreq_ty)) die("ctrl ensure r=r");
  tr_term pred = TR_NONE, pred_ty = TR_NONE;
  if (!kernel_tm_abs(&H, r_nm, H.S.t_ty_bool, rr.p, rreq_ty, &pred, &pred_ty)) die("ctrl pred");
  /* Build wit: |- pred x via BETA + EQ_MP on x = (r=r)[r:=...] -> even simpler: (\x.x) = (\x.x) */
  tr_term id_tm = TR_NONE, id_ty = TR_NONE;
  if (!kernel_tm_abs(&H, r_nm, H.S.t_ty_bool, r_tm, H.S.t_ty_bool, &id_tm, &id_ty)) die("ctrl id");
  HolThm x_thm = {0};
  if (!kernel_refl(&H, id_tm, &x_thm)) die("ctrl refl id"); /* |- id = id : bool */
  tr_term x_tm = x_thm.p, x_ty = TR_NONE;
  if (!ensure_verified_tm(&H, x_tm, &x_ty)) die("ctrl ensure x");
  tr_term px_tm = TR_NONE, px_ty = TR_NONE;
  if (!kernel_tm_comb(&H, pred, pred_ty, x_tm, x_ty, &px_tm, &px_ty)) die("ctrl pred x");
  HolThm bth = {0}, bsym = {0}, rxx = {0}, wit = {0};
  if (!kernel_beta(&H, px_tm, &bth)) die("ctrl beta");
  if (!kernel_sym(&H, &bth, &bsym)) die("ctrl sym");
  if (!kernel_refl(&H, x_tm, &rxx)) die("ctrl refl x");
  if (!kernel_eq_mp(&H, &bsym, &rxx, &wit)) die("ctrl eq_mp wit");
  free(rr.deps.ids); free(x_thm.deps.ids); free(bth.deps.ids); free(bsym.deps.ids); free(rxx.deps.ids);

  /* H1a: Redefining primitive "->" via defineTypeOp MUST BE REFUSED */
  {
    tr_term aty = 0, rty = 0; HolThm ar = {0}, ra = {0};
    tr_term abs_nm = mk1(ctx, H.S.g, tr_string(ctx, "abs_arr", 7));
    tr_term rep_nm = mk1(ctx, H.S.g, tr_string(ctx, "rep_arr", 7));
    bool ok = kernel_def_typeop(&H, H.S.t_nm_arrow, abs_nm, rep_nm, NULL, 0, &wit, &aty, &rty, &ar, &ra);
    bool clean = !ok && sidx_lookup(&H.decl_idx, mk1(ctx, H.S.const_taken, abs_nm)) == 0;
    printf("  [H1a] defineTypeOp \"->\" refused + zero orphans: %s\n", clean ? "PASS" : "FAIL");
    if (clean) pass++;
  }

  /* H1b: Legal user type "fun" via defineTypeOp MUST BE ACCEPTED (no "->" aliasing!) */
  {
    tr_term aty = 0, rty = 0; HolThm ar = {0}, ra = {0};
    tr_term fun_nm = mk1(ctx, H.S.g, tr_string(ctx, "fun", 3));
    tr_term abs_nm = mk1(ctx, H.S.g, tr_string(ctx, "abs_fun", 7));
    tr_term rep_nm = mk1(ctx, H.S.g, tr_string(ctx, "rep_fun", 7));
    bool ok = kernel_def_typeop(&H, fun_nm, abs_nm, rep_nm, NULL, 0, &wit, &aty, &rty, &ar, &ra);
    free(ar.deps.ids); free(ra.deps.ids);
    printf("  [H1b] defineTypeOp \"fun\" (legal user type) accepted: %s\n", ok ? "PASS" : "FAIL");
    if (ok) pass++;
  }

  /* H2: Atomic defineTypeOp (bad predicate with free var fails with ZERO orphan declarations!) */
  {
    /* Predicate with free var y: \r:bool. (y = r) */
    tr_term y_nm = mk1(ctx, H.S.g, tr_string(ctx, "y", 1));
    tr_term y_tm = TR_NONE, eqc = TR_NONE, eqy = TR_NONE, eqy_ty = TR_NONE, yr = TR_NONE, yr_ty = TR_NONE;
    tr_term bad_pred = TR_NONE, bad_pty = TR_NONE;
    if (!kernel_tm_var(&H, y_nm, H.S.t_ty_bool, &y_tm)) die("ctrl y");
    if (!kernel_tm_const(&H, H.S.t_nm_eq, mk_eq_ty(ctx, &H.S, H.S.t_ty_bool), &eqc)) die("ctrl eq");
    if (!kernel_tm_comb(&H, eqc, mk_eq_ty(ctx, &H.S, H.S.t_ty_bool), y_tm, H.S.t_ty_bool, &eqy, &eqy_ty)) die("ctrl eqy");
    if (!kernel_tm_comb(&H, eqy, eqy_ty, r_tm, H.S.t_ty_bool, &yr, &yr_ty)) die("ctrl yr");
    if (!kernel_tm_abs(&H, r_nm, H.S.t_ty_bool, yr, yr_ty, &bad_pred, &bad_pty)) die("ctrl bad_pred");
    tr_term bpx = TR_NONE, bpx_ty = TR_NONE;
    if (!kernel_tm_comb(&H, bad_pred, bad_pty, x_tm, x_ty, &bpx, &bpx_ty)) die("ctrl bpx");
    HolThm bad_wit = {0};
    if (!kernel_axiom(&H, NULL, 0, bpx, &bad_wit)) die("ctrl bad_wit");
    tr_term op_nm = mk1(ctx, H.S.g, tr_string(ctx, "OrphanTy", 8));
    tr_term abs_nm = mk1(ctx, H.S.g, tr_string(ctx, "orphanAbs", 9));
    tr_term rep_nm = mk1(ctx, H.S.g, tr_string(ctx, "orphanRep", 9));
    tr_term aty = 0, rty = 0; HolThm ar = {0}, ra = {0};
    bool ok = kernel_def_typeop(&H, op_nm, abs_nm, rep_nm, NULL, 0, &bad_wit, &aty, &rty, &ar, &ra);
    free(bad_wit.deps.ids);
    bool no_orphans = !ok &&
      sidx_lookup(&H.decl_idx, mk1(ctx, H.S.tyop_taken, op_nm)) == 0 &&
      sidx_lookup(&H.decl_idx, mk1(ctx, H.S.const_taken, abs_nm)) == 0 &&
      sidx_lookup(&H.decl_idx, mk1(ctx, H.S.const_taken, rep_nm)) == 0;
    printf("  [H2]  atomic defineTypeOp failure leaves ZERO orphan rows: %s\n", no_orphans ? "PASS" : "FAIL");
    if (no_orphans) pass++;
  }

  /* H3: Self-referential cyc = cyc (even after declaring cyc undefined & proving |- cyc = cyc) MUST BE REFUSED */
  {
    tr_term cyc_nm = mk1(ctx, H.S.g, tr_string(ctx, "cyc", 3));
    tr_term cyc_tm = TR_NONE;
    if (!kernel_tm_const(&H, cyc_nm, H.S.t_ty_bool, &cyc_tm)) die("ctrl cyc");
    HolThm cyc_refl = {0}, cyc_def = {0};
    if (!kernel_refl(&H, cyc_tm, &cyc_refl)) die("ctrl cyc refl");
    /* Inject |- cyc = cyc as a theorem row on decl_st to simulate claim squatting */
    tr_term squat = mk2(ctx, H.S.hol_thm, cyc_refl.g, cyc_refl.p);
    seed_rows(H.decl_st, &H.decl_idx, &squat, 1, false);
    bool ok = kernel_def_const(&H, cyc_nm, cyc_tm, H.S.t_ty_bool, &cyc_def);
    free(cyc_refl.deps.ids);
    printf("  [H3]  self-referential defineConst \"cyc\" := cyc refused: %s\n", !ok ? "PASS" : "FAIL");
    if (!ok) pass++;
  }

  /* H4a: Legal user type "var" via defineTypeOp MUST BE ACCEPTED (no hol:ty.var clash!) */
  {
    tr_term aty = 0, rty = 0; HolThm ar = {0}, ra = {0};
    tr_term var_nm = mk1(ctx, H.S.g, tr_string(ctx, "var", 3));
    tr_term abs_nm = mk1(ctx, H.S.g, tr_string(ctx, "abs_var", 7));
    tr_term rep_nm = mk1(ctx, H.S.g, tr_string(ctx, "rep_var", 7));
    bool ok = kernel_def_typeop(&H, var_nm, abs_nm, rep_nm, NULL, 0, &wit, &aty, &rty, &ar, &ra);
    free(ar.deps.ids); free(ra.deps.ids);
    printf("  [H4a] defineTypeOp \"var\" (legal user type) accepted: %s\n", ok ? "PASS" : "FAIL");
    if (ok) pass++;
  }

  /* H4b: Arity mismatch on declareTypeOp ("bool" at 1, "->" at 0, user "myty" at 1 then 2) MUST BE REFUSED */
  {
    tr_term my_nm = mk1(ctx, H.S.g, tr_string(ctx, "myty", 4));
    bool b1 = kernel_decl_tyop(&H, H.S.t_nm_bool, 1);
    bool a0 = kernel_decl_tyop(&H, H.S.t_nm_arrow, 0);
    bool m1 = kernel_decl_tyop(&H, my_nm, 1);
    bool m2 = kernel_decl_tyop(&H, my_nm, 2);
    bool ok = (!b1 && !a0 && m1 && !m2);
    printf("  [H4b] declareTypeOp arity checks (bool/1, ->/0, myty/1->2): %s\n", ok ? "PASS" : "FAIL");
    if (ok) pass++;
  }

  /* H5: One definition per name on step (different RHS refused; identical RHS idempotent w/ 0 new sig rows) */
  {
    tr_term dup_nm = mk1(ctx, H.S.g, tr_string(ctx, "dup_c", 5));
    HolThm d1 = {0}, d2 = {0}, d3 = {0};
    bool ok1 = kernel_def_const(&H, dup_nm, id_tm, id_ty, &d1);
    uint64_t f_before = H.def_const_fresh;
    bool ok2 = kernel_def_const(&H, dup_nm, id_tm, id_ty, &d2);     /* identical RHS: idempotent */
    bool ok3 = kernel_def_const(&H, dup_nm, x_tm, x_ty, &d3);       /* different RHS: REFUSED */
    free(d1.deps.ids); free(d2.deps.ids);
    bool ok = (ok1 && ok2 && H.def_const_fresh == f_before && !ok3);
    printf("  [H5]  one-def-per-name on step (1st ok, identical idemp w/ 0 new defs, diff refused): %s\n", ok ? "PASS" : "FAIL");
    if (ok) pass++;
  }

  free(wit.deps.ids);
  session_free(&H);
  printf("  Declaration-soundness controls: %u / %u PASSED\n\n", pass, total);
  return pass == total;
}

static bool run_audit_suite(tr_ctx *ctx, const HolProg *P, const char *audit_dir,
                            tr_backend backend, bool verify_ref) {
  char sv_path[512];
  snprintf(sv_path, sizeof(sv_path), "%s/stock_verdicts.txt", audit_dir);
  size_t len = 0;
  char *sv = read_entire_file(sv_path, &len);
  if (!sv) { fprintf(stderr, "Cannot read %s\n", sv_path); return false; }

  printf("=== 24 Adversarial Audit Articles (%s) ===\n", audit_dir);
  uint32_t total = 0, exact_match = 0, single_use_diff = 0, unexpected = 0;
  uint64_t sum_firings = 0, sum_atoms = 0, sum_ref_checks = 0, sum_ref_mis = 0;
  uint64_t sum_route_host = 0, sum_route_x86 = 0, sum_route_chk = 0;

  char *line = sv;
  while (line && *line) {
    char *nl = strchr(line, '\n');
    if (nl) *nl = '\0';
    if (line[0] && line[0] != '#') {
      char art_name[128], stock_v[32];
      if (sscanf(line, "%127s %31s", art_name, stock_v) == 2) {
        total++;
        char path[512];
        snprintf(path, sizeof(path), "%s/%s.art", audit_dir, art_name);
        HolSession H;
        session_init(&H, ctx, P, backend, verify_ref);
        OtVm V;
        bool acc = replay_article(&H, path, &V);
        const char *got = acc ? "ACCEPT" : "REFUSE";
        bool want_acc = (strcmp(stock_v, "ACCEPT") == 0);
        bool is_h_twice = (strcmp(art_name, "h-define-twice") == 0);
        const char *status = "FAIL";
        if (acc == want_acc) { status = "MATCH"; exact_match++; }
        else if (is_h_twice && !acc) { status = "SINGLE-USE-REFUSE (expected)"; single_use_diff++; }
        else { unexpected++; }

        printf("  %-36s stock=%-6s got=%-6s [%s] (exp=%llu/%llu, firings=%llu, atoms=%llu%s%s)\n",
               art_name, stock_v, got, status,
               (unsigned long long)V.passed, (unsigned long long)V.exports,
               (unsigned long long)H.stats.total_firings,
               (unsigned long long)H.stats.total_derived_atoms,
               V.errors ? ", err=" : "", V.errors ? V.last_err : "");
        sum_firings += H.stats.total_firings;
        sum_atoms += H.stats.total_derived_atoms;
        sum_ref_checks += H.stats.ref_checks;
        sum_ref_mis += H.stats.ref_mismatches;
        sum_route_host += H.stats.route_host;
        sum_route_x86 += H.stats.route_x86;
        sum_route_chk += H.stats.route_checked;
        vm_free(&V);
        session_free(&H);
      }
    }
    line = nl ? nl + 1 : NULL;
  }
  free(sv);

  printf("  Audit summary: %u/%u exact stock matches, %u intentional single-use refusal (h-define-twice), %u unexpected\n",
         exact_match, total, single_use_diff, unexpected);
  printf("  Audit totals: firings=%llu, derived_atoms=%llu, routes(host=%llu, x86=%llu, checked=%llu)\n",
         (unsigned long long)sum_firings, (unsigned long long)sum_atoms,
         (unsigned long long)sum_route_host, (unsigned long long)sum_route_x86,
         (unsigned long long)sum_route_chk);
  if (verify_ref) {
    printf("  tc_find_matches cross-check: %llu fixpoints checked, %llu mismatches\n",
           (unsigned long long)sum_ref_checks, (unsigned long long)sum_ref_mis);
  }

  /* Also run the 7 hand-written control articles in parent dir (tests/articles/) */
  char parent_dir[512];
  snprintf(parent_dir, sizeof(parent_dir), "%s/..", audit_dir);
  struct { const char *name; bool expect_accept; } ctrls[7] = {
    {"capture-avoided", true},
    {"capture-claimed", false},
    {"abs-free-in-hypothesis", false},
    {"substitution-map", true},
    {"substitution-first-pair-claimed", false},
    {"operator-named-fun", true},
    {"operator-named-fun-applied", false},
  };
  printf("\n=== 7 Hand-Written Control Articles (%s) ===\n", parent_dir);
  uint32_t cpass = 0;
  for (int i = 0; i < 7; i++) {
    char path[1024];
    snprintf(path, sizeof(path), "%s/%s.art", parent_dir, ctrls[i].name);
    HolSession H;
    session_init(&H, ctx, P, backend, verify_ref);
    OtVm V;
    bool acc = replay_article(&H, path, &V);
    bool ok = (acc == ctrls[i].expect_accept);
    if (ok) cpass++;
    printf("  %-36s expect=%-6s got=%-6s [%s] (firings=%llu, atoms=%llu%s%s)\n",
           ctrls[i].name, ctrls[i].expect_accept ? "ACCEPT" : "REFUSE",
           acc ? "ACCEPT" : "REFUSE", ok ? "PASS" : "FAIL",
           (unsigned long long)H.stats.total_firings,
           (unsigned long long)H.stats.total_derived_atoms,
           V.errors ? ", err=" : "", V.errors ? V.last_err : "");
    vm_free(&V);
    session_free(&H);
  }
  printf("  Hand-written controls: %u / 7 PASSED\n\n", cpass);
  return unexpected == 0 && cpass == 7 && sum_ref_mis == 0;
}

static bool run_base_session(tr_ctx *ctx, const HolProg *P, const char *order_file,
                             tr_backend backend, bool verify_ref, uint32_t max_articles) {
  size_t len = 0;
  char *buf = read_entire_file(order_file, &len);
  if (!buf) { fprintf(stderr, "Cannot read order file %s\n", order_file); return false; }

  HolSession H;
  session_init(&H, ctx, P, backend, verify_ref);

  double t_all0 = now_ms();
  uint32_t n_arts = 0, n_ok = 0;
  char *line = buf;
  while (line && *line) {
    char *nl = strchr(line, '\n');
    if (nl) *nl = '\0';
    size_t ll = strlen(line);
    while (ll > 0 && (line[ll - 1] == '\r' || line[ll - 1] == ' ')) line[--ll] = '\0';
    if (ll > 0) {
      if (max_articles && n_arts >= max_articles) break;
      n_arts++;
      const char *base = strrchr(line, '/');
      base = base ? base + 1 : line;

      uint64_t f0 = H.stats.total_firings;
      uint64_t a0 = H.stats.total_derived_atoms;
      uint64_t fn0 = H.stats.fire_ns;
      double t0 = now_ms();
      OtVm V;
      bool ok = replay_article(&H, line, &V);
      double dt = now_ms() - t0;
      uint64_t df = H.stats.total_firings - f0;
      uint64_t da = H.stats.total_derived_atoms - a0;
      double dfire = (double)(H.stats.fire_ns - fn0) * 1e-6;
      if (ok) n_ok++;

      printf("[%2u] %-30s %s exp=%3llu/%-3llu err=%llu cmds=%6llu firings=%7llu atoms=%8llu fire=%6.2fms wall=%6.2fms%s%s\n",
             n_arts, base, ok ? "OK  " : "FAIL",
             (unsigned long long)V.passed, (unsigned long long)V.exports,
             (unsigned long long)V.errors, (unsigned long long)V.commands,
             (unsigned long long)df, (unsigned long long)da, dfire, dt,
             V.errors ? " err=" : "", V.errors ? V.last_err : "");
      fflush(stdout);
      vm_free(&V);
      if (!ok) {
        fprintf(stderr, "STOPPING on first failure in %s\n", base);
        break;
      }
    }
    line = nl ? nl + 1 : NULL;
  }
  free(buf);
  double t_all = now_ms() - t_all0;

  /* Count distinct open assumptions actually referenced by exported theorems */
  bool *used_ax = (bool *)xcalloc(H.n_open_ax ? H.n_open_ax : 1, sizeof(bool));
  for (uint32_t i = 0; i < H.exported.cap; i++) {
    SeqEntry *e = H.exported.buckets[i];
    if (!e) continue;
    for (uint32_t j = 0; j < e->deps.n; j++) {
      if (e->deps.ids[j] < H.n_open_ax) used_ax[e->deps.ids[j]] = true;
    }
  }
  uint32_t distinct_used = 0;
  for (uint32_t i = 0; i < H.n_open_ax; i++) if (used_ax[i]) distinct_used++;

  printf("\n=== Session Summary ===\n");
  printf("  Articles:             %u / %u passed\n", n_ok, n_arts);
  printf("  Exported theorems:    %llu / %llu passed\n",
         (unsigned long long)H.total_passed, (unsigned long long)H.total_exports);
  printf("  Definitions:          defineConst(fresh=%llu, idemp=%llu), defineTypeOp(fresh=%llu, idemp=%llu)\n",
         (unsigned long long)H.def_const_fresh, (unsigned long long)H.def_const_idemp,
         (unsigned long long)H.def_typeop_fresh, (unsigned long long)H.def_typeop_idemp);
  printf("  Axioms linked/open:   %llu linked, %llu open\n",
         (unsigned long long)H.total_axioms_linked, (unsigned long long)H.total_axioms_open);
  printf("  Distinct open axioms: %u total recorded, %u referenced by exports\n",
         H.n_open_ax, distinct_used);
  printf("  Rules in kernel:      %u (+ %u initial signature/bvar rows)\n", P->nrules, P->ninit);
  printf("  Total firings:        %llu (FO=%llu, @text=%llu, @apply=%llu; with absent=%llu)\n",
         (unsigned long long)H.stats.total_firings,
         (unsigned long long)H.stats.firings_fo,
         (unsigned long long)H.stats.firings_text,
         (unsigned long long)H.stats.firings_apply,
         (unsigned long long)H.stats.firings_absent);
  printf("  Total derived atoms:  %llu (decl_state rows=%u)\n",
         (unsigned long long)H.stats.total_derived_atoms, H.decl_idx.ht_count);
  printf("  Decision routes:      host=%llu, x86=%llu, checked=%llu, other=%llu\n",
         (unsigned long long)H.stats.route_host,
         (unsigned long long)H.stats.route_x86,
         (unsigned long long)H.stats.route_checked,
         (unsigned long long)H.stats.route_other);
  printf("  Timing:               tr_fire_ext=%.2f ms, total wall=%.2f ms (%.3f s)\n",
         (double)H.stats.fire_ns * 1e-6, t_all, t_all * 1e-3);
  printf("  ctx hash-cons terms:  %zu\n", tr_ctx_terms(ctx));
  if (verify_ref) {
    printf("  tc_find_matches ref:  %llu checks, %llu mismatches\n",
           (unsigned long long)H.stats.ref_checks, (unsigned long long)H.stats.ref_mismatches);
  }

  printf("\n=== Distinct Open Assumptions (%u) ===\n", H.n_open_ax);
  for (uint32_t i = 0; i < H.n_open_ax; i++) {
    printf("  [ax %u] (hyps=%u, used_by_exports=%s) ", i, H.open_ax_list[i]->nhyps,
           used_ax[i] ? "yes" : "no");
    tc_print_sexpr(stdout, ctx, H.open_ax_list[i]->concl);
    printf("\n");
  }

  /* Print top 15 rules by firing count */
  printf("\n=== Top 15 Rules by Firing Count ===\n");
  uint32_t *order = (uint32_t *)xmalloc(P->nrules * sizeof(uint32_t));
  for (uint32_t i = 0; i < P->nrules; i++) order[i] = i;
  for (uint32_t i = 0; i < 15 && i < P->nrules; i++) {
    uint32_t best = i;
    for (uint32_t j = i + 1; j < P->nrules; j++) {
      if (H.stats.per_rule_firings[order[j]] > H.stats.per_rule_firings[order[best]]) best = j;
    }
    uint32_t tmp = order[i]; order[i] = order[best]; order[best] = tmp;
    uint64_t cnt = H.stats.per_rule_firings[order[i]];
    if (cnt == 0) break;
    printf("  %2u. %-24s %10llu (%.1f%%)\n", i + 1, P->rules[order[i]].name,
           (unsigned long long)cnt,
           100.0 * (double)cnt / (double)(H.stats.total_firings ? H.stats.total_firings : 1));
  }
  free(order);
  free(used_ax);

  bool all_ok = (n_ok == n_arts && H.stats.ref_mismatches == 0);
  session_free(&H);
  return all_ok;
}

int main(int argc, char **argv) {
  const char *rules_path = "hol_binder_kernel.tcalc";
  const char *audit_dir = NULL;
  const char *order_file = NULL;
  const char *single_art = NULL;
  bool do_controls = false;
  bool verify_ref = false;
  uint32_t max_articles = 0;
  tr_backend backend = TR_BACKEND_C;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--rules") == 0 && i + 1 < argc) rules_path = argv[++i];
    else if (strcmp(argv[i], "--audit") == 0 && i + 1 < argc) audit_dir = argv[++i];
    else if (strcmp(argv[i], "--base") == 0 && i + 1 < argc) order_file = argv[++i];
    else if (strcmp(argv[i], "--article") == 0 && i + 1 < argc) single_art = argv[++i];
    else if (strcmp(argv[i], "--controls") == 0) do_controls = true;
    else if (strcmp(argv[i], "--verify-ref") == 0) verify_ref = true;
    else if (strcmp(argv[i], "--max-articles") == 0 && i + 1 < argc) max_articles = (uint32_t)atoi(argv[++i]);
    else if (strcmp(argv[i], "--backend") == 0 && i + 1 < argc) {
      const char *b = argv[++i];
      if (strcmp(b, "c") == 0) backend = TR_BACKEND_C;
      else if (strcmp(b, "x86") == 0) backend = TR_BACKEND_X86;
      else if (strcmp(b, "checked") == 0) backend = TR_BACKEND_CHECKED;
      else die("unknown --backend (use c|x86|checked)");
    } else {
      fprintf(stderr, "Usage: %s [--rules FILE] [--backend c|x86|checked] [--verify-ref] [--controls] [--audit DIR] [--base ORDER_FILE] [--max-articles N] [--article FILE]\n", argv[0]);
      return 2;
    }
  }

  tr_ctx *ctx = tr_ctx_new();
  double t0 = now_ms();
  HolProg P;
  load_tcalc_program(ctx, rules_path, &P);
  double t_load = now_ms() - t0;
  printf("Loaded %s: %u rules, %u initial rows in %.2f ms\n\n",
         rules_path, P.nrules, P.ninit, t_load);

  bool ok = true;
  if (do_controls) ok &= run_decl_controls_on(ctx, &P, backend, verify_ref);
  if (audit_dir)   ok &= run_audit_suite(ctx, &P, audit_dir, backend, verify_ref);
  if (single_art) {
    HolSession H;
    session_init(&H, ctx, &P, backend, verify_ref);
    OtVm V;
    double ts0 = now_ms();
    bool acc = replay_article(&H, single_art, &V);
    double ts1 = now_ms();
    printf("Article %s: %s (exp=%llu/%llu, err=%llu, firings=%llu, atoms=%llu, wall=%.2fms%s%s)\n",
           single_art, acc ? "ACCEPT" : "REFUSE",
           (unsigned long long)V.passed, (unsigned long long)V.exports,
           (unsigned long long)V.errors, (unsigned long long)H.stats.total_firings,
           (unsigned long long)H.stats.total_derived_atoms, ts1 - ts0,
           V.errors ? ", err=" : "", V.errors ? V.last_err : "");
    vm_free(&V);
    session_free(&H);
    ok &= acc;
  }
  if (order_file) ok &= run_base_session(ctx, &P, order_file, backend, verify_ref, max_articles);

  tr_ctx_free(ctx);
  return ok ? 0 : 1;
}
