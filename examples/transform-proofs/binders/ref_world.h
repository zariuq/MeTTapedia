/* A world of the reference kernel (tcalc/reference/tcalc_ref.c) for the binder specimens: one firing helper,
 * the object signature's judgment symbols, and the measurements each proof reports.
 *
 * A rule is data: patterns it takes and reads, equations it tells (pattern = a value the proof supplies), and the
 * atoms it makes. The kernel decides every firing; this file only passes the rule and the selected occurrences. */
#ifndef BINDERS_REF_WORLD_H
#define BINDERS_REF_WORLD_H

#include "rk.h"

#include <stdlib.h>
#include <string.h>
#include <time.h>

static tr_ctx *C;
static tr_state *S;
static rk_engine E;
static uint32_t s_thm;

typedef struct {
  const char *what;
  uint32_t locals;
  tr_term take[2], read[4], tell[4], make[2];
  tr_term same[2][2]; /* equations between the rule's own patterns, told after the proof's values */
  int ntake, nread, ntell, nmake, nsame;
  int law, prefix;    /* the checked treatment: which rule this is a raised copy of, and over how many binders */
} rule_t;

static tr_term L(uint32_t i) { return tr_local(C, i); }
static tr_term THM(tr_term p) { return tr_app(C, s_thm, &p); }

/* The kernel's firing of r in state st on the selected occurrences (takes, then reads) with the proof's values
 * for its tells. `locals`, when not NULL, receives the value of each unknown; `made`, the atoms made.
 * Returns the first atom made, or 0 when the kernel refuses. */
static tr_occ kernel_fire(tr_state *st, const rule_t *r, const tr_occ *occs, const tr_term *vals, tr_term *locals,
                          tr_occ *made) {
  tr_use uses[6];
  tr_eq eqs[6];
  tr_make mks[2];
  tr_occ own[2] = {0, 0};
  if (!made) made = own;
  for (int i = 0; i < r->ntake + r->nread; i++)
    uses[i] = (tr_use){i < r->ntake ? r->take[i] : r->read[i - r->ntake], occs[i]};
  for (int i = 0; i < r->ntell; i++) eqs[i] = (tr_eq){r->tell[i], vals[i]};
  for (int i = 0; i < r->nsame; i++) eqs[r->ntell + i] = (tr_eq){r->same[i][0], r->same[i][1]};
  for (int i = 0; i < r->nmake; i++) mks[i] = (tr_make){r->make[i], 0, 0};
  tr_firing f = {.locals = r->locals,
                 .takes = uses,
                 .ntakes = (size_t)r->ntake,
                 .reads = uses + r->ntake,
                 .nreads = (size_t)r->nread,
                 .tells = eqs,
                 .ntells = (size_t)(r->ntell + r->nsame),
                 .makes = mks,
                 .nmakes = (size_t)r->nmake};
  tr_result res = {.made = made, .locals = locals};
  if (tr_fire(st, &f, &res) != TR_ADMITTED) return 0;
  if (st == S && tr_vars(st) != 0) {
    fprintf(stderr, "rule '%s' left an unknown unbound: a schematic atom was made\n", r->what);
    exit(3);
  }
  return made[0];
}

#ifndef CHECKED
/* Fires r: the kernel's own matcher decides the instance. */
static tr_occ fire(const rule_t *r, const tr_occ *occs, const tr_term *vals) {
  tr_occ o = kernel_fire(S, r, occs, vals, NULL, NULL);
  if (o) E.fired++;
  else E.refused++;
  return o;
}
#else
static tr_occ fire(const rule_t *r, const tr_occ *occs, const tr_term *vals);
#endif

/* A hypothesis or an axiom of the theory, placed by its owner (not a step of a proof). */
static tr_occ given(tr_term label) {
  rule_t r = {.what = "given", .make = {label}, .nmake = 1};
  tr_occ o = kernel_fire(S, &r, NULL, NULL, NULL, NULL);
  if (!o) {
    fputs("a given atom was refused\n", stderr);
    exit(3);
  }
  return o;
}

static tr_term label_of(tr_occ o) { return rk_label(&E, o); }

/* The verdict on a claimed statement: the atom is the claim, term for term. */
static bool claimed(tr_occ o, tr_term claim) {
  tr_term label;
  return o && tr_present(S, o, &label) && label == claim;
}

static void world_open(void) {
  C = tr_ctx_new();
  S = tr_state_new(C);
  rk_engine_init(&E, C, S);
  s_thm = tr_symbol(C, "thm", 1);
}
static void world_close(void) {
  rk_engine_free(&E);
  tr_state_free(S);
  tr_ctx_free(C);
}

/* Measurements of one proof: firings admitted, atoms made, term nodes interned while it ran. */
typedef struct {
  uint64_t fired;
  size_t atoms, nodes;
  double us;
} mark_t;
static double total_us; /* the time of every measured proof of this run */
static mark_t mark(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (mark_t){E.fired, tr_present_count(S), tr_ctx_terms(C), t.tv_sec * 1e6 + t.tv_nsec * 1e-3};
}

static int failures;
/* `from` and `to` are taken before the first firing of the proof and after its last, before any verdict. */
static void row(const char *treatment, const char *proof, bool accepted, mark_t from, mark_t to, int source_steps,
                unsigned source_nodes) {
  printf("%-7s %-22s %-8s firings %3llu  atoms %3zu  nodes %3zu  source steps %d  source nodes %u  %6.1f us\n",
         treatment, proof, accepted ? "accepted" : "REFUSED", (unsigned long long)(to.fired - from.fired),
         to.atoms - from.atoms, to.nodes - from.nodes, source_steps, source_nodes, to.us - from.us);
  total_us += to.us - from.us;
  if (!accepted) failures++;
}
static void accepts(const char *treatment, const char *what, bool accepted) {
  printf("%-7s   control: %-58s %s\n", treatment, what, accepted ? "accepted" : "REFUSED");
  if (!accepted) failures++;
}
static void control(const char *treatment, const char *what, bool refused) {
  printf("%-7s   control: %-58s %s\n", treatment, what, refused ? "refused" : "ACCEPTED");
  if (!refused) failures++;
}

#endif
