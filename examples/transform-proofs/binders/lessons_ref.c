/* Runs a program of the lesson language (the .tcalc files of lessons/ and ../curriculum/) on the reference
 * engine (tcalc/reference/tcalc_ref.c and tcalc_engine.c), where binding is part of the step.
 *
 *   lessons_ref [--trace] [--backend c|x86|checked|vericore] [--check|--emit-lesson] [--until RULE] [--by-rule] [--only HEAD]
 *               THEORY... [--lesson LESSON...]
 *
 * The files are read as one program. --backend names what decides a firing: the C routines (the default), the
 * x86-64 images, both compared, or the images alone (vericore), which give no verdict on a firing they do not
 * cover. --check reads and checks the files and runs nothing. --emit-lesson does the same and prints each
 * accepted lesson atom inside (put ...) so CeTTa reads even a (prove ...) atom as data.
 * --until RULE stops after the first firing of that
 * rule. --by-rule prints how often each rule fired. --only HEAD prints only the rows (HEAD ...).
 *
 * The language is the one CeTTa reads under --lang tcalc, as far as the lessons use it: rows, and rules with
 * read, take, make, tell, check (=, /=, <, <=, a side possibly a sum (+ A B)) and absent, over a set store
 * ((store set) must be declared). A term is an S-expression. (h a b) is a list of three terms, whatever h is, so
 * a pattern ($op $a $b) meets it.
 *
 * A theory file may say anything. One declaration is added for it. After (native-binder lam) in a theory file,
 * to the end of that file:
 *   (lam T)            is the engine's binder
 *   ^N                 is the variable bound N binders out
 *   (@apply $F T ...)  is the unknown F applied to terms
 *   (@text $V)         is the value of V copied as it stands
 * A file without the declaration has none of these: there (lam T) is a list of two terms, as in CeTTa.
 *
 * A row with unknowns ($name) has them for itself: every firing that reads the row reads a new copy of it, as a
 * rule is read. A firing may leave an unknown in a row it makes only if its rule says (open) or (freeze).
 *   (open)     each row the firing makes keeps the unknowns left in it as its own. Two rows that differ only in
 *              the names of their unknowns are one row.
 *   (freeze)   each unknown left in the rows the firing makes gets a new name of its own, different from every
 *              other term.
 * A firing of any other rule that would leave an unknown in a row is not fired. So no unknown is ever shared
 * between two rows: a row is a value. More clauses:
 *   (new $x)   $x is, at every firing, a name of its own (the engine makes it).
 *   (still P)  P is one of the rule's read patterns; after the firing's equations it is still the row that was
 *              read, as it stands: the firing has not made that row less general. Otherwise it is not fired.
 * Three clauses are guards the engine decides, as it decides a check (tc_read_rule):
 *   (apart A B)  A and B differ: the disequation (check (/= A B)), which holds where no solution of the
 *              firing makes the two one term. Otherwise it is not fired.
 *   (symbol $x)  what $x stands for is one symbol, written as a token that reads back as that symbol (the
 *              engine's kind check, tr_atom_kind): not a list of any length, not a number, not an unknown.
 *              Otherwise it is not fired. (A check (/= $x ($h . $r)) says less: a tail stands for at most 8
 *              elements, so it lets a list of ten through.)
 *   (name $x)  what $x stands for is a name a proof may bind: one symbol that is not reserved, (absent
 *              (reserved $x)). A symbol a theory file mentions or a name a lesson declares is reserved (a
 *              rule, a judgment, a word of the proof language, a theorem): this file publishes the fact
 *              (reserved S) for each before the run.
 *   (general)  the firing's solution is the most general one among the solutions of its equations: the engine
 *              solves them again by pattern steps and finds the same answer (tr_firing_ext.general). Otherwise
 *              the firing gets no verdict and is not fired.
 * In a rule, a list may end in a tail: (a b . $r) is a list that starts with a and b, of at most 8 further
 * elements, and $r is the list of those, written (more X (more Y end)). In a check (/= A B) it means every length.
 *
 * A theory that gives judgments by rules (lessons/derivations.tcalc) says each rule in a row
 * (constructor NAME FAMILY ...) and each judgment's rules in a row (family FAMILY NAMES), NAMES being end or
 * (more NAME NAMES). The two must agree, or a case could go unasked: every constructor is named once in the
 * row of its family, every name there has its constructor row, and a family has one row. Checked at load.
 *
 * A lesson file (after --lesson) may add only what the theory lets a lesson add. The theory says it in rows:
 *   (lesson-row HEAD)            a lesson may have rows (HEAD ...); (lesson-row HEAD N): of N elements
 *   (declares HEAD N)            in such a row, element N is a name the lesson declares
 *   (binding-form HEAD N ...)    in a term or proof (HEAD ...), each element N ... is one name it binds
 *   (binding-list HEAD N ...)    in a term or proof (HEAD ...), each element N ... is a list of names it binds
 *                                (a position is one or the other: a list where one name is bound is refused)
 *   (own-unknowns HEAD)          such a row of a lesson may have unknowns
 * A declared name is one symbol: not a number, not a list, not a symbol the theory mentions anywhere, and not
 * declared twice. A bound name is one symbol under the same conditions, and is not a declared name. Every other
 * row is refused, so a lesson cannot add a rule, a table of the theory, or a row that a trusted rule reads as
 * the theory's. A refused lesson exits with status 3.
 *
 * The run: one firing at a time, each a firing the engine admits in the store as it then is and that changes the
 * store (a made row already present adds nothing; a firing that changes nothing is no step), until none is left.
 * Rules that only read and make have one such final store. The engine finds the matches (tc_find_matches) and
 * decides every firing (tr_fire_ext); this file passes them on and counts.
 */
#include "tcalc_engine.h"
#include "tcalc_ref_internal.h"   /* tr_term_is_rigid: a term without unknowns, known without walking it */

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void die(const char *file, int line, const char *msg, const char *what) {
  fprintf(stderr, "%s:%d: %s%s%s\n", file, line, msg, what ? ": " : "", what ? what : "");
  exit(2);
}
static void *grow(void *p, size_t n) {
  p = realloc(p, n);
  if (!p) { fprintf(stderr, "out of memory\n"); exit(2); }
  return p;
}

/* ---- reader: S-expressions ---- */
typedef struct node {
  char *atom;            /* NULL: a list */
  struct node **item;
  size_t n;
  int line;
} node;

typedef struct { const char *file, *p; int line; } reader;

static void skip(reader *r) {
  for (;;) {
    while (*r->p && isspace((unsigned char)*r->p)) { if (*r->p == '\n') r->line++; r->p++; }
    if (*r->p != ';') return;
    while (*r->p && *r->p != '\n') r->p++;
  }
}
static node *read_node(reader *r) {
  skip(r);
  node *nd = calloc(1, sizeof *nd);
  nd->line = r->line;
  if (*r->p == '(') {
    r->p++;
    for (;;) {
      skip(r);
      if (!*r->p) die(r->file, nd->line, "this parenthesis is never closed", NULL);
      if (*r->p == ')') { r->p++; return nd; }
      nd->item = grow(nd->item, (nd->n + 1) * sizeof *nd->item);
      nd->item[nd->n++] = read_node(r);
    }
  }
  if (*r->p == ')') die(r->file, r->line, "a closing parenthesis with nothing open", NULL);
  const char *start = r->p;
  while (*r->p && !isspace((unsigned char)*r->p) && *r->p != '(' && *r->p != ')' && *r->p != ';') r->p++;
  nd->atom = strndup(start, (size_t)(r->p - start));
  return nd;
}
static bool is_list(const node *nd, const char *head) {
  return !nd->atom && nd->n > 0 && nd->item[0]->atom && strcmp(nd->item[0]->atom, head) == 0;
}

/* ---- terms ---- */
static tr_ctx *C;
static const char *binder;   /* the binder's name in the file being read, or NULL */
#define LIST_SYMBOL ","

/* A position of a theory form: a number from 1 that an int holds. A larger one is refused, never cut short.
 * (A number in a term is of any size: tr_number_token.) */
static bool position(const char *a, int *out) {
  uint64_t v;
  if (!tr_parse_count(a, INT_MAX, &v) || v < 1) return false;
  *out = (int)v;
  return true;
}
static void print_term(FILE *out, tr_term t) {
  switch (tr_term_kind(C, t)) {
  case TR_CODE: fprintf(out, "%lld", (long long)tr_term_code(C, t)); return;
  case TR_BIGNAT: {
    size_t len = 0;
    const char *d = tr_term_bignum(C, t, &len);
    fwrite(d, 1, len, out);
    return;
  }
  case TR_BVAR: fprintf(out, "^%llu", (unsigned long long)tr_bvar_index(C, t)); return;
  case TR_LAM: fputs("(lam ", out); print_term(out, tr_term_arg(C, t, 0)); fputc(')', out); return;
  case TR_APP: {
    uint32_t n = tr_term_arity(C, t);
    const char *name = tr_symbol_name(C, tr_term_symbol(C, t));
    if (n == 0) { fputs(name, out); return; }
    bool list = strcmp(name, LIST_SYMBOL) == 0;
    fputc('(', out);
    if (!list) fputs(name, out);
    for (uint32_t i = 0; i < n; i++) { if (i || !list) fputc(' ', out); print_term(out, tr_term_arg(C, t, i)); }
    fputc(')', out);
    return;
  }
  case TR_VAR: fprintf(out, "?%u", tr_term_index(C, t)); return;
  case TR_LOCAL: fprintf(out, "$%u", tr_term_index(C, t)); return;
  case TR_NAME: fprintf(out, "@%u", tr_term_index(C, t)); return;
  case TR_FRESH: fprintf(out, "#%u", tr_term_index(C, t)); return;
  case TR_STRING: fputs("\"...\"", out); return;
  }
}

/* ---- the program ---- */
typedef struct {
  char *name;
  int file;              /* index of the file the rule is written in */
  bool takes_rows, open, freeze;
  uint64_t fired;
  size_t first;          /* the rule as written, when this is one of its copies */
  tr_term still;         /* (still P): P, or TR_NONE */
  size_t still_read;     /* which read P is */
  bool general;          /* (general): the engine checks that the solution is most general */
} rule_info;

static tc_rule *rules;
static rule_info *info;
static size_t nrules;
static tr_term *rows;
static uint32_t *row_unknowns;   /* how many unknowns of its own each row has */
static size_t nrows;
static bool store_set;

#define PUSH(arr, n, x) ((arr) = grow((arr), ((n) + 1) * sizeof *(arr)), (arr)[(n)++] = (x))

/* The text of a node as written: its tokens and lists, without comments. */
static void node_text_into(const node *nd, char **buf, size_t *len, size_t *cap) {
  const char *piece = nd->atom ? nd->atom : "(";
  size_t k = strlen(piece);
  while (*len + k + 2 > *cap) { *cap = *cap ? 2 * *cap : 256; *buf = grow(*buf, *cap); }
  memcpy(*buf + *len, piece, k);
  *len += k;
  if (nd->atom) return;
  for (size_t i = 0; i < nd->n; i++) {
    if (i) { while (*len + 2 > *cap) { *cap *= 2; *buf = grow(*buf, *cap); } (*buf)[(*len)++] = ' '; }
    node_text_into(nd->item[i], buf, len, cap);
  }
  while (*len + 2 > *cap) { *cap *= 2; *buf = grow(*buf, *cap); }
  (*buf)[(*len)++] = ')';
}
static char *node_text(const node *nd) {
  char *buf = NULL;
  size_t len = 0, cap = 0;
  node_text_into(nd, &buf, &len, &cap);
  buf = grow(buf, len + 1);
  buf[len] = '\0';
  return buf;
}

/* One reading of a rule, as the engine read it (tc_read_rule), with what this runner checks itself kept
 * beside it. A rule that only reads, and makes rows without unknowns, is searched as one copy for each
 * row it makes, the copy asking that this row is not there yet: the search then finds the firings that
 * add a row and not, every time, all that ever fired. What fires and what it makes are as the rule says. */
static void add_rule(const char *file, int fileno_, int line, const tc_rule_form *f, size_t copy_of) {
  tc_rule r = f->rule;
  for (size_t i = 0; i < nrules && copy_of == SIZE_MAX; i++)
    if (info[i].first == i && strcmp(info[i].name, r.name) == 0) die(file, line, "two rules have this name", r.name);
  rules = grow(rules, (nrules + 1) * sizeof *rules);
  info = grow(info, (nrules + 1) * sizeof *info);
  rules[nrules] = r;
  info[nrules] = (rule_info){(char *)r.name, fileno_, r.ntakes > 0, f->open, f->freeze, 0,
                             copy_of == SIZE_MAX ? nrules : copy_of, f->still, f->still_read, f->general};
  nrules++;
  if (!f->open && !f->freeze && r.ntakes == 0 && r.nmakes > 0) {
    size_t written = nrules - 1;
    for (size_t k = 0; k < r.nmakes; k++) {
      tr_guard *g = grow(NULL, (r.nguards + 1) * sizeof *g);
      if (r.nguards) memcpy(g, r.guards, r.nguards * sizeof *g);
      g[r.nguards] = (tr_guard){.kind = TR_G_NONE, .a = r.makes[k].label};
      tc_rule copy = r;
      copy.guards = g;
      copy.nguards = r.nguards + 1;
      copy.guard_exts = calloc(r.nguards + 1, sizeof(tr_guard_ext));
      if (k == 0) { rules[written] = copy; continue; }
      rules = grow(rules, (nrules + 1) * sizeof *rules);
      info = grow(info, (nrules + 1) * sizeof *info);
      rules[nrules] = copy;
      info[nrules] = info[written];
      nrules++;
    }
    /* each copy has its own guards: the reading's are no longer anyone's */
    free((void *)r.guards);
    free((void *)r.guard_exts);
  }
}

/* (rule ...): the engine reads it, once for each length of each tail (tc_read_rule). */
static void load_rule(const char *file, int fileno_, const node *nd) {
  char *text = node_text(nd), *err = NULL;
  tc_rule_form *forms = NULL;
  size_t n = tc_read_rule(C, binder, text, &forms, &err);
  free(text);
  if (n == 0) die(file, nd->line, err ? err : "not a rule", NULL);
  size_t first = SIZE_MAX;
  for (size_t k = 0; k < n; k++) {
    size_t at = nrules;
    add_rule(file, fileno_, nd->line, &forms[k], first);
    if (first == SIZE_MAX) first = at;
  }
  free(forms);   /* the readings' arrays now belong to the rules */
}

/* ---- what a lesson may add ---- */
typedef struct { const char **s; size_t n; } names;
typedef struct { const char *head; int pos[6]; int n; } form;
static names theory_symbols, lesson_rows, declared, own_unknowns;
static form *row_lengths;   /* (lesson-row HEAD N): such a row has N elements */
static size_t nrow_lengths;
static form *declares, *binding, *binding_lists;
static size_t ndeclares, nbinding, nbinding_lists;
static node **lesson_nodes;
static const char **lesson_files;
static size_t nlesson_nodes;

static bool in_names(const names *set, const char *a) {
  for (size_t i = 0; i < set->n; i++) if (strcmp(set->s[i], a) == 0) return true;
  return false;
}
static void add_name(names *set, const char *a) {
  if (!in_names(set, a)) PUSH(set->s, set->n, a);
}
static void refuse(const char *file, int line, const char *why, const char *what) {
  fprintf(stderr, "refused at load: %s:%d: %s%s%s\n", file, line, why, what ? ": " : "", what ? what : "");
  exit(3);
}
/* The symbols a theory file mentions in its terms: in its rows, and in the terms a rule reads, makes, tells or
 * checks. A rule's own name and the words of its clauses (read, make, check, /=, ...) are no symbol of a term. */
static void theory_mentions(const node *nd) {
  if (nd->atom) { if (nd->atom[0] != '$' && !tr_number_token(nd->atom)) add_name(&theory_symbols, nd->atom); return; }
  if (nd->n >= 2 && nd->item[0]->atom && strcmp(nd->item[0]->atom, "rule") == 0) {
    for (size_t i = 2; i < nd->n; i++) {
      const node *cl = nd->item[i];
      if (cl->atom || cl->n == 0) { theory_mentions(cl); continue; }
      bool relations = cl->item[0]->atom && (strcmp(cl->item[0]->atom, "check") == 0 || strcmp(cl->item[0]->atom, "tell") == 0);
      for (size_t j = 1; j < cl->n; j++) {
        const node *x = cl->item[j];
        if (relations && !x->atom && x->n == 3) { theory_mentions(x->item[1]); theory_mentions(x->item[2]); }
        else theory_mentions(x);
      }
    }
    return;
  }
  for (size_t i = 0; i < nd->n; i++) theory_mentions(nd->item[i]);
}
static void theory_form(const char *file, const node *nd, form **list, size_t *n) {
  form f = {0};
  int p;
  if (nd->n < 3 || !nd->item[1]->atom) die(file, nd->line, "expected (KIND HEAD N ...)", NULL);
  f.head = nd->item[1]->atom;
  for (size_t i = 2; i < nd->n; i++) {
    if (!nd->item[i]->atom || !position(nd->item[i]->atom, &p) || f.n == 6)
      die(file, nd->line, "a position is a number from 1", nd->item[i]->atom);
    f.pos[f.n++] = p;
  }
  for (size_t k = 0; k < *n; k++)   /* two theory files may say the same */
    if (strcmp((*list)[k].head, f.head) == 0 && (*list)[k].n == f.n &&
        memcmp((*list)[k].pos, f.pos, sizeof f.pos) == 0) return;
  PUSH(*list, *n, f);
}
/* Two theory files that disagree whether a position binds one name or a list of names. */
static void binding_disagree(const char *file, const node *nd, const form *other, size_t nother) {
  int p;
  if (nd->n < 3 || !nd->item[1]->atom) return;   /* theory_form says what is wrong */
  for (size_t k = 0; k < nother; k++)
    if (strcmp(other[k].head, nd->item[1]->atom) == 0)
      for (size_t i = 2; i < nd->n; i++)
        for (int j = 0; j < other[k].n; j++)
          if (nd->item[i]->atom && position(nd->item[i]->atom, &p) && p == other[k].pos[j])
            die(file, nd->line, "a position binds one name in one declaration and a list in another", nd->item[1]->atom);
}
/* A name a lesson declares or binds: one symbol the theory does not mention. */
static const char *lesson_name(const char *file, const node *nd, const char *role) {
  if (!nd->atom) refuse(file, nd->line, role, "a list is not a name");
  if (tr_number_token(nd->atom)) refuse(file, nd->line, role, "a number is not a name");
  /* one symbol, as (symbol $x) asks for it (tr_symbol_token): not the list symbol, not (), not a symbol of
   * the engine (w11 round 5), not an unknown or an index */
  if (!tr_symbol_token(nd->atom)) refuse(file, nd->line, role, nd->atom);
  if (in_names(&theory_symbols, nd->atom)) refuse(file, nd->line, "the theory uses this symbol", nd->atom);
  return nd->atom;
}
static void lesson_bound(const char *file, const node *nd, const node *at) {
  const char *a = lesson_name(file, at, "a bound name");
  if (in_names(&declared, a)) refuse(file, nd->line, "a name is declared and bound", a);
}
/* The names a term or proof of a lesson binds: at a position of (binding-form HEAD N ...) one name, never a list
 * (a rule that binds the element binds all of it, so a list there would be bound as if it were a name); at a
 * position of (binding-list HEAD N ...) a list of names. */
static void lesson_bindings(const char *file, const node *nd) {
  if (nd->atom) return;
  if (nd->n > 0 && nd->item[0]->atom) {
    const char *head = nd->item[0]->atom;
    for (size_t k = 0; k < nbinding; k++)
      if (strcmp(binding[k].head, head) == 0)
        for (int i = 0; i < binding[k].n; i++)
          if ((size_t)binding[k].pos[i] < nd->n) lesson_bound(file, nd, nd->item[binding[k].pos[i]]);
    for (size_t k = 0; k < nbinding_lists; k++)
      if (strcmp(binding_lists[k].head, head) == 0)
        for (int i = 0; i < binding_lists[k].n; i++)
          if ((size_t)binding_lists[k].pos[i] < nd->n) {
            const node *at = nd->item[binding_lists[k].pos[i]];
            if (at->atom) refuse(file, nd->line, "a list of bound names", "one name is not a list");
            for (size_t j = 0; j < at->n; j++) lesson_bound(file, nd, at->item[j]);
          }
  }
  for (size_t i = 0; i < nd->n; i++) lesson_bindings(file, nd->item[i]);
}
static void add_row(const char *file, const node *nd) {
  char *text = node_text(nd), *err = NULL;
  uint32_t nlocals = 0;
  tr_term t = tc_read_tuple(C, binder, text, &nlocals, &err);
  free(text);
  if (t == TR_NONE) die(file, nd->line, err ? err : "the engine reads no term here", NULL);
  rows = grow(rows, (nrows + 1) * sizeof *rows);
  row_unknowns = grow(row_unknowns, (nrows + 1) * sizeof *row_unknowns);
  rows[nrows] = t;
  row_unknowns[nrows++] = nlocals;
}
static void lesson_unknowns(const char *file, const node *nd) {
  if (nd->atom) { if (nd->atom[0] == '$') refuse(file, nd->line, "a lesson has no unknown", nd->atom); return; }
  for (size_t i = 0; i < nd->n; i++) lesson_unknowns(file, nd->item[i]);
}
static void read_lesson_row(const char *file, node *nd) {
  if (nd->atom || nd->n == 0 || !nd->item[0]->atom || !in_names(&lesson_rows, nd->item[0]->atom))
    refuse(file, nd->line, "a lesson has no row of this kind",
           !nd->atom && nd->n && nd->item[0]->atom ? nd->item[0]->atom : nd->atom ? nd->atom : "()");
  for (size_t k = 0; k < nrow_lengths; k++)
    if (strcmp(row_lengths[k].head, nd->item[0]->atom) == 0 && (size_t)row_lengths[k].pos[0] != nd->n)
      refuse(file, nd->line, "a row of this kind has another number of elements", nd->item[0]->atom);
  if (!in_names(&own_unknowns, nd->item[0]->atom)) lesson_unknowns(file, nd);
  for (size_t k = 0; k < ndeclares; k++)
    if (strcmp(declares[k].head, nd->item[0]->atom) == 0)
      for (int i = 0; i < declares[k].n; i++) {
        if ((size_t)declares[k].pos[i] >= nd->n) refuse(file, nd->line, "the row declares no name", NULL);
        const char *a = lesson_name(file, nd->item[declares[k].pos[i]], "a declared name");
        if (in_names(&declared, a)) refuse(file, nd->line, "declared twice", a);
        add_name(&declared, a);
      }
  PUSH(lesson_nodes, nlesson_nodes, nd);
  lesson_files = grow(lesson_files, nlesson_nodes * sizeof *lesson_files);
  lesson_files[nlesson_nodes - 1] = file;
}

/* ---- a theory's judgments: the rules it gives and the rules it lists agree ---- */
typedef struct { const char *name, *family, *file; int line; bool listed; } ctor_row;
typedef struct { const char *family, *file; const node *names; int line; } family_row;
static ctor_row *ctor_rows;
static family_row *family_rows;
static size_t nctor_rows, nfamily_rows;
static void theory_judgments(const char *file, const node *nd) {
  if (is_list(nd, "constructor") && nd->n >= 3 && nd->item[1]->atom && nd->item[2]->atom)
    PUSH(ctor_rows, nctor_rows, ((ctor_row){nd->item[1]->atom, nd->item[2]->atom, file, nd->line, false}));
  else if (is_list(nd, "family") && nd->n == 3 && nd->item[1]->atom)
    PUSH(family_rows, nfamily_rows, ((family_row){nd->item[1]->atom, file, nd->item[2], nd->line}));
}
static void check_judgments(void) {
  for (size_t f = 0; f < nfamily_rows; f++) {
    const family_row *fr = &family_rows[f];
    for (size_t g = 0; g < f; g++)
      if (strcmp(family_rows[g].family, fr->family) == 0) refuse(fr->file, fr->line, "a judgment's rules are listed twice", fr->family);
    const node *at = fr->names;
    for (; is_list(at, "more") && at->n == 3 && at->item[1]->atom; at = at->item[2]) {
      size_t hit = nctor_rows;
      for (size_t c = 0; c < nctor_rows; c++)
        if (strcmp(ctor_rows[c].name, at->item[1]->atom) == 0 && strcmp(ctor_rows[c].family, fr->family) == 0) hit = c;
      if (hit == nctor_rows) refuse(fr->file, fr->line, "a rule is listed and not given", at->item[1]->atom);
      if (ctor_rows[hit].listed) refuse(fr->file, fr->line, "a rule is listed twice", at->item[1]->atom);
      ctor_rows[hit].listed = true;
    }
    if (!(at->atom && strcmp(at->atom, "end") == 0)) refuse(fr->file, fr->line, "a list of rules ends with end", fr->family);
  }
  for (size_t c = 0; c < nctor_rows; c++) {
    if (!ctor_rows[c].listed) refuse(ctor_rows[c].file, ctor_rows[c].line, "a rule is given and not listed in its judgment", ctor_rows[c].name);
    for (size_t d = 0; d < c; d++)
      if (strcmp(ctor_rows[d].name, ctor_rows[c].name) == 0) refuse(ctor_rows[c].file, ctor_rows[c].line, "two rules have this name", ctor_rows[c].name);
  }
}

static void read_file(const char *path, int fileno_, bool lesson) {
  FILE *f = fopen(path, "rb");
  if (!f) die(path, 0, "cannot open", NULL);
  size_t cap = 1 << 16, len = 0;
  char *text = grow(NULL, cap);
  for (size_t got; (got = fread(text + len, 1, cap - len - 1, f)) > 0;) {
    len += got;
    if (len + 1 >= cap) text = grow(text, cap *= 2);
  }
  fclose(f);
  text[len] = 0;
  reader r = {path, text, 1};
  binder = NULL;
  for (;;) {
    skip(&r);
    if (!*r.p) break;
    node *nd = read_node(&r);
    if (lesson) { read_lesson_row(path, nd); continue; }
    if (!nd->atom && nd->n > 0 && nd->item[0]->atom && in_names(&lesson_rows, nd->item[0]->atom)) {
      /* a row of a kind a lesson may have, given in a theory file: the names it declares are declared, once (a
       * theorem has one proof: the rules read a node's proof as the one proof of its theorem), and the names it
       * binds are not symbols of the theory */
      for (size_t k = 0; k < ndeclares; k++)
        if (strcmp(declares[k].head, nd->item[0]->atom) == 0)
          for (int i = 0; i < declares[k].n; i++)
            if ((size_t)declares[k].pos[i] < nd->n && nd->item[declares[k].pos[i]]->atom) {
              const char *a = nd->item[declares[k].pos[i]]->atom;
              if (in_names(&declared, a)) refuse(path, nd->line, "declared twice", a);
              add_name(&declared, a);
            }
    } else theory_mentions(nd);
    theory_judgments(path, nd);
    if (is_list(nd, "lesson-row") && nd->n >= 2 && nd->item[1]->atom) {
      add_name(&lesson_rows, nd->item[1]->atom);
      if (nd->n == 3) theory_form(path, nd, &row_lengths, &nrow_lengths);
    }
    else if (is_list(nd, "own-unknowns") && nd->n == 2 && nd->item[1]->atom) add_name(&own_unknowns, nd->item[1]->atom);
    else if (is_list(nd, "declares")) theory_form(path, nd, &declares, &ndeclares);
    else if (is_list(nd, "binding-form")) {
      binding_disagree(path, nd, binding_lists, nbinding_lists);
      theory_form(path, nd, &binding, &nbinding);
    } else if (is_list(nd, "binding-list")) {
      binding_disagree(path, nd, binding, nbinding);
      theory_form(path, nd, &binding_lists, &nbinding_lists);
    }
    if (is_list(nd, "rule")) load_rule(path, fileno_, nd);
    else if (is_list(nd, "native-binder") && nd->n == 2 && nd->item[1]->atom) binder = nd->item[1]->atom;
    else if (is_list(nd, "store") && nd->n == 2 && nd->item[1]->atom) {
      if (strcmp(nd->item[1]->atom, "set") != 0) die(path, nd->line, "this runner has the set store only", NULL);
      store_set = true;
    } else if (is_list(nd, "step") || is_list(nd, "observe")) {
      /* the step and what is observed are this runner's own: one firing at a time, to the final store */
    } else if (is_list(nd, "ask") || is_list(nd, "matches") || is_list(nd, "backend") || is_list(nd, "schedule") ||
               is_list(nd, "budget") || is_list(nd, "region") || is_list(nd, "halt") || is_list(nd, "tcalc") ||
               is_list(nd, "put"))
      die(path, nd->line, "a declaration this runner does not read", nd->item[0]->atom);
    else add_row(path, nd);
  }
}

/* ---- the run ---- */
/* A row as a value: the label as the state knows it, its unknowns numbered in the order they come. */
#define MAX_LOCALS 64
typedef struct { tr_term from[MAX_LOCALS]; uint32_t n; } numbering;
static tr_term numbered(tr_term t, numbering *nb) {
  if (tr_term_is_rigid(C, t)) return t;   /* terms share their parts: one without unknowns is not walked */
  switch (tr_term_kind(C, t)) {
  case TR_VAR:
  case TR_LOCAL:
    for (uint32_t i = 0; i < nb->n; i++) if (nb->from[i] == t) return tr_local(C, i);
    if (nb->n == MAX_LOCALS) { fprintf(stderr, "a row has too many unknowns\n"); exit(3); }
    nb->from[nb->n] = t;
    return tr_local(C, nb->n++);
  case TR_LAM: return tr_lam(C, numbered(tr_term_arg(C, t, 0), nb));
  case TR_APP: {
    uint32_t n = tr_term_arity(C, t);
    if (n == 0) return t;
    tr_term stack[16], *arg = n <= 16 ? stack : malloc(n * sizeof *arg);
    for (uint32_t i = 0; i < n; i++) arg[i] = numbered(tr_term_arg(C, t, i), nb);
    tr_term out = tr_app(C, tr_term_symbol(C, t), arg);
    if (arg != stack) free(arg);
    return out;
  }
  default: return t;
  }
}
static tr_term as_row(const tr_state *s, tr_term label, uint32_t *unknowns) {
  numbering nb = {.n = 0};
  tr_term t = numbered(tr_resolve(s, label), &nb);
  if (unknowns) *unknowns = nb.n;
  return t;
}
/* pattern with each unknown of the rule replaced by its value */
static tr_term at_values(tr_term t, const tr_term *value, uint32_t nvalues) {
  switch (tr_term_kind(C, t)) {
  case TR_LOCAL: return tr_term_index(C, t) < nvalues && value[tr_term_index(C, t)] != TR_NONE ? value[tr_term_index(C, t)] : t;
  case TR_LAM: return tr_lam(C, at_values(tr_term_arg(C, t, 0), value, nvalues));
  case TR_APP: {
    uint32_t n = tr_term_arity(C, t);
    if (n == 0) return t;
    tr_term stack[16], *arg = n <= 16 ? stack : malloc(n * sizeof *arg);
    for (uint32_t i = 0; i < n; i++) arg[i] = at_values(tr_term_arg(C, t, i), value, nvalues);
    tr_term out = tr_app(C, tr_term_symbol(C, t), arg);
    if (arg != stack) free(arg);
    return out;
  }
  default: return t;
  }
}
/* Firings that (still P) refused: the rows they read do not change, so they stay refused. */
static uint64_t *refused_set;
static size_t refused_cap, refused_n;
static uint64_t match_key(const tc_match *m, size_t rule) {
  uint64_t h = 1469598103934665603ull ^ (uint64_t)rule;
  for (size_t i = 0; i < m->nreads; i++) { h ^= (uint64_t)m->read_ids[i] + 0x9e3779b97f4a7c15ull; h *= 1099511628211ull; }
  return h ? h : 1;
}
static bool refused_before(uint64_t key, bool add) {
  if (refused_n * 2 >= refused_cap) {
    size_t cap = refused_cap ? refused_cap * 2 : 1024;
    uint64_t *old = refused_set;
    refused_set = calloc(cap, sizeof *refused_set);
    for (size_t i = 0; i < refused_cap; i++)
      if (old[i]) { size_t j = old[i] & (cap - 1); while (refused_set[j]) j = (j + 1) & (cap - 1); refused_set[j] = old[i]; }
    free(old);
    refused_cap = cap;
  }
  size_t j = key & (refused_cap - 1);
  while (refused_set[j]) { if (refused_set[j] == key) return true; j = (j + 1) & (refused_cap - 1); }
  if (add) { refused_set[j] = key; refused_n++; }
  return false;
}
static uint8_t *present;   /* by row (as_row): is it in the store */
static size_t present_cap;
static void mark_present(const tr_state *s) {
  size_t need = tr_ctx_terms(C) + 2;
  if (need > present_cap) present = grow(present, present_cap = need * 2);
  memset(present, 0, present_cap);
  tr_term l;
  for (tr_occ o = tr_next_present(s, 0, &l); o; o = tr_next_present(s, o, &l)) {
    l = as_row(s, l, NULL);   /* as the store now knows it */
    if (l < present_cap) present[l] = 1;
  }
}
/* An unknown of the store that t still has, or TR_NONE. */
static tr_term unknown_in(tr_term t) {
  if (tr_term_is_rigid(C, t)) return TR_NONE;
  switch (tr_term_kind(C, t)) {
  case TR_VAR: return t;
  case TR_LAM: return unknown_in(tr_term_arg(C, t, 0));
  case TR_APP:
    for (uint32_t i = 0; i < tr_term_arity(C, t); i++) {
      tr_term u = unknown_in(tr_term_arg(C, t, i));
      if (u != TR_NONE) return u;
    }
    return TR_NONE;
  default: return TR_NONE;
  }
}
static bool is_present(tr_term l) { return l < present_cap && present[l]; }
static void set_present(tr_term l) {
  if (l >= present_cap) {
    size_t cap = (size_t)l * 2 + 2;
    present = grow(present, cap);
    memset(present + present_cap, 0, cap - present_cap);
    present_cap = cap;
  }
  present[l] = 1;
}
/* The reserved names, published as facts (reserved S) before the run: each symbol a theory file mentions
 * and each name a lesson or a theory row declares, that is one symbol (tr_symbol_token: no other name can
 * be what (symbol $x) asks for). (name $x) asks that (reserved $x) be absent (tc_read_rule). */
static void publish_reserved(void) {
  const names *sets[2] = {&theory_symbols, &declared};
  for (int k = 0; k < 2; k++)
    for (size_t i = 0; i < sets[k]->n; i++) {
      if (!tr_symbol_token(sets[k]->s[i])) continue;
      tr_term fact[2] = {tr_const(C, "reserved"), tr_const(C, sets[k]->s[i])};
      rows = grow(rows, (nrows + 1) * sizeof *rows);
      row_unknowns = grow(row_unknowns, (nrows + 1) * sizeof *row_unknowns);
      rows[nrows] = tr_app(C, tr_symbol(C, LIST_SYMBOL, 2), fact);
      row_unknowns[nrows++] = 0;
    }
}

static void drop(tr_state *s, tr_occ id, tr_term label) {
  tr_use u = {label, id};
  tr_firing f = {.takes = &u, .ntakes = 1};
  if (tr_fire(s, &f, NULL) != TR_ADMITTED) { fprintf(stderr, "a duplicate row could not be removed\n"); exit(3); }
}

int main(int argc, char **argv) {
  bool trace = false, check_only = false, emit_lesson = false, by_rule = false;
  const char *until = NULL, *only = NULL;
  int first = 1;
  tr_backend backend = TR_BACKEND_C;
  for (; first < argc && argv[first][0] == '-' && strcmp(argv[first], "--lesson") != 0; first++) {
    if (strcmp(argv[first], "--trace") == 0) trace = true;
    else if (strcmp(argv[first], "--check") == 0) check_only = true;
    else if (strcmp(argv[first], "--emit-lesson") == 0) emit_lesson = true;
    else if (strcmp(argv[first], "--by-rule") == 0) by_rule = true;
    else if (strcmp(argv[first], "--until") == 0 && first + 1 < argc) until = argv[++first];
    else if (strcmp(argv[first], "--only") == 0 && first + 1 < argc) only = argv[++first];
    else if (strcmp(argv[first], "--backend") == 0 && first + 1 < argc) {
      const char *b = argv[++first];
      backend = strcmp(b, "c") == 0 ? TR_BACKEND_C : strcmp(b, "x86") == 0 ? TR_BACKEND_X86
              : strcmp(b, "checked") == 0 ? TR_BACKEND_CHECKED : strcmp(b, "vericore") == 0 ? TR_BACKEND_VERICORE
              : (tr_backend)-1;
      if ((int)backend < 0) { fprintf(stderr, "no backend %s\n", b); return 2; }
    } else { fprintf(stderr, "no option %s\n", argv[first]); return 2; }
  }
  if (first >= argc) {
    fprintf(stderr, "usage: lessons_ref [--trace] [--backend c|x86|checked|vericore] [--check|--emit-lesson] [--until RULE] "
                    "[--by-rule] [--only HEAD] THEORY... [--lesson LESSON...]\n");
    return 2;
  }
  C = tr_ctx_new();
  bool lesson = false;
  for (int i = first; i < argc; i++) {   /* the theory first: a lesson is checked against all of it */
    if (strcmp(argv[i], "--lesson") == 0) { lesson = true; continue; }
    if (!lesson) read_file(argv[i], i, false);
  }
  lesson = false;
  for (int i = first; i < argc; i++) {
    if (strcmp(argv[i], "--lesson") == 0) { lesson = true; continue; }
    if (lesson) read_file(argv[i], i, true);
  }
  for (size_t i = 0; i < nlesson_nodes; i++) {
    lesson_bindings(lesson_files[i], lesson_nodes[i]);
    binder = NULL;
    add_row(lesson_files[i], lesson_nodes[i]);
  }
  check_judgments();
  if (emit_lesson) {
    for (size_t i = 0; i < nlesson_nodes; i++) {
      char *text = node_text(lesson_nodes[i]);
      printf("(put %s)\n", text);
      free(text);
    }
    return fflush(stdout) == 0 && !ferror(stdout) ? 0 : 2;
  }
  if (check_only) { printf("(lesson accepted)\n"); return 0; }
  if (!store_set) { fprintf(stderr, "no file declares (store set), the one store this runner has\n"); return 2; }
  publish_reserved();

  tr_state *S = tr_state_new(C);
  for (size_t i = 0; i < nrows; i++) {
    bool seen = false;
    for (size_t j = 0; j < i && !seen; j++) seen = rows[j] == rows[i] && row_unknowns[j] == row_unknowns[i];
    if (seen) continue;
    tr_make m = {rows[i], 0, row_unknowns[i]};
    tr_firing f = {.makes = &m, .nmakes = 1};
    if (tr_fire(S, &f, NULL) != TR_ADMITTED) { fprintf(stderr, "the engine refuses row %zu\n", i + 1); return 3; }
  }
  tr_state_set_backend(S, backend);
  uint64_t by_route[8] = {0};   /* firings by what decided them */
  tc_program prog = {rules, nrules};
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  uint64_t firings = 0, limit = 200000;
  bool finished = false, stopped = false;
  double fire_ms = 0;   /* inside the engine's decision and commit of the firings tried on the live store */
  uint64_t kept_out = 0;     /* firings not fired: the rule would have left an unknown in a row */
  uint64_t kept_general = 0; /* firings not fired: (still P) */
  uint64_t no_general = 0;   /* firings not fired: (general), the engine found no most general solution */
  while (!finished && !stopped && firings < limit) {
    /* the matches the engine admits now; each is then decided again, by the engine, in the store as it is when
     * its turn comes, so a firing that an earlier one of this pass has made pointless or impossible is not fired */
    tc_match_list ms = {0};
    tc_find_matches(S, &prog, &ms);
    mark_present(S);
    uint64_t before = firings;
    uint32_t vars0 = tr_vars(S);
    for (size_t i = 0; i < ms.count && firings < limit && !stopped; i++) {
      const tc_match *m = &ms.items[i];
      const tc_rule *r = &rules[m->rule_idx];
      const rule_info *ri = &info[m->rule_idx];
      bool changes = ri->takes_rows;
      tr_term l;
      for (size_t k = 0; k < m->nmakes && !changes; k++)
        changes = tr_present(m->next, m->made_ids[k], &l) && !is_present(as_row(m->next, l, NULL));
      if (!changes) continue;
      /* only an (open) or (freeze) rule may leave an unknown in a row */
      if (!ri->open && !ri->freeze && tr_vars(m->next) != vars0) {
        if (getenv("LESSONS_WHY")) fprintf(stderr, "kept out for an unknown: %s (%u -> %u)\n", ri->name, vars0, tr_vars(m->next));
        kept_out++;
        continue;
      }
      tr_use *uses = grow(NULL, (r->ntakes + r->nreads + 1) * sizeof *uses);
      tr_make *mk = grow(NULL, (r->nmakes + 1) * sizeof *mk);
      tr_occ *made = grow(NULL, (r->nmakes + 1) * sizeof *made);
      for (size_t k = 0; k < r->ntakes; k++) uses[k] = (tr_use){r->takes[k].pattern, m->take_ids[k]};
      for (size_t k = 0; k < r->nreads; k++) uses[r->ntakes + k] = (tr_use){r->reads[k].pattern, m->read_ids[k]};
      for (size_t k = 0; k < r->nmakes; k++) mk[k] = (tr_make){r->makes[k].label, 0, 0};
      tr_firing f = {.locals = r->locals, .fresh = r->fresh, .takes = uses, .ntakes = r->ntakes, .reads = uses + r->ntakes,
                     .nreads = r->nreads, .makes = mk, .nmakes = r->nmakes, .tells = r->tells, .ntells = r->ntells,
                     .guards = r->guards, .nguards = r->nguards};
      tr_firing_ext ext = {.guards = r->guard_exts, .general = ri->general};
      tr_result res = {.made = made};
      bool held = true;
      uint64_t key = ri->still != TR_NONE ? match_key(m, m->rule_idx) : 0;
      if (key && refused_before(key, false)) held = false;
      else if (key) {   /* (still P): tried on a copy first */
        tr_state *copy = tr_state_clone(S);
        tr_term *value = calloc(r->locals + 1, sizeof *value);
        tr_occ *made2 = calloc(r->nmakes + 1, sizeof *made2);
        tr_result res2 = {.made = made2, .locals = value};
        tr_term was = TR_NONE;
        tr_verdict cv = tr_fire_ext(copy, &f, &ext, &res2);
        held = cv == TR_ADMITTED;
        /* the copy's verdict, when the engine found no most general solution, is counted as that */
        bool no_mgu = ri->general && cv == TR_NO_VERDICT;
        if (held)
          held = tr_present(S, m->read_ids[ri->still_read], &was) &&
                 as_row(copy, at_values(ri->still, value, r->locals), NULL) == as_row(S, was, NULL);
        free(value); free(made2);
        tr_state_free(copy);
        if (no_mgu) {
          no_general++;
          if (getenv("LESSONS_WHY")) fprintf(stderr, "no most general solution: %s\n", ri->name);
        } else if (!held) kept_general++;
        if (!held) refused_before(key, true);
      }
      struct timespec f0, f1;
      clock_gettime(CLOCK_MONOTONIC, &f0);
      tr_verdict v = held ? tr_fire_ext(S, &f, &ext, &res) : TR_REFUSED;
      if (ri->general && v == TR_NO_VERDICT) {
        no_general++;
        if (getenv("LESSONS_WHY")) fprintf(stderr, "no most general solution: %s\n", ri->name);
      }
      clock_gettime(CLOCK_MONOTONIC, &f1);
      fire_ms += (double)(f1.tv_sec - f0.tv_sec) * 1e3 + (double)(f1.tv_nsec - f0.tv_nsec) / 1e6;
      if (v == TR_ADMITTED) {
        by_route[res.decision_route < 8 ? res.decision_route : 0]++;
        bool added = ri->takes_rows;
        for (size_t k = 0; k < r->nmakes; k++) {
          if (!tr_present(S, made[k], &l)) continue;
          if (ri->freeze)
            for (tr_term u; (u = unknown_in(tr_resolve(S, l))) != TR_NONE;) {
              tr_eq name = {u, tr_fresh(C, 0)};   /* this unknown is from now on a name of its own */
              tr_firing g = {.fresh = 1, .tells = &name, .ntells = 1};
              if (tr_fire(S, &g, NULL) != TR_ADMITTED) { fprintf(stderr, "an unknown could not be named\n"); return 3; }
            }
          uint32_t own = 0;
          tr_term row = as_row(S, l, &own);
          if (is_present(row)) { drop(S, made[k], l); continue; }   /* a made row already present adds nothing */
          if (own > 0) {   /* (open): the row keeps its unknowns as its own */
            drop(S, made[k], l);
            tr_make keep = {row, 0, own};
            tr_firing g = {.makes = &keep, .nmakes = 1};
            if (tr_fire(S, &g, NULL) != TR_ADMITTED) { fprintf(stderr, "a row with unknowns could not be kept\n"); return 3; }
          }
          set_present(row);
          added = true;
        }
        if (ri->takes_rows) mark_present(S);
        if (added) {
          info[ri->first].fired++;
          firings++;
          if (trace) fprintf(stderr, "%s\n", ri->name);
          if (getenv("LESSONS_PROGRESS") && firings % 1000 == 0)
            fprintf(stderr, "firings %llu, rows %zu\n", (unsigned long long)firings, tr_present_count(S));
          if (until && strcmp(ri->name, until) == 0) stopped = true;
        }
      }
      free(uses); free(mk); free(made);
    }
    tc_match_list_free(&ms);
    if (firings == before) finished = true;
  }
  clock_gettime(CLOCK_MONOTONIC, &t1);

  tr_term l;
  size_t atoms = 0;
  for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) {
    atoms++;
    l = as_row(S, l, NULL);
    if (only && !(tr_term_kind(C, l) == TR_APP && tr_term_arity(C, l) > 0 &&
                  tr_term_kind(C, tr_term_arg(C, l, 0)) == TR_APP && tr_term_arity(C, tr_term_arg(C, l, 0)) == 0 &&
                  strcmp(tr_symbol_name(C, tr_term_symbol(C, tr_term_arg(C, l, 0))), only) == 0)) continue;
    print_term(stdout, l);
    fputc('\n', stdout);
  }
  for (size_t r = 0; by_rule && r < nrules; r++)
    if (info[r].fired) printf("(rule-fired %s %llu)\n", info[r].name, (unsigned long long)info[r].fired);
  for (int i = first; i < argc; i++) {   /* firings by the file each rule is written in */
    if (strcmp(argv[i], "--lesson") == 0) continue;
    uint64_t n = 0;
    for (size_t r = 0; r < nrules; r++) if (info[r].file == i) n += info[r].fired;
    const char *base = strrchr(argv[i], '/');
    printf("(fired %s %llu)\n", base ? base + 1 : argv[i], (unsigned long long)n);
  }
  if (kept_out) printf("(not-fired-for-an-unknown %llu)\n", (unsigned long long)kept_out);
  if (kept_general) printf("(not-fired-to-stay-general %llu)\n", (unsigned long long)kept_general);
  if (no_general) printf("(not-fired-without-a-most-general-solution %llu)\n", (unsigned long long)no_general);
  printf("(decided (c %llu) (x86 %llu) (both %llu) (x86-alone %llu))\n",
         (unsigned long long)(by_route[TR_DECISION_HOST] + by_route[TR_DECISION_HOST_RESUME]),
         (unsigned long long)by_route[TR_DECISION_X86], (unsigned long long)by_route[TR_DECISION_CHECKED],
         (unsigned long long)by_route[TR_DECISION_VERICORE]);
  printf("(explored (firings %llu) (rows %zu) (milliseconds %.1f) (milliseconds-firing %.3f) (finished %s))\n",
         (unsigned long long)firings, atoms,
         (double)(t1.tv_sec - t0.tv_sec) * 1e3 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6, fire_ms,
         finished || stopped ? "true" : "false");
  return finished || stopped ? 0 : 1;
}
