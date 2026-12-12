/* The trusted part of the checked treatment: what the instance of a rule is.
 *
 * A matcher proposes a firing: a value for each unknown of a rule, and the atoms it would make. Nothing here
 * trusts it. k_fire computes the instance of every pattern of the rule from the proposed values, by the two
 * operations on nameless terms that the clauses of scopes define (lifting the indices at or beyond a cutoff,
 * instantiating one index), and commits the firing only when
 *   - each pattern the rule reads or takes has the selected atom as its instance,
 *   - each term the proof supplies is the instance of the pattern it is told equal to,
 *   - each atom the matcher proposed to make is the instance of the pattern the rule makes.
 * A matcher that is wrong can only fail to get a firing.
 *
 * The instance of an unknown applied to arguments, written k binders ... d binders below its context, is
 *     instantiateFrom 0 arguments (liftBVars k d body)
 * for the unknown's value \x1 .. \xk. body: Mettapedia.Logic.TierZero.ContextualInstantiation proves that this is
 * the occurrence's substitution (occurrence_eq_instantiateFrom) and what the clauses derive
 * (instantiateValue?_iff_clauses). An unknown standing alone is the case k = 0: its value lifted by d.
 *
 * A rule fires below a prefix of n binders with no other rule data: the values are read in the prefix's context
 * (n binders stripped), and each instance is closed again by n binders. An atom is locally closed and ground.
 *
 * What this file calls from the kernel: the term constructors (tr_app, tr_lam, tr_bvar) and readers, the label of
 * an occurrence, and a firing whose patterns are ground (presence of the selected occurrences, and the commit).
 * It calls no unification and no kernel substitution.
 */
#ifndef BINDERS_INSTANCE_H
#define BINDERS_INSTANCE_H

#define K_UNKNOWNS 8
#define K_ARGS 8

typedef struct {
  const char *what;
  uint32_t unknowns;
  tr_term take[2], read[4], tell[4], make[2];
  int ntake, nread, ntell, nmake;
  uint32_t closed_uses;     /* bit j: use j (takes, then reads) is an atom of the empty context */
  uint32_t closed_unknowns; /* bit i: the value of unknown i lives in the empty context */
} law_t;

/* liftBVars cutoff shift */
static tr_term k_lift(tr_term t, uint64_t cutoff, uint64_t shift) {
  if (shift == 0) return t;
  tr_kind kind = tr_term_kind(C, t);
  if (kind == TR_BVAR) return tr_bvar_index(C, t) >= cutoff ? tr_bvar(C, tr_bvar_index(C, t) + shift) : t;
  if (kind == TR_LAM) {
    tr_term body = k_lift(tr_term_arg(C, t, 0), cutoff + 1, shift);
    return body == TR_NONE ? TR_NONE : tr_lam(C, body);
  }
  if (kind != TR_APP || tr_term_arity(C, t) == 0) return t;
  tr_term a[K_ARGS];
  uint32_t n = tr_term_arity(C, t);
  if (n > K_ARGS) return TR_NONE;
  for (uint32_t i = 0; i < n; i++)
    if ((a[i] = k_lift(tr_term_arg(C, t, i), cutoff, shift)) == TR_NONE) return TR_NONE;
  return tr_app(C, tr_term_symbol(C, t), a);
}

/* instantiateBVarAt depth replacement */
static tr_term k_inst(tr_term t, uint64_t depth, tr_term replacement) {
  tr_kind kind = tr_term_kind(C, t);
  if (kind == TR_BVAR) {
    uint64_t i = tr_bvar_index(C, t);
    return i < depth ? t : i == depth ? k_lift(replacement, 0, depth) : tr_bvar(C, i - 1);
  }
  if (kind == TR_LAM) {
    tr_term body = k_inst(tr_term_arg(C, t, 0), depth + 1, replacement);
    return body == TR_NONE ? TR_NONE : tr_lam(C, body);
  }
  if (kind != TR_APP || tr_term_arity(C, t) == 0) return t;
  tr_term a[K_ARGS];
  uint32_t n = tr_term_arity(C, t);
  if (n > K_ARGS) return TR_NONE;
  for (uint32_t i = 0; i < n; i++)
    if ((a[i] = k_inst(tr_term_arg(C, t, i), depth, replacement)) == TR_NONE) return TR_NONE;
  return tr_app(C, tr_term_symbol(C, t), a);
}

static bool k_is_application(tr_term t) {
  return tr_term_kind(C, t) == TR_APP && strcmp(tr_symbol_name(C, tr_term_symbol(C, t)), "@apply") == 0;
}

typedef struct {
  uint32_t unknowns;
  int arity[K_UNKNOWNS];    /* -1: not yet seen */
  tr_term body[K_UNKNOWNS]; /* the value below its own binders */
} k_values;

/* Every occurrence of an unknown in a rule applies it to the same number of arguments. */
static bool k_arities(k_values *v, tr_term p) {
  tr_kind kind = tr_term_kind(C, p);
  uint32_t n = kind == TR_APP || kind == TR_LAM ? tr_term_arity(C, p) : 0, first = 0;
  if (kind == TR_VAR || kind == TR_FRESH) return false;
  if (kind == TR_LOCAL || (k_is_application(p) && n >= 1 && tr_term_kind(C, tr_term_arg(C, p, 0)) == TR_LOCAL)) {
    uint32_t i = tr_term_index(C, kind == TR_LOCAL ? p : tr_term_arg(C, p, 0));
    int k = kind == TR_LOCAL ? 0 : (int)n - 1;
    if (i >= v->unknowns || k > K_ARGS || (v->arity[i] >= 0 && v->arity[i] != k)) return false;
    v->arity[i] = k, first = 1;
  } else if (k_is_application(p)) return false; /* a kernel application of anything but an unknown */
  for (uint32_t i = kind == TR_LOCAL ? 0 : first; i < n; i++)
    if (!k_arities(v, tr_term_arg(C, p, i))) return false;
  return true;
}

/* The instance of pattern p, d binders of the rule below the rule's context. */
static tr_term k_instance(const k_values *v, tr_term p, uint64_t d) {
  tr_kind kind = tr_term_kind(C, p);
  if (kind == TR_LOCAL) return k_lift(v->body[tr_term_index(C, p)], 0, d);
  if (kind == TR_LAM) {
    tr_term body = k_instance(v, tr_term_arg(C, p, 0), d + 1);
    return body == TR_NONE ? TR_NONE : tr_lam(C, body);
  }
  if (kind != TR_APP || tr_term_arity(C, p) == 0) return p;
  tr_term a[K_ARGS + 1];
  uint32_t n = tr_term_arity(C, p);
  if (n > K_ARGS + 1) return TR_NONE;
  if (k_is_application(p)) { /* an unknown applied to n - 1 arguments, the first for its outermost binder */
    uint32_t k = n - 1;
    for (uint32_t i = 0; i < k; i++)
      if ((a[i] = k_instance(v, tr_term_arg(C, p, 1 + i), d)) == TR_NONE) return TR_NONE;
    tr_term r = k_lift(v->body[tr_term_index(C, tr_term_arg(C, p, 0))], k, d);
    for (uint32_t i = 0; i < k && r != TR_NONE; i++) r = k_inst(r, k - 1 - i, a[i]);
    return r;
  }
  if (n > K_ARGS) return TR_NONE;
  for (uint32_t i = 0; i < n; i++)
    if ((a[i] = k_instance(v, tr_term_arg(C, p, i), d)) == TR_NONE) return TR_NONE;
  return tr_app(C, tr_term_symbol(C, p), a);
}

static tr_term k_strip(tr_term t, int n) { /* t below its n outermost binders; TR_NONE when it has fewer */
  for (; n > 0 && t != TR_NONE; n--) t = tr_term_kind(C, t) == TR_LAM ? tr_term_arg(C, t, 0) : TR_NONE;
  return t;
}
static tr_term k_close(tr_term t, int n) {
  for (; n > 0 && t != TR_NONE; n--) t = tr_lam(C, t);
  return t;
}
/* no unknown, no kernel application, and no index beyond the binders above it */
static bool k_closed_ground(tr_term t, uint64_t depth, bool open_allowed) {
  tr_kind kind = tr_term_kind(C, t);
  if (kind == TR_BVAR) return open_allowed || tr_bvar_index(C, t) < depth;
  if (kind == TR_LOCAL || kind == TR_VAR || kind == TR_FRESH || k_is_application(t)) return false;
  if (kind == TR_LAM) return k_closed_ground(tr_term_arg(C, t, 0), depth + 1, open_allowed);
  if (kind != TR_APP) return true;
  for (uint32_t i = 0; i < tr_term_arity(C, t); i++)
    if (!k_closed_ground(tr_term_arg(C, t, i), depth, open_allowed)) return false;
  return true;
}

static const char *k_refusal; /* why the last proposal was refused */
static bool k_open_atoms;     /* a loose index is a variable of an unwritten context (open_terms.c only) */

/* Checks a proposed firing of `law` below `prefix` binders and commits it. `occs`: the selected occurrences
 * (takes, then reads). `told`: the terms the proof supplies, one for each tell. `proposed`: a value for each
 * unknown. `proposed_made`: the atoms the matcher would make, or NULL. Returns the first atom made, or 0. */
static tr_occ k_fire(const law_t *law, int prefix, const tr_occ *occs, const tr_term *told, const tr_term *proposed,
                     const tr_term *proposed_made) {
#define K_REFUSE(why) return (k_refusal = (why), (tr_occ)0)
  k_values v = {.unknowns = law->unknowns};
  int nuse = law->ntake + law->nread;
  if (prefix < 0) K_REFUSE("a negative prefix");
  if (law->unknowns > K_UNKNOWNS || law->ntake < 0 || law->ntake > 2 || law->nread < 0 || law->nread > 4 ||
      law->ntell < 0 || law->ntell > 4 || law->nmake < 0 || law->nmake > 2)
    K_REFUSE("a rule beyond the fixed widths");
  for (uint32_t i = 0; i < law->unknowns; i++) v.arity[i] = -1;
  for (int j = 0; j < nuse; j++)
    if (!k_arities(&v, j < law->ntake ? law->take[j] : law->read[j - law->ntake])) K_REFUSE("ill-formed rule");
  for (int j = 0; j < law->ntell; j++)
    if (!k_arities(&v, law->tell[j])) K_REFUSE("ill-formed rule");
  for (int j = 0; j < law->nmake; j++)
    if (!k_arities(&v, law->make[j])) K_REFUSE("ill-formed rule");
  for (uint32_t i = 0; i < law->unknowns; i++) {
    if (v.arity[i] < 0) K_REFUSE("an unknown the rule does not use");
    /* Every value is a term of its context, whether or not an instance shows it: a value that goes under a
     * binder the rule's instance does not use would otherwise never be looked at. */
    bool empty_context = law->closed_unknowns >> i & 1;
    if (proposed[i] == TR_NONE || !k_closed_ground(proposed[i], 0, !empty_context && k_open_atoms))
      K_REFUSE("a value is not a closed and ground term of its context");
    tr_term value = empty_context ? proposed[i] : k_strip(proposed[i], prefix);
    if ((v.body[i] = k_strip(value, v.arity[i])) == TR_NONE) K_REFUSE("a value is not an abstraction over its scope");
  }
  tr_use uses[6];
  for (int j = 0; j < nuse; j++) {
    tr_term label, instance = k_instance(&v, j < law->ntake ? law->take[j] : law->read[j - law->ntake], 0);
    if (!(law->closed_uses >> j & 1)) instance = k_close(instance, prefix);
    if (!tr_present(S, occs[j], &label) || instance != label) K_REFUSE("a premise is not the selected atom");
    uses[j] = (tr_use){label, occs[j]};
  }
  for (int j = 0; j < law->ntell; j++)
    if (k_instance(&v, law->tell[j], 0) != k_strip(told[j], prefix) || k_strip(told[j], prefix) == TR_NONE)
      K_REFUSE("a supplied term is not the instance");
  tr_make makes[2];
  tr_occ made[2] = {0, 0};
  for (int j = 0; j < law->nmake; j++) {
    tr_term atom = k_close(k_instance(&v, law->make[j], 0), prefix);
    if (atom == TR_NONE || !k_closed_ground(atom, 0, k_open_atoms)) K_REFUSE("the atom made is not closed and ground");
    if (proposed_made && proposed_made[j] != atom) K_REFUSE("the matcher's atom is not the instance");
    makes[j] = (tr_make){atom, 0, 0};
  }
  tr_firing f = {.takes = uses, .ntakes = (size_t)law->ntake, .reads = uses + law->ntake,
                 .nreads = (size_t)law->nread, .makes = makes, .nmakes = (size_t)law->nmake};
  tr_result res = {.made = made};
  if (tr_fire(S, &f, &res) != TR_ADMITTED) K_REFUSE("the kernel refused the ground firing");
  k_refusal = NULL;
  return made[0];
#undef K_REFUSE
}

#endif
