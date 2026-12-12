/* A compact proof is a sequence of typed recipe calls and native instructions.
   The same checked calls can instead emit their ordered primitive witnesses. */

#include <stdlib.h>
#include <string.h>
#include "proof-stream.h"
#include "proof-file.h"
#include "snapshot.h"

enum { RECIPE_FIRST = 8, MAX_STEPS = 9, MAX_ARGS = 5 * MAX_STEPS };

typedef struct {
  uint8_t op;
  int8_t refs[4];
} Step;

typedef struct {
  uint8_t inputs, scalars, output_count, step_count;
  uint8_t outputs[MAX_STEPS], scalar_fields[2 * MAX_STEPS];
  Step steps[MAX_STEPS];
} Recipe;

#include "recipe_image.h"

#ifdef RECIPE_PAPER
#include "paper_check.h"
#endif

static const uint8_t sizes[] = {0, 1, 5, 3, 3, 2, 5, 5};

static inline bool read_number(FILE *input, uint64_t *value) {
  uint64_t found = 0;
  for (unsigned shift = 0; shift < 70; shift += 7) {
    int b = getc_unlocked(input);
    if (b == EOF || (shift == 63 && b > 1)) return false;
    found |= (uint64_t)(b & 127) << shift;
    if (!(b & 128)) {
      *value = found;
      return true;
    }
  }
  return false;
}

static bool primitive(unsigned op, const uint64_t *a) {
  switch (op) {
    case PROOF_OPAQUE: {
      Symbol s = new_node_opaque();
      return s && s == a[0];
    }
    case PROOF_DEFINE: {
      Symbol s = new_node_def(a[1], a[2], a[3], a[4]);
      return s && s == a[0];
    }
    case PROOF_PROJ1: return rule_proj1(a[0], a[1], a[2]);
    case PROOF_PROJ2: return rule_proj2(a[0], a[1], a[2]);
    case PROOF_REFL: return rule_refl(a[0], a[1]);
    case PROOF_SUB1: return rule_substitute1(a[0], a[1], a[2], a[3], a[4]);
    case PROOF_SUB2: return rule_substitute2(a[0], a[1], a[2], a[3], a[4]);
    default: return false;
  }
}

static bool expand(FILE *output, const Recipe *recipe, const uint64_t *a,
                   Theorem scratch, const ThmBody *inputs) {
  Theorem dest[MAX_STEPS];
  for (size_t j = 0; j < recipe->step_count; ++j) dest[j] = scratch + j;
  const uint64_t *targets = a + recipe->inputs + recipe->scalars;
  for (size_t j = 0; j < recipe->output_count; ++j) dest[recipe->outputs[j]] = targets[j];

  Symbol fields[2 + 4 * MAX_ARGS];
  size_t count = 0;
  fields[count++] = X;
  fields[count++] = Y;
  for (size_t j = 0; j < recipe->inputs; ++j) {
    fields[count++] = inputs[j].out;
    fields[count++] = inputs[j].f;
    fields[count++] = inputs[j].x;
    fields[count++] = inputs[j].y;
  }
  for (size_t j = 0; j < recipe->scalars; ++j) fields[count++] = a[recipe->inputs + j];

  size_t scalar = 0;
  for (size_t j = 0; j < recipe->step_count; ++j) {
    Step step = recipe->steps[j];
    size_t width = sizes[step.op];
    uint64_t words[5];
    if (step.op == PROOF_SUB1 || step.op == PROOF_SUB2) {
      for (size_t k = 0; k < width - 1; ++k) {
        int ref = step.refs[k];
        words[k] = ref < 0 ? a[-1-ref] : dest[ref];
      }
    } else {
      for (size_t k = 0; k < width - 1; ++k) words[k] = fields[recipe->scalar_fields[scalar++]];
    }
    words[width - 1] = dest[j];
    if (!proof_stream_write(output, step.op, words, width)) return false;
  }
  return true;
}

static bool read_recipe_header(FILE *input, Theorem *visible) {
  char tag[8];
  uint64_t length;
  if (fread(tag, 1, sizeof(tag), input) != sizeof(tag) || memcmp(tag, "MiRECIP1", sizeof(tag)))
    return false;
  if (!read_number(input, visible) || *visible < get_thm_used_space() ||
      *visible > UINT64_MAX - MAX_STEPS || !read_number(input, &length) ||
      length != sizeof(proof_dictionary)) return false;
  unsigned char dictionary[sizeof(proof_dictionary)];
  return fread(dictionary, 1, length, input) == length &&
         !memcmp(dictionary, proof_dictionary, length);
}

static bool replay(FILE *input, FILE *output, ThmBody *last) {
  Theorem visible;
  if (!read_recipe_header(input, &visible)) return false;
  bool established = false;
#ifdef RECIPE_PAPER
  start_paper(sizeof(recipes) / sizeof(*recipes));
#endif
  for (;;) {
    int op = getc_unlocked(input);
    if (op == PROOF_END) {
      if (!established || getc_unlocked(input) != EOF || ferror(input)) return false;
      return !output || proof_stream_write(output, PROOF_END, NULL, 0);
    }
    if (op < PROOF_OPAQUE) return false;
    uint64_t args[MAX_ARGS];
    if (op < RECIPE_FIRST) {
      size_t count = sizes[op];
      for (size_t j = 0; j < count; ++j)
        if (!read_number(input, &args[j])) return false;
      if (op != PROOF_OPAQUE && args[count - 1] >= visible) return false;
      if (op == PROOF_SUB1 || op == PROOF_SUB2)
        for (size_t j = 0; j < count - 1; ++j)
          if (args[j] >= visible) return false;
      if (!primitive(op, args)) return false;
      if (op != PROOF_OPAQUE) {
        *last = *get_thm(args[count - 1]);
        established = true;
      }
      if (output && !proof_stream_write(output, op, args, count)) return false;
      continue;
    }
    unsigned index = op - RECIPE_FIRST;
    if (index >= sizeof(recipes) / sizeof(*recipes)) return false;
    const Recipe *recipe = &recipes[index];
    size_t count = recipe->inputs + recipe->scalars + recipe->output_count;
    for (size_t j = 0; j < count; ++j) {
      if (!read_number(input, &args[j])) return false;
      bool is_slot = j < recipe->inputs || j >= recipe->inputs + recipe->scalars;
      if (is_slot && args[j] >= visible) return false;
    }
    ThmBody inputs[MAX_ARGS];
    if (output)
      for (size_t j = 0; j < recipe->inputs; ++j) inputs[j] = *get_thm(args[j]);
#ifdef RECIPE_PAPER
    if (!apply_paper(index, args, last)) return false;
#else
    if (!apply_recipe(index, args, last)) return false;
#endif
    if (output && !expand(output, recipe, args, visible, inputs)) return false;
    established = true;
  }
}

int main(int argc, char **argv) {
  if (argc != 3 && argc != 4) {
    fputs("Usage: recipe-check TRUSTED.umd PROOF.mir[.zst] [EXPANDED.ump]\n", stderr);
    return EXIT_FAILURE;
  }
  FILE *challenge = fopen(argv[1], "rb");
  ProofFile proof_file;
  FILE *proof = challenge ? proof_file_open(&proof_file, argv[2], false) : NULL;
  SnapshotRoles roles = {0};
  uint64_t metadata;
  unsigned version;
  bool ok = challenge && proof && snapshot_load_prefix(challenge, &version, &roles, &metadata) &&
    version == 4 && snapshot_skip_metadata(challenge, metadata) &&
    fgetc(challenge) == EOF && !ferror(challenge);
  if (challenge && fclose(challenge) != 0) ok = false;

  bool defined = false;
  if (ok && roles.truth && roles.falsity && roles.challenge) {
    Theorem limit = get_thm_used_space();
    for (Theorem i = 0; i < limit; ++i) {
      const ThmBody *thm = get_thm(i);
      if (thm->out == roles.challenge && thm->f < roles.challenge &&
          thm->x < roles.challenge && thm->y < roles.challenge) defined = true;
    }
  }

  FILE *output = NULL;
  if (ok && argc == 4) {
    output = fopen(argv[3], "wbx");
    ok = output && proof_stream_header(output, true);
  }
  const bool created_output = output != NULL;
  ThmBody last = {0};
  ok = ok && replay(proof, output, &last);
#ifdef RECIPE_PAPER
  mmr_free(&paper);
#endif
  if (output && fclose(output) != 0) ok = false;
  if (proof && !proof_file_close(&proof_file)) ok = false;

  const char *verdict = NULL;
  if (ok && last.out == X && last.f == Y && last.x == X && last.y == Y)
    verdict = "Inconsistency proven!";
  else if (ok && defined && last.f == roles.challenge) {
    if (last.out == roles.truth && last.x == X && last.y == Y) verdict = "challenge proven";
    else if (last.out == roles.falsity) verdict = "challenge disproven";
  }
  if (verdict) {
    puts(verdict);
    return EXIT_SUCCESS;
  }
  if (created_output) remove(argv[3]);
  puts("invalid solution");
  return EXIT_FAILURE;
}
