/* Independent C differential driver for Micromath Tier-0 cross-checking.
   Drives four C execution paths in lockstep from one line-based instruction script:
     1. Micromath reference C kernel (ref/kernel.c)
     2. tcalc Tier-0 Micromath runtime (micromath_tcalc.c + tcalc.c)
     3. tcalc arena-compiled substitution checkers (tc_fire_arena_3/4 via mm_sub*_verify)
     4. tcalc schema-compiled flat checker (micromath_tcalc_gen.h)
   Exits non-zero immediately on any divergence in verdict, frontier, or slot state. */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "kernel.h"
#include "micromath_tcalc.h"
#include "tcalc.h"
#include "micromath_tcalc_gen.h"

static uint64_t step_idx = 0;

static uint64_t c_frontier_ref(void) { return get_last_const(); }
static uint64_t c_frontier_tcalc(void) { return tc_next_name() - 1; }
static uint64_t c_frontier_gen(void) { return g_last_name; }

static void check_frontiers(const char *what) {
  uint64_t fr = c_frontier_ref();
  uint64_t ft = c_frontier_tcalc();
  uint64_t fg = c_frontier_gen();
  if (fr != ft || fr != fg) {
    fprintf(stderr, "DIVERGENCE frontier at step %" PRIu64 " (%s): ref=%" PRIu64 " tcalc=%" PRIu64 " gen=%" PRIu64 "\n",
            step_idx, what, fr, ft, fg);
    exit(1);
  }
}

static MmBody check_slot(uint64_t slot, const char *what) {
  const ThmBody *a = get_thm(slot);
  MmBody b = mm_get(slot);
  MmBody c = mm_gen_get(slot);
  if (a->out != b.out || a->f != b.f || a->x != b.x || a->y != b.y ||
      a->out != c.out || a->f != c.f || a->x != c.x || a->y != c.y) {
    fprintf(stderr, "DIVERGENCE slot %" PRIu64 " at step %" PRIu64 " (%s): "
            "ref={%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "} "
            "tcalc={%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "} "
            "gen={%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "}\n",
            slot, step_idx, what,
            a->out, a->f, a->x, a->y,
            b.out, b.f, b.x, b.y,
            c.out, c.f, c.x, c.y);
    exit(1);
  }
  return b;
}

static void reset_all(void) {
  if (!init() || !mm_init() || !mm_gen_init()) {
    fprintf(stderr, "init failed\n");
    exit(1);
  }
  step_idx = 0;
  check_frontiers("RESET");
  printf("RESET %" PRIu64 "\n", c_frontier_ref());
}

static void emit_step_slot(bool ok, uint64_t dest, const char *what) {
  check_frontiers(what);
  MmBody body = check_slot(dest, what);
  printf("STEP %" PRIu64 " %s %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
         step_idx, ok ? "ACC" : "REF", c_frontier_ref(), dest,
         body.out, body.f, body.x, body.y);
  step_idx++;
}

int main(int argc, char **argv) {
  FILE *in = stdin;
  if (argc == 2) {
    in = fopen(argv[1], "r");
    if (!in) {
      perror("fopen");
      return 1;
    }
  } else if (argc > 2) {
    fprintf(stderr, "usage: %s [script_file]\n", argv[0]);
    return 1;
  }

  reset_all();

  char line[4096];
  while (fgets(line, sizeof line, in)) {
    char *p = line;
    while (*p == ' ' || *p == '\t') p++;
    if (*p == '\0' || *p == '\n' || *p == '#') continue;

    char op[64];
    if (sscanf(p, "%63s", op) != 1) continue;

    if (strcmp(op, "RESET") == 0) {
      reset_all();
    } else if (strcmp(op, "OPAQUE") == 0) {
      uint64_t a = new_node_opaque();
      uint64_t b = mm_new_opaque();
      uint64_t c = mm_gen_new_opaque();
      if (a != b || a != c || a == 0) {
        fprintf(stderr, "DIVERGENCE OPAQUE at step %" PRIu64 ": ref=%" PRIu64 " tcalc=%" PRIu64 " gen=%" PRIu64 "\n",
                step_idx, a, b, c);
        return 1;
      }
      check_frontiers("OPAQUE");
      printf("STEP %" PRIu64 " ACC %" PRIu64 " - - - - -\n", step_idx, c_frontier_ref());
      step_idx++;
    } else if (strcmp(op, "DEF") == 0) {
      uint64_t f, x, y, dest;
      if (sscanf(p, "%*s %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &f, &x, &y, &dest) != 4) {
        fprintf(stderr, "bad DEF line: %s", line);
        return 1;
      }
      uint64_t a = new_node_def(f, x, y, dest);
      uint64_t b = mm_new_def(f, x, y, dest);
      uint64_t c = mm_gen_new_def(f, x, y, dest);
      if (a != b || a != c) {
        fprintf(stderr, "DIVERGENCE DEF at step %" PRIu64 ": ref=%" PRIu64 " tcalc=%" PRIu64 " gen=%" PRIu64 "\n",
                step_idx, a, b, c);
        return 1;
      }
      emit_step_slot(a != 0, dest, "DEF");
    } else if (strcmp(op, "PROJ1") == 0) {
      uint64_t x, y, dest;
      if (sscanf(p, "%*s %" SCNu64 " %" SCNu64 " %" SCNu64, &x, &y, &dest) != 3) {
        fprintf(stderr, "bad PROJ1 line: %s", line);
        return 1;
      }
      bool a = rule_proj1(x, y, dest);
      bool b = mm_proj1(x, y, dest);
      bool c = mm_gen_proj1(x, y, dest);
      if (a != b || a != c) {
        fprintf(stderr, "DIVERGENCE PROJ1 at step %" PRIu64 "\n", step_idx);
        return 1;
      }
      emit_step_slot(a, dest, "PROJ1");
    } else if (strcmp(op, "PROJ2") == 0) {
      uint64_t x, y, dest;
      if (sscanf(p, "%*s %" SCNu64 " %" SCNu64 " %" SCNu64, &x, &y, &dest) != 3) {
        fprintf(stderr, "bad PROJ2 line: %s", line);
        return 1;
      }
      bool a = rule_proj2(x, y, dest);
      bool b = mm_proj2(x, y, dest);
      bool c = mm_gen_proj2(x, y, dest);
      if (a != b || a != c) {
        fprintf(stderr, "DIVERGENCE PROJ2 at step %" PRIu64 "\n", step_idx);
        return 1;
      }
      emit_step_slot(a, dest, "PROJ2");
    } else if (strcmp(op, "REFL") == 0) {
      uint64_t s, dest;
      if (sscanf(p, "%*s %" SCNu64 " %" SCNu64, &s, &dest) != 2) {
        fprintf(stderr, "bad REFL line: %s", line);
        return 1;
      }
      bool a = rule_refl(s, dest);
      bool b = mm_refl(s, dest);
      bool c = mm_gen_refl(s, dest);
      if (a != b || a != c) {
        fprintf(stderr, "DIVERGENCE REFL at step %" PRIu64 "\n", step_idx);
        return 1;
      }
      emit_step_slot(a, dest, "REFL");
    } else if (strcmp(op, "SUB1") == 0) {
      uint64_t m, u, v, x, dest;
      if (sscanf(p, "%*s %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &m, &u, &v, &x, &dest) != 5) {
        fprintf(stderr, "bad SUB1 line: %s", line);
        return 1;
      }
      bool arena_ok = false;
      bool a = rule_substitute1(m, u, v, x, dest);
      bool b = mm_sub1_verify(m, u, v, x, dest, &arena_ok);
      bool c = mm_gen_sub1(m, u, v, x, dest);
      if (!arena_ok || a != b || a != c) {
        fprintf(stderr, "DIVERGENCE SUB1 at step %" PRIu64 ": ref=%d tcalc=%d arena_ok=%d gen=%d\n",
                step_idx, a, b, arena_ok, c);
        return 1;
      }
      emit_step_slot(a, dest, "SUB1");
    } else if (strcmp(op, "SUB2") == 0) {
      uint64_t m, u, v, x, dest;
      if (sscanf(p, "%*s %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &m, &u, &v, &x, &dest) != 5) {
        fprintf(stderr, "bad SUB2 line: %s", line);
        return 1;
      }
      bool arena_ok = false;
      bool a = rule_substitute2(m, u, v, x, dest);
      bool b = mm_sub2_verify(m, u, v, x, dest, &arena_ok);
      bool c = mm_gen_sub2(m, u, v, x, dest);
      if (!arena_ok || a != b || a != c) {
        fprintf(stderr, "DIVERGENCE SUB2 at step %" PRIu64 ": ref=%d tcalc=%d arena_ok=%d gen=%d\n",
                step_idx, a, b, arena_ok, c);
        return 1;
      }
      emit_step_slot(a, dest, "SUB2");
    } else if (strcmp(op, "SNAPSHOT") == 0) {
      check_frontiers("SNAPSHOT");
      printf("SNAP %" PRIu64, c_frontier_ref());
      char *tok = p + strlen(op);
      while (*tok) {
        while (*tok == ' ' || *tok == '\t') tok++;
        if (*tok == '\0' || *tok == '\n') break;
        char *end = NULL;
        uint64_t s = strtoull(tok, &end, 10);
        if (end == tok) break;
        MmBody body = check_slot(s, "SNAPSHOT");
        printf(" %" PRIu64 ":(%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ")",
               s, body.out, body.f, body.x, body.y);
        tok = end;
      }
      printf("\n");
    } else if (strcmp(op, "CHECK_ROUNDTRIP") == 0) {
      /* Handled by Lean exporter; ignored here. */
      continue;
    } else {
      fprintf(stderr, "unknown command: %s\n", op);
      return 1;
    }
  }

  if (in != stdin) fclose(in);
  return 0;
}
