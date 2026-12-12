#include "tcalc_calls.h"

#include <assert.h>
#include <stdio.h>

enum { GOAL = 1, FACT = 2, MAX_ROWS = 8 };

typedef struct {
  tr_verdict verdict;
  tr_term first;
} Answer;

typedef struct {
  uint32_t judgment;
  tr_term input, output;
  bool has_premise;
  uint32_t premise_judgment;
  tr_term premise_input, premise_output;
} RuleRead;

typedef struct {
  RuleRead goals[MAX_ROWS];
  RuleRead facts[MAX_ROWS];
  size_t ngoals;
  size_t nfacts;
} Reads;

typedef struct {
  Reads reads;
  Answer answer;
} Receipt;

/* These fixtures restrict rules to closed heads and at most one pure,
 * closed premise. Copy the observed fields so an edit cannot change a
 * previously captured receipt through a pointer into the rule table. */
static RuleRead read_rule(const tc_call_rule *rule) {
  assert(!rule->locals && !rule->fresh && !rule->admission && !rule->ntakes);
  RuleRead read = {.judgment = rule->judgment, .input = rule->input, .output = rule->output};
  if (rule->ngoals) {
    const tc_call_goal *premise = rule->goals;
    assert(rule->ngoals == 1 && premise->kind == TC_CALL_PREMISE && !premise->as.call.nscope);
    read.has_premise = true;
    read.premise_judgment = premise->as.call.judgment;
    read.premise_input = premise->as.call.input;
    read.premise_output = premise->as.call.output;
  }
  return read;
}

static Reads observe(const tc_call_rule *rules, size_t count,
                     tr_term goal, tr_term declaration) {
  Reads read = {0};
  for (size_t i = 0; i < count; ++i) {
    if (rules[i].judgment == GOAL && rules[i].input == goal) {
      assert(read.ngoals < MAX_ROWS);
      RuleRead candidate = read_rule(&rules[i]);
      assert(!candidate.has_premise ||
             (candidate.premise_judgment == FACT && candidate.premise_input == declaration));
      read.goals[read.ngoals++] = candidate;
    }
  }
  if (read.ngoals != 0) {
    for (size_t i = 0; i < count; ++i) {
      if (rules[i].judgment == FACT && rules[i].input == declaration) {
        assert(read.nfacts < MAX_ROWS && !rules[i].ngoals);
        read.facts[read.nfacts++] = read_rule(&rules[i]);
      }
    }
  }
  return read;
}

static bool same_rule(RuleRead a, RuleRead b) {
  return a.judgment == b.judgment && a.input == b.input && a.output == b.output &&
         a.has_premise == b.has_premise &&
         a.premise_judgment == b.premise_judgment &&
         a.premise_input == b.premise_input && a.premise_output == b.premise_output;
}

static bool same_reads(Reads before, Reads after) {
  if (before.ngoals != after.ngoals || before.nfacts != after.nfacts)
    return false;
  for (size_t i = 0; i < before.ngoals; ++i)
    if (!same_rule(before.goals[i], after.goals[i])) return false;
  for (size_t i = 0; i < before.nfacts; ++i)
    if (!same_rule(before.facts[i], after.facts[i])) return false;
  return true;
}

static Answer cold(const tr_state *world, const tc_call_rule *rules,
                   size_t count, tr_term goal, size_t *rule_index) {
  tc_call_report result = tc_run_calls(world, rules, count, GOAL, goal, 128);
  assert(result.verdict == TR_ADMITTED || result.verdict == TR_REFUSED);
  assert((result.nanswers != 0) == (result.verdict == TR_ADMITTED));
  Answer answer = {.verdict = result.verdict};
  if (result.nanswers) {
    tc_call_evidence first = result.evidence[result.answers[0] - 1];
    answer.first = first.output;
    if (rule_index) *rule_index = first.rule;
  }
  tc_call_report_free(&result);
  return answer;
}

static Receipt populate(const tr_state *world, const tc_call_rule *rules,
                        size_t count, tr_term goal, tr_term declaration) {
  return (Receipt){observe(rules, count, goal, declaration),
                   cold(world, rules, count, goal, NULL)};
}

static void check_case(const tr_state *world, Receipt receipt,
                       const tc_call_rule *rules, size_t count,
                       tr_term goal, tr_term declaration,
                       bool reuse, tr_verdict verdict, tr_term first) {
  bool retained = same_reads(receipt.reads, observe(rules, count, goal, declaration));
  assert(retained == reuse);
  Answer effective = retained ? receipt.answer : cold(world, rules, count, goal, NULL);
  Answer rebuilt = cold(world, rules, count, goal, NULL);
  assert(effective.verdict == rebuilt.verdict && effective.first == rebuilt.first);
  assert(rebuilt.verdict == verdict && rebuilt.first == first);
}

int main(void) {
  tr_ctx *ctx = tr_ctx_new();
  tr_state *world = tr_state_new(ctx);
  tr_term goal = tr_const(ctx, "request");
  tr_term other = tr_const(ctx, "different-request");
  tr_term declaration = tr_const(ctx, "known");
  tr_term support = tr_const(ctx, "available");
  tr_term a = tr_const(ctx, "first");
  tr_term b = tr_const(ctx, "second");
  tr_term c = tr_const(ctx, "unrelated");
  tc_call_goal premise = {.kind = TC_CALL_PREMISE, .as.call = {FACT, declaration, support}};
  tc_call_rule fact = {.judgment = FACT, .input = declaration, .output = support};
  tc_call_rule first = {.judgment = GOAL, .input = goal, .output = a, .goals = &premise, .ngoals = 1};
  tc_call_rule second = {.judgment = GOAL, .input = goal, .output = b, .goals = &premise, .ngoals = 1};
  tc_call_rule unrelated = {.judgment = GOAL, .input = other, .output = c};
  tc_call_rule missing[] = {fact};
  tc_call_rule unrelated_edit[] = {fact, unrelated};
  tc_call_rule available[] = {fact, first, second};
  tc_call_rule reordered[] = {fact, second, first};
  tc_call_rule missing_fact[] = {first, second};
  tc_call_rule shifted[] = {unrelated, fact, first, second};
  uint64_t revision = tr_state_revision(world);

  Receipt miss = populate(world, missing, 1, goal, declaration);
  assert(miss.reads.ngoals == 0 && miss.reads.nfacts == 0);
  check_case(world, miss, unrelated_edit, 2, goal, declaration, true, TR_REFUSED, 0);
  check_case(world, miss, available, 3, goal, declaration, false, TR_ADMITTED, a);

  Receipt hit = populate(world, available, 3, goal, declaration);
  assert(hit.reads.ngoals == 2 && hit.reads.nfacts == 1);
  check_case(world, hit, reordered, 3, goal, declaration, false, TR_ADMITTED, b);
  check_case(world, hit, missing_fact, 2, goal, declaration, false, TR_REFUSED, 0);
  check_case(world, hit, shifted, 4, goal, declaration, true, TR_ADMITTED, a);

  size_t before_index, after_index;
  assert(cold(world, available, 3, goal, &before_index).first == a);
  assert(cold(world, shifted, 4, goal, &after_index).first == a);
  assert(before_index != after_index);
  available[1].output = c;
  check_case(world, hit, available, 3, goal, declaration, false, TR_ADMITTED, c);
  assert(tr_state_revision(world) == revision && tr_present_count(world) == 0);

  tr_state_free(world);
  tr_ctx_free(ctx);
  puts("Six reuse cases agree with cold tcalc execution. Rule ordinals remain distinct.");
  return 0;
}
