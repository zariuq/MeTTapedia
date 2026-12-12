/* The paper mode checks the same compact proof without the specialized
   four-field implementation of the recipe conclusions. */
#include "transform.h"
#include <inttypes.h>

static mmr_Ctx paper;
static TbTerm paper_ids[256];

static void start_paper(size_t recipe_count) {
  mmr_init(&paper, 4096);
  for (size_t i = 0; i < recipe_count; ++i) {
    char name[16];
    snprintf(name, sizeof(name), "tag%u", (unsigned)(i + RECIPE_FIRST));
    paper_ids[i] = tb_sym_intern(&paper.S, name);
  }
}

static TbTerm encode_symbol(Symbol word) {
  if (word <= TB_IMM_PAY) return TB_INT(word);
  char name[32];
  snprintf(name, sizeof(name), "mm-word-%" PRIu64, word);
  return tb_sym_intern(&paper.S, name);
}

static Symbol decode_symbol(TbTerm term) {
  if (TB_IS_INT(term)) return TB_INT_VAL(term);
  const char *name = paper.S.syms.names[TB_SYM_VAL(term)];
  return strtoull(name + sizeof("mm-word-") - 1, NULL, 10);
}

static TbTerm encode_claim(const ThmBody *c) {
  return tb_mk2(&paper.S, mmr_TAG_eq_2, encode_symbol(c->out),
      tb_mk3(&paper.S, mmr_TAG_super_3, encode_symbol(c->f),
             encode_symbol(c->x), encode_symbol(c->y)));
}

static ThmBody decode_claim(TbTerm c) {
  TbTerm body = tb_kid(&paper.S, c, 1);
  return (ThmBody){
    decode_symbol(tb_kid(&paper.S, c, 0)),
    decode_symbol(tb_kid(&paper.S, body, 0)),
    decode_symbol(tb_kid(&paper.S, body, 1)),
    decode_symbol(tb_kid(&paper.S, body, 2))
  };
}

static bool nonoverlapping_slots(const Recipe *r, const uint64_t *a) {
  const uint64_t *slots = a + r->inputs + r->scalars;
  for (size_t i = 0; i < r->output_count; ++i) {
    for (size_t k = 0; k < i; ++k)
      if (slots[k] == slots[i]) return false;
    for (size_t j = r->outputs[i] + 1; j < r->step_count; ++j) {
      Step step = r->steps[j];
      if (step.op != PROOF_SUB1 && step.op != PROOF_SUB2) continue;
      for (size_t k = 0; k < 4; ++k) {
        int ref = step.refs[k];
        if (ref < 0 && a[-1-ref] == slots[i]) return false;
      }
    }
  }
  return true;
}

static bool apply_paper(unsigned index, const uint64_t *a, ThmBody *last) {
  const Recipe *r = &recipes[index];
  if (!nonoverlapping_slots(r, a)) return false;
  TbTerm args = mmr_SYM_nil_1;
  size_t end = r->inputs + r->scalars;
  for (size_t j = end; j > 0; --j) {
    TbTerm val = j <= r->inputs ? encode_claim(get_thm(a[j-1])) : encode_symbol(a[j-1]);
    args = tb_mk2(&paper.S, mmr_TAG_cons_2, val, args);
  }
  TbTerm result = mmr_fn_ask_recipe(&paper, paper_ids[index], args);
  if (result == TB_NONE) return false;
  *last = decode_claim(tb_kid(&paper.S, result, 1));
  TbTerm outputs = tb_kid(&paper.S, result, 0);
  for (size_t j = 0; j < r->output_count; ++j) {
    ThmBody c = decode_claim(tb_kid(&paper.S, outputs, 0));
    if (!_set_thm(c.out, c.f, c.x, c.y, a[end + j])) return false;
    outputs = tb_kid(&paper.S, outputs, 1);
  }
  return outputs == mmr_SYM_nil_1;
}
