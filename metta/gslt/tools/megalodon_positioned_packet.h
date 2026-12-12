#ifndef METTAPEDIA_MEGALODON_POSITIONED_PACKET_H
#define METTAPEDIA_MEGALODON_POSITIONED_PACKET_H

#include "native/megalodon/mg_comparison_view_v1.h"
#include "native/megalodon/mg_library.h"

#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static void write_receipt_string(FILE *out, const char *value) {
    fputc('"', out);
    for (const unsigned char *p = (const unsigned char *)value; *p; ++p) {
        if (*p == '"' || *p == '\\') fputc('\\', out);
        if (*p < 0x20u) fprintf(out, "\\u%04x", (unsigned)*p);
        else fputc(*p, out);
    }
    fputc('"', out);
}

static void write_term(FILE *out, const MgStore *store, const MgTp *type, const MgTm *term) {
    char *text = NULL;
    size_t size = 0;
    FILE *stream = open_memstream(&text, &size);
    assert(stream);
    assert(type ? mg_print_tp(stream, type) : mg_print_tm(stream, store, term));
    assert(fclose(stream) == 0);
    write_receipt_string(out, text);
    free(text);
}

static void quoted_name(FILE *out, const MgStore *store, uint32_t id) {
    const MgName *name = mg_name_get(store, id);
    assert(name && name->len == strlen(name->text));
    write_receipt_string(out, name->text);
}

static inline void write_instruction(FILE *out, const MgStore *store,
                              const CettaRankedConversionStepV1 *step) {
    switch (step->op) {
    case CETTA_RANKED_CONVERSION_HEAD_V1: {
        const CettaRankedHeadStepV1 *head = &step->action.head.step;
        const char *rule = head->rule == CETTA_RANKED_HEAD_BETA_V1 ? "beta" :
            head->rule == CETTA_RANKED_HEAD_TYPE_BETA_V1 ? "type-beta" : "unfold";
        fprintf(out, "[\"head\",%s,\"%s\",%zu",
            step->action.head.right ? "true" : "false", rule, head->spine_depth);
        if (head->rule == CETTA_RANKED_HEAD_UNFOLD_V1) {
            fputc(',', out);
            quoted_name(out, store, (uint32_t)head->name);
            fprintf(out, ",%" PRIu64, head->rank);
        }
        fputc(']', out);
        break;
    }
    case CETTA_RANKED_CONVERSION_FIELD_V1:
        fprintf(out, "[\"field\",%zu,%d]", step->action.field.slot, (int)step->action.field.binder);
        break;
    case CETTA_RANKED_CONVERSION_FUNCTION_V1:
        fputs("[\"function\"]", out);
        break;
    case CETTA_RANKED_CONVERSION_ETA_V1:
        fprintf(out, "[\"eta\",%s,%d]",
            step->action.eta.right ? "true" : "false", (int)step->action.eta.binder);
        break;
    case CETTA_RANKED_CONVERSION_RETURN_V1:
        fprintf(out, "[\"leave\",%zu]", step->action.return_count);
        break;
    }
}

static inline void write_positioned_case(FILE *out, const char *label, MgEnv env, MgCtx *ctx,
                                  MgTm *source, MgTm *target,
                                  const CettaRankedConversionStepV1 *steps,
                                  size_t count, uint64_t work) {
    MgTheory *theory = env.theory;
    MgStore *store = &theory->store;
    fputs("{\"label\":", out);
    write_receipt_string(out, label);
    fprintf(out, ",\"revision\":%" PRIu64 ",\"work\":%" PRIu64 ",\"depth\":%" PRIu32
        ",\"types\":[", env.rev, work, ctx->depth);
    const char *comma = "";
    for (MgTpList *local = ctx->terms; local; local = local->tail) {
        fputs(comma, out);
        comma = ",";
        write_term(out, store, local->head, NULL);
    }
    fputs("],\"hypotheses\":[", out);
    comma = "";
    for (MgTmList *hyp = ctx->hyps; hyp; hyp = hyp->tail) {
        fputs(comma, out);
        comma = ",";
        write_term(out, store, NULL, hyp->head);
    }
    fputs("],\"primitives\":[", out);
    for (uint32_t i = 0u; i < theory->prim_len; ++i) {
        if (i) fputc(',', out);
        if (theory->prims[i]) write_term(out, store, theory->prims[i], NULL);
        else fputs("null", out);
    }
    fputs("],\"declarations\":[", out);
    comma = "";
    for (uint64_t i = 0u; i < theory->decl_len; ++i) {
        const MgDecl *decl = theory->decls[i];
        if (decl->ns != MG_NS_TERM || mg_env_lookup_quiet(env, decl->name, MG_NS_TERM) != decl)
            continue;
        fprintf(out, "%s[%" PRIu64 ",", comma, decl->seq);
        comma = ",";
        quoted_name(out, store, decl->name);
        fputc(',', out);
        write_term(out, store, decl->type, NULL);
        fputc(',', out);
        if (decl->def) write_term(out, store, NULL, decl->def);
        else fputs("null", out);
        fputc(']', out);
    }
    fputs("],\"source\":", out);
    write_term(out, store, NULL, source);
    fputs(",\"claim\":", out);
    write_term(out, store, NULL, target);
    fputs(",\"instructions\":[", out);
    for (size_t i = 0u; i < count; ++i) {
        if (i) fputc(',', out);
        write_instruction(out, store, &steps[i]);
    }
    fputs("]}\n", out);
}

#endif
