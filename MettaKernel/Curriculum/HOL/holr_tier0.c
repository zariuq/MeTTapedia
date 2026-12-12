/*
 * Registered HOLR replay with a Tier-0 occurrence gate. The source stream
 * and the proposed address program are distinct inputs. No proof-producing
 * record reaches the native inference kernel until the selected Lean control
 * evaluator accepts its operation and ordered, previously-issued premises.
 * Only a validated END can deliver a theorem to the caller.
 */
#define _POSIX_C_SOURCE 200809L
#include "hol_replay.h"
#include "src/native_sha256.h"
#include <lean/lean.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#ifdef HOL_TIER0_EQW
#include "tisa.h"
extern uint64_t tier0_p1_eqw(TcIsaRuntimeFrame *frame);
extern const uint8_t tier0_eqw_start[], tier0_eqw_end[];
extern uint64_t tier0_p1_leb128(TcIsaRuntimeFrame *frame);
extern const uint8_t tier0_leb128_start[], tier0_leb128_end[];
#endif

static _Thread_local uint64_t word_calls, word_refusals, address_reads;

LEAN_EXPORT uint8_t hol_tier0_eqw(uint64_t a, uint64_t b) {
#ifdef HOL_TIER0_EQW
    TcIsaRuntimeFrame frame = {.arg0 = a, .arg1 = b};
    tier0_p1_eqw(&frame);
    uint8_t equal = frame.status == TISA_OUTCOME_FIRED;
#else
    uint8_t equal = a == b;
#endif
    ++word_calls;
    if (!equal) ++word_refusals;
    return equal;
}

LEAN_EXPORT lean_obj_res l_holOccurrenceWordEqual___boxed(lean_obj_arg a, lean_obj_arg b) {
    uint8_t result = hol_tier0_eqw(lean_unbox_uint64(a), lean_unbox_uint64(b));
    lean_dec(a);
    lean_dec(b);
    return lean_box(result);
}

static bool linked_word_guard_ok(void) {
#ifdef HOL_TIER0_EQW
    char digest[65];
    if ((uintptr_t)tier0_eqw_end - (uintptr_t)tier0_eqw_start != 144) return false;
    cetta_native_sha256_hex(tier0_eqw_start, 144, digest);
    if (strcmp(digest, "69c5c9b2946a6951517230a15e476887001bbfe8c04166460103a8afcc3ad085"))
        return false;
    if ((uintptr_t)tier0_leb128_end - (uintptr_t)tier0_leb128_start != 742) return false;
    cetta_native_sha256_hex(tier0_leb128_start, 742, digest);
    if (strcmp(digest, "1ab264af2689f050c582aa49be853c507bcad77a428f4c1dd6c8633fd9bb34da"))
        return false;
#endif
    return hol_tier0_eqw(0,0) && hol_tier0_eqw(UINT64_MAX,UINT64_MAX) &&
        !hol_tier0_eqw(UINT64_C(1)<<63,0) && !hol_tier0_eqw(0,UINT64_C(1)<<63);
}

static const uint8_t magic[] = {'T','0','H','P',2};

typedef struct {
    uint64_t slot;
    HolRef theorem;
} Grant;

typedef struct {
    FILE *program;
    HolKernel *kernel;
    HolReplay *source;
    lean_object *gate;
    uint64_t *origin;              /* source slot -> producing record and port */
    size_t slots, capacity;
    Grant *grants;
    size_t ngrants, grant_capacity;
    const uint8_t *input;
    size_t input_size, fed;
    HolScanHeader header;
    uint64_t checked, drops, edges, source_index;
    const char *failure;
    bool writing;
} Crossing;

/* A native resume commits at most one instruction. Supplying chunks instead
   of the entire file keeps its pending input within the normal replay limits. */
static HolReplayState resume_record(Crossing *c) {
    for (;;) {
        HolReplayState state = hol_replay_resume(c->source, 1);
        if (state != HOL_REPLAY_NEED_INPUT || c->fed == c->input_size) return state;
        size_t n = c->input_size - c->fed;
        if (n > 65536) n = 65536;
        state = hol_replay_feed(c->source, c->input + c->fed, n, c->fed + n == c->input_size);
        c->fed += n;
        if (state != HOL_REPLAY_RUNNING && state != HOL_REPLAY_NEED_INPUT) return state;
    }
}

static bool fail(Crossing *c, const char *why) {
    c->failure = why;
    return false;
}

static bool write_nat(FILE *f, uint64_t v) {
    if (v >= (UINT64_C(1) << 62)) return false;
    do {
        uint8_t byte = (uint8_t)(v & 127);
        v >>= 7;
        if (fputc(v ? byte | 128 : byte, f) == EOF) return false;
    } while (v);
    return true;
}

static bool read_nat(FILE *f, uint64_t *out) {
#ifdef HOL_TIER0_EQW
    /* Supply exactly the bytes for this address, including incomplete and
       overlong encodings. The verified leaf determines value and length. */
    uint8_t bytes[9];
    size_t size = 0;
    while (size < sizeof bytes) {
        int next = fgetc(f);
        if (next == EOF) break;
        bytes[size++] = (uint8_t)next;
        if (next < 128) break;
    }
    uint64_t result[2] = {0, 0};
    TcIsaRuntimeFrame frame = {
        .s0_ptr = (uintptr_t)bytes, .s0_len = size,
        .s1_ptr = (uintptr_t)result, .s1_len = sizeof result,
        .fuel_budget = UINT64_MAX
    };
    ++address_reads;
    tier0_p1_leb128(&frame);
    if (frame.status != TISA_OUTCOME_FIRED || result[1] != size || result[0] != frame.ret_val) return false;
    *out = result[0];
    return true;
#else
    ++address_reads;
    uint64_t n = 0;
    for (unsigned shift = 0; shift < 63; shift += 7) {
        int byte = fgetc(f);
        if (byte == EOF) return false;
        n |= (uint64_t)(byte & 127) << shift;
        if (byte < 128) {
            if ((shift && !byte) || n >= (UINT64_C(1) << 62)) return false;
            *out = n;
            return true;
        }
    }
    return false;
#endif
}

/* Source theorem refs occur in fixed fields of all proof-producing HOLR
   opcodes. INST/INST_TYPE have additional term/type pairs; these are checked
   by the semantic kernel from the immutable original record. */
static size_t source_parents(const HolScanRecord *r, uint64_t out[2]) {
    size_t n = 0;
    size_t fixed=0;
    for (const char *field=r->layout; *field; ++field) {
        if (*field=='*' || *field=='%') {
            field += *field=='*' ? 1 : 2;
            continue;
        }
        if (*field=='b') continue;
        if (fixed>=r->nfixed) return 3;
        if (*field=='H') {
            if (n==2) return 3;
            out[n++]=r->fixed[fixed];
        }
        ++fixed;
    }
    if(fixed!=r->nfixed) return 3;
    return n;
}

static bool emit_row(Crossing *c, const HolScanRecord *r, const uint64_t *parents, size_t count) {
    if (!write_nat(c->program,r->index) || fputc(r->opcode,c->program)==EOF ||
        fputc((int)count,c->program)==EOF) return fail(c,"writing occurrence program");
    for (size_t i=0; i<count; ++i)
        if (!write_nat(c->program,parents[i])) return fail(c,"writing occurrence address");
    return true;
}

static uint64_t origin_at(const Crossing *c, uint64_t slot) {
    return slot < c->slots ? c->origin[slot] : 0;
}

static bool admit(Crossing *c, const HolScanRecord *r, uint64_t parents[2], size_t count) {
    uint64_t pos, actual[2]={0,0}, supplied[2]={0,0}, arg;
    if (!read_nat(c->program,&pos)) return fail(c,"occurrence program position");
    int op = fgetc(c->program), nargs = fgetc(c->program);
    if (op == EOF || nargs == EOF || nargs > 2) return fail(c,"malformed occurrence application");
    for(size_t i=0;i<count;++i)
        if (!(actual[i]=origin_at(c,parents[i]))) return fail(c,"source theorem inaccessible");
    for(int i=0;i<nargs;++i) {
        if (!read_nat(c->program,&arg)) return fail(c,"malformed occurrence address");
        if (!(supplied[i]=origin_at(c,arg))) return fail(c,"proposed theorem inaccessible");
    }
    /* Nat arguments are all small for the 62-bit HOLR wire addresses. The
       supported program size below ensures occurrence tokens also fit. */
    lean_object *args[10]={
        lean_unsigned_to_nat(r->opcode),lean_unsigned_to_nat((unsigned)op),
        lean_unsigned_to_nat((unsigned)count),lean_unsigned_to_nat((unsigned)nargs),
        lean_uint64_to_nat(actual[0]),lean_uint64_to_nat(actual[1]),
        lean_uint64_to_nat(supplied[0]),lean_uint64_to_nat(supplied[1]),
        lean_uint64_to_nat(r->index),lean_uint64_to_nat(pos)
    };
    lean_inc(c->gate);
    lean_object *ok = lean_apply_n(c->gate,10,args);
    bool accepted = lean_unbox(ok)!=0;
    lean_dec(ok);
    if (!accepted) {
        fprintf(stderr, "occurrence comparisons=%"PRIu64" unequal=%"PRIu64"\n", word_calls, word_refusals);
        return fail(c,"Tier-0 inference refused the occurrence program");
    }
    return true;
}

static bool append_ports(Crossing *c,const HolScanRecord *r) {
    if (r->nout>2 || r->index>=UINT64_MAX/2-1 || c->slots>SIZE_MAX-r->nout) return fail(c,"output range");
    if (c->slots+r->nout > c->capacity) {
        size_t n = c->capacity?c->capacity*2:1024;
        if (n<c->capacity || n>SIZE_MAX/sizeof(*c->origin)) return fail(c,"output capacity");
        uint64_t *p=realloc(c->origin,n*sizeof(*p));
        if (!p) return fail(c,"output allocation");
        c->origin=p;c->capacity=n;
    }
    for(unsigned i=0;i<r->nout;++i) c->origin[c->slots++]=2*(r->index+1)+i;
    return true;
}

static bool remember_grant(Crossing *c) {
    if (c->ngrants == c->grant_capacity) {
        size_t n = c->grant_capacity ? c->grant_capacity * 2 : 4;
        if (n < c->grant_capacity || n > SIZE_MAX / sizeof(Grant)) return fail(c,"grant capacity");
        Grant *more = realloc(c->grants, n * sizeof(Grant));
        if (!more) return fail(c,"grant allocation");
        c->grants = more;
        c->grant_capacity = n;
    }
    Grant *g = &c->grants[c->ngrants];
    g->slot = c->slots - 1;
    if (hol_replay_thm(c->source,g->slot,&g->theorem) != HOL_OK) return fail(c,"grant handle");
    ++c->ngrants;
    return true;
}

static bool visit(void *ctx,const HolScanRecord *r) {
    Crossing *c=ctx;
    c->source_index=r->index;
    if (c->header.flags & HOLR_FLAG_PROBE) return fail(c,"probe input is outside strict replay");
    if(r->out=='H') {
        uint64_t parents[2];
        size_t count=source_parents(r,parents);
        if(count>2) return fail(c,"unsupported proof record arity");
        if(c->writing) return emit_row(c,r,parents,count);
        if(!admit(c,r,parents,count)) return false;
        c->edges += count;
    } else if(c->writing) return true;
    if(resume_record(c)!=HOL_REPLAY_RUNNING)
        return fail(c,hol_reason_name(hol_replay_reason(c->source)));
    if(r->out=='H') {
        HolReplayInfo committed;
        hol_replay_info(c->source,&committed);
        if (committed.records != r->index+1 || committed.thms != c->slots+r->nout || committed.failed)
            return fail(c,"semantic kernel did not commit the licensed outputs");
        if(!append_ports(c,r)) return false;
        if(r->opcode==HOLR_NEW_AXIOM && !remember_grant(c)) return false;
        ++c->checked;
        if (!(c->checked % 1000000)) fprintf(stderr,"Tier-0 checked %"PRIu64" applications\n",c->checked);
    } else if (r->opcode==HOLR_DROP_THM) {
        if(!origin_at(c,r->fixed[0])) return fail(c,"drop of inaccessible occurrence");
        c->origin[r->fixed[0]]=0; ++c->drops;
    }
    return true;
}

/* The HOL kernel enumerates a theorem's axiom handles oldest first. Resolve
   each by payload identity, including distinct grants of the same formula.
   The grant handles stay live across subsequent wire-level DROP commands. */
static bool print_support(Crossing *c, HolRef root) {
    size_t n;
    if (hol_thm_axioms(c->kernel,root,NULL,0,&n) != HOL_OK || n > c->ngrants) return false;
    HolRef *support = n ? calloc(n, sizeof(*support)) : NULL;
    if (n && !support) return false;
    bool ok = hol_thm_axioms(c->kernel,root,support,n,&n) == HOL_OK;
    if (ok) {
        size_t cursor = 0;
        printf("root axiom slots");
        for (size_t i = 0; i < n && ok; ++i) {
            bool same = false;
            while (cursor < c->ngrants && !same) {
                Grant g = c->grants[cursor++];
                if (hol_thm_same_payload(c->kernel,support[i],g.theorem,&same) != HOL_OK) break;
                if (same) printf(" %"PRIu64,g.slot);
            }
            ok = same;
        }
        putchar('\n');
        for (size_t i = 0; i < n; ++i) hol_ref_release(c->kernel,support[i]);
    }
    free(support);
    return ok;
}

static const char *finish(Crossing *c, FILE *out) {
    if(fgetc(c->program)!=EOF || ferror(c->program)) return "trailing occurrence program";
    if(resume_record(c)!=HOL_REPLAY_ACCEPTED) return hol_reason_name(hol_replay_reason(c->source));
    HolReplayInfo info; hol_replay_info(c->source,&info);
    if(info.thms!=c->slots) return "proof slot count differs";
    for(uint64_t j=0;j<info.emitted;j++) {
        HolRef th;uint64_t ordinal;size_t len;
        if(hol_replay_next(c->source,&th,&ordinal)!=HOL_OK) return "emission";
        if(hol_print(c->kernel,th,NULL,0,&len)!=HOL_OK || len==SIZE_MAX) return "root printing";
        char *s=malloc(len+1);
        if(!s)return "root allocation";
        bool ok=hol_print(c->kernel,th,s,len+1,&len)==HOL_OK && print_support(c,th)
                && fprintf(out,"%s\n",s)>=0;
        free(s);hol_ref_release(c->kernel,th);
        if(!ok)return "root printing";
    }
    printf("Tier-0 registered records=%"PRIu64" inference_calls=%"PRIu64" parents=%"PRIu64" outputs=%zu drops=%"PRIu64" emits=%"PRIu64"\n",
           info.records,c->checked,c->edges,c->slots,c->drops,info.emitted);
    printf("occurrence comparisons=%"PRIu64" unequal=%"PRIu64"\n",word_calls,word_refusals);
    printf("occurrence address decodes=%"PRIu64"\n",address_reads);
    if (word_calls != c->checked + c->edges || address_reads != c->checked + c->edges)
        return "ordered address/word guard coverage disagrees with the source";
    return NULL;
}

LEAN_EXPORT lean_obj_res hol_tier0_run(b_lean_obj_arg input,b_lean_obj_arg program,
    b_lean_obj_arg readout, uint8_t writing, uint32_t max_depth, b_lean_obj_arg gate) {
    Crossing c={.writing=writing!=0,.gate=(lean_object*)gate};
    FILE *f=fopen(lean_string_cstr(input),"rb"), *out=NULL;
    uint8_t *bytes=NULL;size_t len=0;struct stat st;
    bool created_program=false, created_readout=false;
    if(!f || fstat(fileno(f),&st) || st.st_size<=0 || (uintmax_t)st.st_size>SIZE_MAX) {
        c.failure="invalid input file"; goto done;
    }
    len=(size_t)st.st_size;
    /* Both decoders and the source digest read the same immutable bytes. */
    bytes=malloc(len);
    if(!bytes || fread(bytes,1,len,f)!=len || fgetc(f)!=EOF || ferror(f)){c.failure="input read";goto done;}
    c.input=bytes;
    c.input_size=len;
    c.program=fopen(lean_string_cstr(program),c.writing?"wbx":"rb");
    if(!c.program){c.failure="occurrence program open";goto done;}
    created_program=c.writing;
    char source_hash[65];
    cetta_native_sha256_hex(bytes,len,source_hash);
    if(c.writing) {
        if(fwrite(magic,1,sizeof magic,c.program)!=sizeof magic ||
           fwrite(source_hash,1,64,c.program)!=64){c.failure="program header";goto done;}
    } else {
        if (!linked_word_guard_ok()) {c.failure="word guard image or ABI mismatch";goto done;}
        address_reads=word_calls=word_refusals=0;
        uint8_t got[sizeof magic];
        if(fread(got,1,sizeof got,c.program)!=sizeof got || memcmp(got,magic,sizeof magic)){c.failure="bad program header";goto done;}
        char hash[64];
        if(fread(hash,1,sizeof hash,c.program)!=sizeof hash || memcmp(hash,source_hash,sizeof hash)){
            c.failure="occurrence program belongs to another source stream";goto done;
        }
        out=fopen(lean_string_cstr(readout),"wbx");
        if(!out){c.failure="readout open";goto done;}
        created_readout=true;
        HolConfig cfg={.max_depth=max_depth};
        c.kernel=hol_kernel_new(&cfg);
        if(!c.kernel){c.failure="kernel initialization";goto done;}
        c.source=hol_replay_new(c.kernel,NULL,HOL_AXIOMS_STANDARD);
        if(!c.source){c.failure="replay initialization";goto done;}
    }
    HolReason why;
    HolReplayState scanned=hol_stream_scan(bytes,len,&c.header,visit,&c,&why);
    if(!c.failure && scanned!=HOL_REPLAY_ACCEPTED)c.failure=hol_reason_name(why);
    if(!c.failure && (c.header.flags & HOLR_FLAG_PROBE))c.failure="probe input is outside strict replay";
    if(!c.failure && !c.writing)c.failure=finish(&c,out);
done:
    if(out && fclose(out) && !c.failure)c.failure="readout close";
    for(size_t i=0;i<c.ngrants;i++)hol_ref_release(c.kernel,c.grants[i].theorem);
    free(c.grants);
    hol_replay_free(c.source);if(c.kernel)hol_kernel_free(c.kernel);
    if(c.program && fclose(c.program) && !c.failure)c.failure="program close";
    free(bytes);
    if(f)fclose(f);
    free(c.origin);
    if(c.failure) {
        /* Remove an incomplete file only if this invocation created it. */
        if(created_program) unlink(lean_string_cstr(program));
        if(created_readout) unlink(lean_string_cstr(readout));
        char msg[512];
        snprintf(msg,sizeof msg,"HOL Tier-0 record %"PRIu64": %s",c.source_index,c.failure);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Boxed Lean interpreter entry for holOccurrenceRun. Compiled Lean calls
   hol_tier0_run directly. The world token is erased by the Lean 4.36 ABI. */
LEAN_EXPORT lean_obj_res l_holOccurrenceRun___boxed(lean_obj_arg input,lean_obj_arg program,
    lean_obj_arg readout,lean_obj_arg writing,lean_obj_arg max_depth,lean_obj_arg gate,lean_obj_arg world) {
    (void)world;
    lean_obj_res result=hol_tier0_run(input,program,readout,lean_unbox(writing),lean_unbox_uint32(max_depth),gate);
    lean_dec(max_depth);
    lean_dec(input);lean_dec(program);lean_dec(readout);lean_dec(gate);
    return result;
}
