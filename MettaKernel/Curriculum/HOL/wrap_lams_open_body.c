/* Exercise the entry address cited by TCALC_X86_HO_WRAP_LAMS_CORRECT on a
   concrete store. The runner gives that local entry a linker symbol in a
   private copy and checks that every byte in .text is preserved. */
#include "tcalc_x86_ho_abi.h"
#include <stdio.h>

extern int64_t wrap_lams_entry(tr_x86_ho_vm *, uint32_t, uint32_t);

static int lambda_points_to(const tr_x86_ho_vm *store, int64_t handle,
                            uint32_t child, uint16_t loose) {
    if (handle <= 0 || (uint64_t)handle >= store->nnodes) return 0;
    const tr_node *node = &store->mut_nodes[handle];
    return node->kind == TR_LAM && node->nargs == 1 && node->args < store->nargv &&
           store->mut_argv[node->args] == child && node->loose_bvar == loose;
}

int main(void) {
    tr_node nodes[16] = {0};
    uint32_t children[16] = {0}, slots[64] = {0};
    tr_x86_ho_vm store = {0};
    store.vm.nodes = store.mut_nodes = nodes;
    store.vm.argv = store.mut_argv = children;
    store.vm.nnodes = store.nnodes = 1;
    store.capnodes = 16;
    store.capargv = 16;
    store.slots = slots;
    store.nslots = 64;

    int64_t body = tcalc_x86_ho_intern(&store, TR_BVAR, 2, 0, NULL);
    if (body != 1 || nodes[body].loose_bvar != 3 || nodes[body].val != 2) return 1;
    if (wrap_lams_entry(&store, 0, (uint32_t)body) != body) return 2;
    int64_t inner = wrap_lams_entry(&store, 1, (uint32_t)body);
    int64_t outer = wrap_lams_entry(&store, 2, (uint32_t)body);
    if (!lambda_points_to(&store, inner, (uint32_t)body, 2) ||
        !lambda_points_to(&store, outer, (uint32_t)inner, 1)) return 3;
    uint64_t count = store.nnodes;
    if (wrap_lams_entry(&store, 2, (uint32_t)body) != outer || count != store.nnodes) return 4;
    store.capnodes = store.nnodes;
    if (wrap_lams_entry(&store, 3, (uint32_t)body) != TC_X86_NEED_NODES ||
        store.nnodes != count) return 5;
    puts("WRAP_LAMS_OPEN_BODY handle=1 body=^2 loose=3,2,1 shared=true capacity_refusal=true");
    return 0;
}
