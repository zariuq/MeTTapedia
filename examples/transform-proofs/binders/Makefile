# The binder specimens against the native kernels.  TCALC is the tcalc repository.
TCALC ?= ../../../../tcalc
REF = $(TCALC)/reference
BUILD ?= build
CC ?= cc
CFLAGS ?= -std=c11 -O1 -D_GNU_SOURCE -Wall -Wextra -Werror -Wno-unused-function
X86 = core ext ho_v2 queries eq
KERNEL = $(BUILD)/tcalc_ref.o $(X86:%=$(BUILD)/tcalc_x86_%.o) $(BUILD)/rk.o

all: $(BUILD)/scoped $(BUILD)/checked $(BUILD)/clauses $(BUILD)/open_terms $(BUILD)/open_terms_checked \
     $(BUILD)/bare_unknown $(BUILD)/mm0_tcalc $(BUILD)/lessons_ref

$(BUILD):
	mkdir -p $(BUILD)
$(BUILD)/tcalc_ref.o: $(REF)/tcalc_ref.c | $(BUILD)
	$(CC) -std=c11 -O2 -c $< -o $@
$(BUILD)/tcalc_x86_%.o: $(REF)/x86/tcalc_x86_%.S | $(BUILD)
	$(CC) -c $< -o $@
# the second image is the first one's source built with wide indices
$(BUILD)/tcalc_x86_ho_v2.o: $(REF)/x86/tcalc_x86_ho.S
$(BUILD)/rk.o: $(REF)/binders/rk.c | $(BUILD)
	$(CC) -std=c11 -O2 -D_GNU_SOURCE -I$(REF) -c $< -o $@
$(BUILD)/bl.o: $(REF)/binders/bl.c | $(BUILD)
	$(CC) -std=c11 -O2 -D_GNU_SOURCE -I$(REF) -c $< -o $@

$(BUILD)/scoped: scoped.c ref_world.h proof_terms.h $(KERNEL)
	$(CC) $(CFLAGS) -I$(REF) -I$(REF)/binders scoped.c $(KERNEL) -o $@
# The checked treatment: the same proofs, the kernel's matcher only proposing (instance.h decides).
$(BUILD)/checked: scoped.c ref_world.h proof_terms.h instance.h laws.h $(KERNEL)
	$(CC) $(CFLAGS) -DCHECKED -I$(REF) -I$(REF)/binders scoped.c $(KERNEL) -o $@
$(BUILD)/open_terms_checked: open_terms.c instance.h $(KERNEL)
	$(CC) $(CFLAGS) -DCHECKED -I$(REF) -I$(REF)/binders open_terms.c $(KERNEL) -o $@
$(BUILD)/bare_unknown: bare_unknown.c $(KERNEL)
	$(CC) $(CFLAGS) -I$(REF) -I$(REF)/binders bare_unknown.c $(KERNEL) -o $@
$(BUILD)/clauses: clauses.c ref_world.h proof_terms.h $(KERNEL) $(BUILD)/bl.o
	$(CC) $(CFLAGS) -I$(REF) -I$(REF)/binders clauses.c $(KERNEL) $(BUILD)/bl.o -o $@
$(BUILD)/open_terms: open_terms.c ref_world.h $(KERNEL)
	$(CC) $(CFLAGS) -I$(REF) -I$(REF)/binders open_terms.c $(KERNEL) -o $@
# The lesson language on the reference engine and its rule search (lessons with clause rules or scoped unknowns).
$(BUILD)/tcalc_engine.o: $(REF)/tcalc_engine.c | $(BUILD)
	$(CC) -std=c11 -O2 -c $< -o $@
$(BUILD)/lessons_ref: lessons_ref.c $(BUILD)/tcalc_engine.o $(BUILD)/tcalc_ref.o $(X86:%=$(BUILD)/tcalc_x86_%.o)
	$(CC) $(CFLAGS) -I$(REF) lessons_ref.c $(BUILD)/tcalc_engine.o $(BUILD)/tcalc_ref.o \
	      $(X86:%=$(BUILD)/tcalc_x86_%.o) -o $@
# The Metamath Zero reader of the tcalc repository over the kernel tcalc.c, unchanged, built here.
$(BUILD)/mm0_tcalc: $(TCALC)/mm0_tcalc.c $(TCALC)/tcalc.c | $(BUILD)
	$(CC) -std=gnu11 -O2 -I$(TCALC) $(TCALC)/tcalc.c $(TCALC)/compiled/ordinary_flat_cesta_runtime.o \
	      $(TCALC)/mm0_tcalc.c -o $@

clean:
	rm -f $(BUILD)/scoped $(BUILD)/checked $(BUILD)/clauses $(BUILD)/open_terms $(BUILD)/open_terms_checked \
	      $(BUILD)/bare_unknown $(BUILD)/mm0_tcalc $(BUILD)/lessons_ref $(BUILD)/*.o
.PHONY: all clean
