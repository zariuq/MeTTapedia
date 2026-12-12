# Binder-native HOL Light / OpenTheory kernel on tcalc/reference.
# TCALC is the tcalc repository; OT_THEORIES is the OpenTheory theories tree.
TCALC ?= ../../../../../tcalc
REF = $(TCALC)/reference
BUILD ?= build
AUDIT_DIR ?= ../../../../MettaKernel/transform-kernel/tests/articles/audit
OT_TOOLS ?= ../../../../MettaKernel/transform-kernel/tools
OT_THEORIES ?= ../../../../../repos/itp-curriculum-sources/opentheory/data/theories

CC ?= cc
CFLAGS ?= -std=c11 -O2 -g -Wall -Wextra -Wpedantic -Werror
X86 = core ext ho_v2 queries eq
OBJS = $(BUILD)/tcalc_ref.o $(BUILD)/tcalc_engine.o $(X86:%=$(BUILD)/tcalc_x86_%.o)

all: $(BUILD)/hol-ot-bench

$(BUILD):
	mkdir -p $(BUILD)

$(BUILD)/tcalc_ref.o: $(REF)/tcalc_ref.c | $(BUILD)
	$(CC) -std=c11 -O2 -c $< -o $@

$(BUILD)/tcalc_engine.o: $(REF)/tcalc_engine.c | $(BUILD)
	$(CC) -std=c11 -O2 -c $< -o $@

$(BUILD)/tcalc_x86_%.o: $(REF)/x86/tcalc_x86_%.S | $(BUILD)
	$(CC) -c $< -o $@
# the second image is the first one's source built with wide indices
$(BUILD)/tcalc_x86_ho_v2.o: $(REF)/x86/tcalc_x86_ho.S

$(BUILD)/hol-ot-bench: hol_ot_bench.c $(OBJS) | $(BUILD)
	$(CC) $(CFLAGS) -I$(REF) hol_ot_bench.c $(OBJS) -o $@ -lm

test: $(BUILD)/hol-ot-bench
	./$(BUILD)/hol-ot-bench --backend checked --verify-ref --controls --audit $(AUDIT_DIR)

base: $(BUILD)/hol-ot-bench
	$(OT_TOOLS)/theory_order.sh $(OT_THEORIES) base > $(BUILD)/base_order.txt
	./$(BUILD)/hol-ot-bench --backend x86 --base $(BUILD)/base_order.txt

clean:
	rm -rf $(BUILD)

.PHONY: all test base clean
