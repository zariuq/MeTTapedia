TCALC_REF ?= ../../../../tcalc/reference
BUILD ?= build
CC ?= cc
CFLAGS ?= -std=c11 -O2 -Wall -Wextra -Werror
GMP_LIBS ?= -lgmp

reference_build := $(abspath $(BUILD))/reference
probe := $(abspath $(BUILD))/ground_read_receipt
objects := $(reference_build)/tcalc_ref.o
ifeq ($(shell uname -m),x86_64)
objects += $(addprefix $(reference_build)/,tcalc_x86_core.o tcalc_x86_ext.o \
	tcalc_x86_ho_v2.o tcalc_x86_queries.o tcalc_x86_eq.o)
endif

.PHONY: check
check:
	$(MAKE) -C "$(TCALC_REF)" BUILD="$(reference_build)" \
		CC="$(CC)" CFLAGS="$(CFLAGS)" GMP_LIBS="$(GMP_LIBS)" "$(reference_build)/test_calls"
	$(CC) $(CFLAGS) -D_GNU_SOURCE -I "$(TCALC_REF)" ground_read_receipt.c \
		"$(TCALC_REF)/tcalc_calls.c" "$(TCALC_REF)/tcalc_premises.c" \
		"$(TCALC_REF)/tcalc_nat.c" $(objects) $(GMP_LIBS) -o "$(probe)"
	"$(reference_build)/test_calls"
	"$(probe)"
