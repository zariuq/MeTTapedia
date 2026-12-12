# Included after petta-application-origin.mk; no target writes to the provider.
EA_SRC := $(dir $(lastword $(MAKEFILE_LIST)))
EA_C = $(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src"
EA_PATCHED = $(EA_C) -include "$(OUTPUT)/src/space.h"
EA_LINK = $(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS)
EA_REPAIRED = $(subst $(FROZEN)/inputs/$(PETTA_CHECK_PROGRAM),$(OUTPUT)/plain-program.o,$(subst $(FROZEN)/inputs/$(PETTA_CHECK_ALIAS),$(OUTPUT)/plain-alias.o,$(subst $(FROZEN)/inputs/$(PETTA_CHECK_SPACE),$(OUTPUT)/plain-space.o,$(COMPILED_FROZEN_OBJS))))
EA_OUT = $(subst $(FROZEN)/inputs/$(PETTA_CHECK_REGISTRY),$(OUTPUT)/out-registry.o,$(EA_REPAIRED))
EA_CHECKED = $(PETTA_COMPACT_LINK)
EA_FAULT = $(subst $(OUTPUT)/audited-open.o,$(OUTPUT)/audited-fault-open.o,$(PETTA_COMPACT_FAULT))
ifeq ($(HE_ADMITTED),1)
EA_EVAL = $(filter src/eval.%,$(CONFIG_BIN_OBJ))
ea_port = $(subst $(FROZEN)/inputs/$(EA_EVAL),$(OUTPUT)/admitted-eval.o,$(1))
EA_CHECKED = $(call ea_port,$(PETTA_COMPACT_LINK))
EA_FAULT = $(subst $(OUTPUT)/space-landings.o,$(OUTPUT)/fault-space.o,$(call ea_port,$(subst $(OUTPUT)/audited-open.o,$(OUTPUT)/audited-fault-open.o,$(PETTA_COMPACT_FAULT))))
endif
ifeq ($(HE_PREPARED_CHECK),1)
EA_PREPARED = $(filter src/prepared_pure_machine.%,$(CONFIG_BIN_OBJ))
EA_CHECKED := $(EA_CHECKED) $(OUTPUT)/prepared.o
ifeq ($(HE_PREPARED_ATTEMPTS),1)
EA_FAULT := $(EA_FAULT) $(OUTPUT)/prepared-fault.o
else
EA_FAULT := $(EA_FAULT) $(OUTPUT)/prepared.o
endif
endif
ifeq ($(HE_PREPARED_DELIVERY),1)
EA_OWNED = $(filter src/owned_execution.%,$(CONFIG_BIN_OBJ))
EA_CHECKED := $(EA_CHECKED) $(OUTPUT)/owned-delivery.o
EA_FAULT := $(EA_FAULT) $(OUTPUT)/owned-delivery-fault.o
endif
EA_HE_FAULT = $(subst $(OUTPUT)/space-landings.o,$(OUTPUT)/fault-space.o,$(EA_CHECKED))
ea_without_main = $(filter-out $(FROZEN)/inputs/src/main.%,$(1))

.PHONY: equation-application-check he-admitted-link-controls he-both-open-link-controls he-prepared-attempt-native he-prepared-delivery-native he-prepared-census-native
equation-application-check:
	@test "$(words $(PETTA_CHECK_SPACE) $(PETTA_CHECK_PROGRAM) $(PETTA_CHECK_ALIAS) $(PETTA_CHECK_REGISTRY))" = 4
	$(EA_C) -c src/space.c -o "$(OUTPUT)/provider-space.o"
	cmp "$(OUTPUT)/provider-space.o" "$(FROZEN)/inputs/$(PETTA_CHECK_SPACE)"
	$(EA_C) -c src/space_alias.c -o "$(OUTPUT)/provider-alias.o"
	cmp "$(OUTPUT)/provider-alias.o" "$(FROZEN)/inputs/$(PETTA_CHECK_ALIAS)"
	$(EA_C) -c src/petta_program.c -o "$(OUTPUT)/provider-program.o"
	cmp "$(OUTPUT)/provider-program.o" "$(FROZEN)/inputs/$(PETTA_CHECK_PROGRAM)"
	$(EA_PATCHED) -Wall -Wextra -Werror -Wno-missing-field-initializers -c "$(OUTPUT)/src/space-landings.c" -o "$(OUTPUT)/space-landings.o"
	$(EA_PATCHED) -Wall -Wextra -Werror -Wno-missing-field-initializers -DHE_EQUATION_CHECK_NEGATIVE_CONTROLS -c "$(OUTPUT)/src/space-landings.c" -o "$(OUTPUT)/fault-space.o"
	$(EA_PATCHED) -c "$(OUTPUT)/src/program.c" -o "$(OUTPUT)/program.o"
	$(EA_PATCHED) -DPETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS -c "$(OUTPUT)/src/program.c" -o "$(OUTPUT)/fault-program.o"
	$(EA_PATCHED) -c "$(OUTPUT)/src/alias.c" -o "$(OUTPUT)/alias.o"
	$(EA_C) -c "$(OUTPUT)/src/observed.c" -o "$(OUTPUT)/observed.o"
	$(EA_C) -DPETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS -c "$(OUTPUT)/src/observed.c" -o "$(OUTPUT)/fault-observed.o"
	$(EA_C) -c "$(OUTPUT)/src/checked.c" -o "$(OUTPUT)/checked-registry.o"
	$(EA_C) -DCETTA_CHECKED_EXECUTION_OFF -c "$(OUTPUT)/src/checked.c" -o "$(OUTPUT)/out-registry.o"
	for entry in space:space-landings:space program:program:petta_program alias:alias:space_alias; do \
	    unit=$${entry%%:*}; pair=$${entry#*:}; \
	    $(EA_PATCHED) -DCETTA_CHECKED_EXECUTION_OFF -c "$(OUTPUT)/src/$${pair%:*}.c" -o "$(OUTPUT)/out-$$unit.o" && \
	    $(EA_PATCHED) -DCETTA_CHECKED_EXECUTION_OFF -c "$(OUTPUT)/repaired/src/$${pair#*:}.c" -o "$(OUTPUT)/plain-$$unit.o" && \
	    objcopy --dump-section .text="$(OUTPUT)/$$unit.out.text" "$(OUTPUT)/out-$$unit.o" "$(OUTPUT)/out-$$unit-copy.o" && \
	    objcopy --dump-section .text="$(OUTPUT)/$$unit.base.text" "$(OUTPUT)/plain-$$unit.o" "$(OUTPUT)/plain-$$unit-copy.o" && \
	    cmp "$(OUTPUT)/$$unit.out.text" "$(OUTPUT)/$$unit.base.text" || exit $$?; \
	done
ifeq ($(HE_ADMITTED),1)
	@test "$(words $(EA_EVAL))" = 1
	$(EA_C) -DCETTA_CHECKED_EXECUTION_OFF -E -P src/eval.c -o "$(OUTPUT)/eval-plain.i"
	$(EA_C) -DCETTA_CHECKED_EXECUTION_OFF -E -P "$(OUTPUT)/evaluator/eval.c" -o "$(OUTPUT)/eval-out.i"
	cmp "$(OUTPUT)/eval-plain.i" "$(OUTPUT)/eval-out.i"
	$(EA_C) -DHE_ADMITTED_LINK_FIXTURE -c "$(OUTPUT)/evaluator/eval.c" -o "$(OUTPUT)/admitted-eval.o"
endif
ifeq ($(HE_PREPARED_CHECK),1)
	@test "$(words $(EA_PREPARED))" = 1
	$(EA_C) -c src/prepared_pure_machine.c -o "$(OUTPUT)/plain-prepared.o"
	cmp "$(OUTPUT)/plain-prepared.o" "$(FROZEN)/inputs/$(EA_PREPARED)"
	$(EA_C) -DCETTA_CHECKED_EXECUTION_OFF -E -P src/prepared_pure_machine.c -o "$(OUTPUT)/prepared-base.i"
	$(EA_C) -DCETTA_CHECKED_EXECUTION_OFF -E -P "$(OUTPUT)/src/prepared.c" -o "$(OUTPUT)/prepared-out.i"
	cmp "$(OUTPUT)/prepared-base.i" "$(OUTPUT)/prepared-out.i"
	$(EA_C) -c "$(OUTPUT)/src/prepared.c" -o "$(OUTPUT)/prepared.o"
ifeq ($(HE_PREPARED_ATTEMPTS),1)
	$(EA_C) -DHE_PREPARED_ATTEMPT_NEGATIVE_CONTROLS $(if $(filter 1,$(HE_PREPARED_CENSUS)),-DHE_PREPARED_CENSUS_NEGATIVE_CONTROLS) -c "$(OUTPUT)/src/prepared.c" -o "$(OUTPUT)/prepared-fault.o"
endif
endif
ifeq ($(HE_PREPARED_DELIVERY),1)
	@test "$(words $(EA_OWNED))" = 1
	$(EA_C) -c src/owned_execution.c -o "$(OUTPUT)/plain-owned.o"
	cmp "$(OUTPUT)/plain-owned.o" "$(FROZEN)/inputs/$(EA_OWNED)"
	$(EA_C) -DCETTA_CHECKED_EXECUTION_OFF -E -P src/owned_execution.c -o "$(OUTPUT)/owned-base.i"
	$(EA_C) -DCETTA_CHECKED_EXECUTION_OFF -E -P "$(OUTPUT)/src/owned-delivery.c" -o "$(OUTPUT)/owned-out.i"
	cmp "$(OUTPUT)/owned-base.i" "$(OUTPUT)/owned-out.i"
	$(EA_C) -Wall -Wextra -Werror -c "$(OUTPUT)/src/owned-delivery.c" -o "$(OUTPUT)/owned-delivery.o"
	$(EA_C) -Wall -Wextra -Werror -DHE_PREPARED_DELIVERY_NEGATIVE_CONTROLS -c "$(OUTPUT)/src/owned-delivery.c" -o "$(OUTPUT)/owned-delivery-fault.o"
endif
	$(EA_LINK) -o "$(OUTPUT)/checked" $(EA_CHECKED) $(LDFLAGS)
	ln "$(OUTPUT)/checked" "$(OUTPUT)/checked-guest"
	$(EA_LINK) -o "$(OUTPUT)/out-guest" $(EA_OUT) $(LDFLAGS)
	$(EA_LINK) -o "$(OUTPUT)/fault" $(EA_FAULT) $(LDFLAGS)
	$(EA_C) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/control" "$(EA_SRC)he_equation_check_fixture.c" $(call ea_without_main,$(COMPILED_FROZEN_OBJS)) $(LDFLAGS)
	$(EA_C) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/checked-visit" "$(EA_SRC)he_equation_check_fixture.c" $(call ea_without_main,$(EA_CHECKED)) $(LDFLAGS)
	$(EA_C) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/fault-visit" "$(EA_SRC)he_equation_check_fixture.c" $(call ea_without_main,$(EA_HE_FAULT)) $(LDFLAGS)
	$(EA_C) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/boundary-control" "$(EA_SRC)he_equation_boundary_controls.c" $(call ea_without_main,$(COMPILED_FROZEN_OBJS)) $(LDFLAGS)
	$(EA_C) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/boundary-checked" "$(EA_SRC)he_equation_boundary_controls.c" $(call ea_without_main,$(EA_CHECKED)) $(LDFLAGS)
	$(EA_C) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/boundary-out" "$(EA_SRC)he_equation_boundary_controls.c" $(call ea_without_main,$(EA_OUT)) $(LDFLAGS)

he-admitted-link-controls:
	@test "$(HE_ADMITTED)" = 1
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/admitted-visit" "$(EA_SRC)he_admitted_check_fixture.c" $(call ea_without_main,$(EA_CHECKED)) $(LDFLAGS)
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/admitted-fault" "$(EA_SRC)he_admitted_check_fixture.c" $(call ea_without_main,$(EA_HE_FAULT)) $(LDFLAGS)

he-both-open-link-controls:
	@test "$(HE_ADMITTED)" = 1 && test -f "$(OUTPUT)/admitted-eval.o"
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/both-open-native" "$(EA_SRC)he_both_open_fixture.c" $(call ea_without_main,$(EA_CHECKED)) $(LDFLAGS)

he-prepared-attempt-native:
	@test "$(HE_PREPARED_ATTEMPTS)" = 1 && test -f "$(OUTPUT)/prepared.o"
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/attempt-control" "$(EA_SRC)he_prepared_attempt_fixture.c" $(call ea_without_main,$(COMPILED_FROZEN_OBJS)) $(LDFLAGS)
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -include "$(OUTPUT)/src/prepared-observed-symbols.h" -o "$(OUTPUT)/attempt-observed" "$(EA_SRC)he_prepared_attempt_fixture.c" $(call ea_without_main,$(EA_CHECKED)) $(LDFLAGS)
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -include "$(OUTPUT)/src/prepared-observed-symbols.h" -o "$(OUTPUT)/attempt-fault" "$(EA_SRC)he_prepared_attempt_fixture.c" $(call ea_without_main,$(EA_FAULT)) $(LDFLAGS)

he-prepared-delivery-native:
	@test "$(HE_PREPARED_DELIVERY)" = 1 && test -f "$(OUTPUT)/owned-delivery.o"
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/delivery-control" "$(EA_SRC)he_prepared_delivery_fixture.c" $(call ea_without_main,$(COMPILED_FROZEN_OBJS)) $(LDFLAGS)
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -DHE_PREPARED_DELIVERY_FIXTURE -include "$(OUTPUT)/src/prepared-observed-symbols.h" -include "$(OUTPUT)/src/he-prepared-delivery-port.h" -o "$(OUTPUT)/delivery-observed" "$(EA_SRC)he_prepared_delivery_fixture.c" $(call ea_without_main,$(EA_CHECKED)) $(LDFLAGS)
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -DHE_PREPARED_DELIVERY_FIXTURE -include "$(OUTPUT)/src/prepared-observed-symbols.h" -include "$(OUTPUT)/src/he-prepared-delivery-port.h" -o "$(OUTPUT)/delivery-fault" "$(EA_SRC)he_prepared_delivery_fixture.c" $(call ea_without_main,$(EA_FAULT)) $(LDFLAGS)

he-prepared-census-native:
	@test "$(HE_PREPARED_CENSUS)" = 1 && test -f "$(OUTPUT)/prepared.o"
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/census-control" "$(EA_SRC)he_prepared_census_fixture.c" $(call ea_without_main,$(COMPILED_FROZEN_OBJS)) $(LDFLAGS)
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -DHE_CENSUS_RECEIPT_FIXTURE -include "$(OUTPUT)/src/prepared-observed-symbols.h" -o "$(OUTPUT)/census-observed" "$(EA_SRC)he_prepared_census_fixture.c" $(call ea_without_main,$(EA_CHECKED)) $(LDFLAGS)
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -DHE_CENSUS_RECEIPT_FIXTURE -include "$(OUTPUT)/src/prepared-observed-symbols.h" -o "$(OUTPUT)/census-fault" "$(EA_SRC)he_prepared_census_fixture.c" $(call ea_without_main,$(EA_FAULT)) $(LDFLAGS)

# Relink only the census translation unit of an already checked image.
# RELINK and its src directory are separate from that image and the provider.
.PHONY: he-prepared-census-receipt-relink
he-prepared-census-receipt-relink:
	@test "$(HE_PREPARED_CENSUS)" = 1 && test -f "$(OUTPUT)/prepared.o" && test -n "$(RELINK)" && test "$(OUTPUT)" != "$(RELINK)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(OUTPUT)/src" -iquote "$(CURDIR)/src" -DCETTA_CHECKED_EXECUTION_OFF -E -P "$(RELINK)/src/prepared.c" -o "$(RELINK)/prepared-out.i"
	cmp "$(OUTPUT)/prepared-out.i" "$(RELINK)/prepared-out.i"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(OUTPUT)/src" -iquote "$(CURDIR)/src" -c "$(RELINK)/src/prepared.c" -o "$(RELINK)/prepared.o"
	$(EA_C) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -DHE_CENSUS_RECEIPT_FIXTURE -include "$(OUTPUT)/src/prepared-observed-symbols.h" -o "$(RELINK)/census-observed" "$(EA_SRC)he_prepared_census_fixture.c" $(call ea_without_main,$(subst $(OUTPUT)/prepared.o,$(RELINK)/prepared.o,$(EA_CHECKED))) $(LDFLAGS)

EA_RELINK_CC = $(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(OUTPUT)/src" -iquote "$(CURDIR)/src"
EA_RELINK_SWAP_CONTROL = $(subst $(OUTPUT)/prepared.o,$(RELINK)/prepared.o,$(EA_CHECKED))
EA_RELINK_SWAP = $(subst $(OUTPUT)/space-landings.o,$(RELINK)/space-landings.o,$(EA_RELINK_SWAP_CONTROL))
.PHONY: he-prepared-census-swap-relink
he-prepared-census-swap-relink:
	@test "$(HE_PREPARED_CENSUS)" = 1 && test -f "$(OUTPUT)/prepared.o" && test -n "$(RELINK)" && test "$(OUTPUT)" != "$(RELINK)"
	$(EA_RELINK_CC) -include "$(OUTPUT)/src/space.h" -DCETTA_CHECKED_EXECUTION_OFF -fmacro-prefix-map="$(OUTPUT)/src"=observer-src -E -P "$(OUTPUT)/src/space-landings.c" -o "$(RELINK)/space-control.i"
	$(EA_RELINK_CC) -include "$(OUTPUT)/src/space.h" -DCETTA_CHECKED_EXECUTION_OFF -fmacro-prefix-map="$(RELINK)/src"=observer-src -E -P "$(RELINK)/src/space-landings.c" -o "$(RELINK)/space-disabled.i"
	cmp "$(RELINK)/space-control.i" "$(RELINK)/space-disabled.i"
	$(EA_RELINK_CC) -DCETTA_CHECKED_EXECUTION_OFF -E -P "$(RELINK)/src/prepared.c" -o "$(RELINK)/prepared-out.i"
	cmp "$(OUTPUT)/prepared-out.i" "$(RELINK)/prepared-out.i"
	$(EA_RELINK_CC) -include "$(OUTPUT)/src/space.h" -Wall -Wextra -Werror -Wno-missing-field-initializers -c "$(RELINK)/src/space-landings.c" -o "$(RELINK)/space-landings.o"
	$(EA_RELINK_CC) -c "$(RELINK)/src/prepared.c" -o "$(RELINK)/prepared.o"
	$(EA_LINK) -o "$(RELINK)/cetta" $(EA_RELINK_SWAP) $(LDFLAGS)
	$(EA_LINK) -o "$(RELINK)/cetta-without-writer" $(EA_RELINK_SWAP_CONTROL) $(LDFLAGS)
ifeq ($(SWAP_NOTICE_FAULT),1)
	$(EA_RELINK_CC) -DHE_PREPARED_CENSUS_NEGATIVE_CONTROLS -c "$(RELINK)/src/prepared.c" -o "$(RELINK)/prepared-notice-fault.o"
	$(EA_LINK) -o "$(RELINK)/cetta-with-notice-gaps" $(subst $(RELINK)/prepared.o,$(RELINK)/prepared-notice-fault.o,$(EA_RELINK_SWAP)) $(LDFLAGS)
endif
