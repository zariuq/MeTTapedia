# Build an observer and its control outside CeTTa, using the same linked units.
ORIGIN_MACHINE = $(filter src/petta_search_machine.%,$(CONFIG_BIN_OBJ))
ORIGIN_OPEN = $(filter src/open_equation_machine.%,$(CONFIG_BIN_OBJ))
ORIGIN_INPUTS = $(patsubst $(CURDIR)/%,%,$(CONFIG_BIN_OBJ) $(BRIDGE_DEPS))
FROZEN_OBJS = $(addprefix $(OUTPUT)/inputs/,$(ORIGIN_INPUTS))
OBSERVED_OBJS = $(subst $(OUTPUT)/inputs/$(ORIGIN_OPEN),$(OUTPUT)/open.o,$(subst $(OUTPUT)/inputs/$(ORIGIN_MACHINE),$(OUTPUT)/observed.o,$(FROZEN_OBJS)))
.PHONY: application-objects application-observer open-application-observer open-observer-input compiled-open-observer
application-objects:
	@printf '%s\n' $(ORIGIN_INPUTS)
application-observer:
	@test "$(words $(ORIGIN_MACHINE))" = 1 && test "$(words $(ORIGIN_OPEN))" = 1 && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/petta_search_machine.c -o "$(OUTPUT)/plain-machine.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/open_equation_machine.c -o "$(OUTPUT)/plain-open.o"
	cmp "$(OUTPUT)/plain-machine.o" "$(OUTPUT)/inputs/$(ORIGIN_MACHINE)"
	cmp "$(OUTPUT)/plain-open.o" "$(OUTPUT)/inputs/$(ORIGIN_OPEN)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/observed.c" -o "$(OUTPUT)/observed.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/open.c" -o "$(OUTPUT)/open.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/control" $(FROZEN_OBJS) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/observer" $(OBSERVED_OBJS) $(LDFLAGS)

# The open-retry fixture measures the ordinary search path only. No
# replacement of the compiled open-equation tier is needed for it.
OPEN_OBSERVED_OBJS = $(subst $(OUTPUT)/inputs/$(ORIGIN_MACHINE),$(OUTPUT)/observed.o,$(FROZEN_OBJS))
open-observer-input:
	@test -f "$(INPUT_SOURCE)" && test -d "$(OUTPUT)/inputs" && test -n "$(INPUT_OBJECT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c "$(INPUT_SOURCE)" -o "$(OUTPUT)/inputs/$(INPUT_OBJECT)"
open-application-observer:
	@test "$(words $(ORIGIN_MACHINE))" = 1 && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/petta_search_machine.c -o "$(OUTPUT)/plain-machine.o"
	cmp "$(OUTPUT)/plain-machine.o" "$(OUTPUT)/inputs/$(ORIGIN_MACHINE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/observed.c" -o "$(OUTPUT)/observed.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/control" $(FROZEN_OBJS) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/observer" $(OPEN_OBSERVED_OBJS) $(LDFLAGS)

# Reuse the qualified private link. Both original units still have to
# match this build before the two observed units can replace them.
COMPILED_FROZEN_OBJS = $(addprefix $(FROZEN)/inputs/,$(ORIGIN_INPUTS))
COMPILED_OBSERVED_OBJS = $(subst $(FROZEN)/inputs/$(ORIGIN_OPEN),$(OUTPUT)/open.o,$(subst $(FROZEN)/inputs/$(ORIGIN_MACHINE),$(OUTPUT)/observed.o,$(COMPILED_FROZEN_OBJS)))
compiled-open-observer:
	@test "$(words $(ORIGIN_MACHINE))" = 1 && test "$(words $(ORIGIN_OPEN))" = 1 && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/petta_search_machine.c -o "$(OUTPUT)/plain-machine.o"
	cmp "$(OUTPUT)/plain-machine.o" "$(FROZEN)/inputs/$(ORIGIN_MACHINE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/open_equation_machine.c -o "$(OUTPUT)/plain-open.o"
	cmp "$(OUTPUT)/plain-open.o" "$(FROZEN)/inputs/$(ORIGIN_OPEN)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/open.c" -o "$(OUTPUT)/open.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/observed.c" -o "$(OUTPUT)/observed.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/observer" $(COMPILED_OBSERVED_OBJS) $(LDFLAGS)

PETTA_CHECK_REGISTRY = $(filter src/checked.%,$(CONFIG_BIN_OBJ))
PETTA_CHECK_OBJS = $(subst $(FROZEN)/inputs/$(PETTA_CHECK_REGISTRY),$(OUTPUT)/checked-registry.o,$(COMPILED_OBSERVED_OBJS))
.PHONY: petta-checked-tool petta-checked-observer
petta-checked-tool:
	@printf '%s\n' "$(CESTA)"
petta-checked-observer:
	@test "$(words $(ORIGIN_MACHINE))" = 1 && test "$(words $(ORIGIN_OPEN))" = 1 && test "$(words $(PETTA_CHECK_REGISTRY))" = 1
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/petta_search_machine.c -o "$(OUTPUT)/plain-machine.o"
	cmp "$(OUTPUT)/plain-machine.o" "$(FROZEN)/inputs/$(ORIGIN_MACHINE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/open_equation_machine.c -o "$(OUTPUT)/plain-open.o"
	cmp "$(OUTPUT)/plain-open.o" "$(FROZEN)/inputs/$(ORIGIN_OPEN)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/checked.c -o "$(OUTPUT)/plain-registry.o"
	cmp "$(OUTPUT)/plain-registry.o" "$(FROZEN)/inputs/$(PETTA_CHECK_REGISTRY)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c "$(OUTPUT)/src/checked.c" -o "$(OUTPUT)/checked-registry.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/observed.c" -o "$(OUTPUT)/observed.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/open.c" -o "$(OUTPUT)/open.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPETTA_COMPILED_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/open.c" -o "$(OUTPUT)/fault-open.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/checked" $(PETTA_CHECK_OBJS) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/fault" $(subst $(OUTPUT)/open.o,$(OUTPUT)/fault-open.o,$(PETTA_CHECK_OBJS)) $(LDFLAGS)

PETTA_ORDINARY_CHECK_OBJS = $(subst $(FROZEN)/inputs/$(PETTA_CHECK_REGISTRY),$(OUTPUT)/checked-registry.o,$(subst $(FROZEN)/inputs/$(ORIGIN_MACHINE),$(OUTPUT)/ordinary.o,$(COMPILED_FROZEN_OBJS)))
.PHONY: petta-ordinary-checked
petta-ordinary-checked:
	@test "$(words $(ORIGIN_MACHINE))" = 1 && test "$(words $(PETTA_CHECK_REGISTRY))" = 1
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/petta_search_machine.c -o "$(OUTPUT)/plain-machine.o"
	cmp "$(OUTPUT)/plain-machine.o" "$(FROZEN)/inputs/$(ORIGIN_MACHINE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/checked.c -o "$(OUTPUT)/plain-registry.o"
	cmp "$(OUTPUT)/plain-registry.o" "$(FROZEN)/inputs/$(PETTA_CHECK_REGISTRY)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c "$(OUTPUT)/src/checked.c" -o "$(OUTPUT)/checked-registry.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/ordinary.c" -o "$(OUTPUT)/ordinary.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/ordinary.c" -o "$(OUTPUT)/fault-ordinary.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/ordinary.c" -o "$(OUTPUT)/out-ordinary.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -c src/petta_search_machine.c -o "$(OUTPUT)/out-plain.o"
	objcopy --dump-section .text="$(OUTPUT)/out-plain.text" "$(OUTPUT)/out-plain.o"
	objcopy --dump-section .text="$(OUTPUT)/out-ordinary.text" "$(OUTPUT)/out-ordinary.o"
	cmp "$(OUTPUT)/out-plain.text" "$(OUTPUT)/out-ordinary.text"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/checked" $(PETTA_ORDINARY_CHECK_OBJS) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/fault" $(subst $(OUTPUT)/ordinary.o,$(OUTPUT)/fault-ordinary.o,$(PETTA_ORDINARY_CHECK_OBJS)) $(LDFLAGS)

PETTA_CHECK_PROGRAM = $(filter src/petta_program.%,$(CONFIG_BIN_OBJ))
PETTA_CHECK_ALIAS = $(filter src/space_alias.%,$(CONFIG_BIN_OBJ))
PETTA_CHECK_SPACE = $(filter src/space.%,$(CONFIG_BIN_OBJ))
PETTA_CARRIED_SPACE_OBJECT ?= $(FROZEN)/inputs/$(PETTA_CHECK_SPACE)
.PHONY: petta-carried-occurrence-copy-control
petta-carried-occurrence-copy-control:
	@test "$(words $(PETTA_CHECK_SPACE))" = 1 && test -f "$(PETTA_CARRIED_COPY_SOURCE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -UNDEBUG -iquote "$(CURDIR)/src" -c "$(PETTA_CARRIED_COPY_SOURCE)" -o "$(OUTPUT)/carried-copy-control.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/carried-copy-control" "$(OUTPUT)/carried-copy-control.o" $(filter-out $(FROZEN)/inputs/src/main.%,$(subst $(FROZEN)/inputs/$(PETTA_CHECK_SPACE),$(PETTA_CARRIED_SPACE_OBJECT),$(COMPILED_FROZEN_OBJS))) $(LDFLAGS)

PEO_ALIAS_PROVIDER ?= dynamic
ifeq ($(PEO_ALIAS_PROVIDER),linked)
PETTA_ALIAS_PROVIDER_LINK = $(OUTPUT)/alias-reference.o
endif
PETTA_RETAINED_LINK = $(subst $(FROZEN)/inputs/$(PETTA_CHECK_SPACE),$(OUTPUT)/space-landings.o,$(subst $(FROZEN)/inputs/$(PETTA_CHECK_PROGRAM),$(OUTPUT)/program.o,$(subst $(FROZEN)/inputs/$(PETTA_CHECK_ALIAS),$(OUTPUT)/alias.o,$1))) $(OUTPUT)/retained-book.o $(OUTPUT)/alias-origin.o $(PETTA_ALIAS_PROVIDER_LINK)
PETTA_RETAINED_FAULT = $(subst $(OUTPUT)/alias-reference.o,$(OUTPUT)/fault-alias-reference.o,$(subst $(OUTPUT)/program.o,$(OUTPUT)/fault-program.o,$(subst $(OUTPUT)/alias-origin.o,$(OUTPUT)/fault-alias-origin.o,$1)))
PETTA_WITHOUT_ALIAS = $(filter-out $(OUTPUT)/alias-reference.o,$(subst $(OUTPUT)/alias-origin.o,$(OUTPUT)/unavailable-alias-origin.o,$1))
PETTA_RET_CHECK_OBJS = $(call PETTA_RETAINED_LINK,$(PETTA_ORDINARY_CHECK_OBJS))
PETTA_ALIAS_CONTROL_OBJS = $(filter-out $(FROZEN)/inputs/src/main.%,$(PETTA_RET_CHECK_OBJS))
.PHONY: petta-retained-checked petta-alias-overlay-controls petta-alias-reference-probe
petta-alias-reference-probe:
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -UNDEBUG -iquote "$(CURDIR)/src" -o "$(OUTPUT)/alias-reference-control" "$(ALIAS_REFERENCE_CONTROL)"
	"$(OUTPUT)/alias-reference-control"

petta-alias-overlay-controls:
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -UNDEBUG -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta_alias_overlay_control.c" -o "$(OUTPUT)/alias-overlay-control.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/alias-overlay-control" "$(OUTPUT)/alias-overlay-control.o" $(PETTA_ALIAS_CONTROL_OBJS) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/fault-alias-overlay-control" "$(OUTPUT)/alias-overlay-control.o" $(call PETTA_RETAINED_FAULT,$(PETTA_ALIAS_CONTROL_OBJS)) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -UNDEBUG -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta_alias_mask_cache_control.c" -o "$(OUTPUT)/alias-mask-cache-control.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/alias-mask-cache-control" "$(OUTPUT)/alias-mask-cache-control.o" $(PETTA_ALIAS_CONTROL_OBJS) $(LDFLAGS)

petta-retained-checked:
	@test "$(words $(ORIGIN_MACHINE))" = 1 && test "$(words $(PETTA_CHECK_REGISTRY))" = 1 && test "$(words $(PETTA_CHECK_PROGRAM))" = 1 && test "$(words $(PETTA_CHECK_ALIAS))" = 1 && test "$(words $(PETTA_CHECK_SPACE))" = 1
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/petta_search_machine.c -o "$(OUTPUT)/plain-machine.o"
	cmp "$(OUTPUT)/plain-machine.o" "$(FROZEN)/inputs/$(ORIGIN_MACHINE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/checked.c -o "$(OUTPUT)/plain-registry.o"
	cmp "$(OUTPUT)/plain-registry.o" "$(FROZEN)/inputs/$(PETTA_CHECK_REGISTRY)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/petta_program.c -o "$(OUTPUT)/plain-program.o"
	cmp "$(OUTPUT)/plain-program.o" "$(FROZEN)/inputs/$(PETTA_CHECK_PROGRAM)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/space_alias.c -o "$(OUTPUT)/plain-alias.o"
	cmp "$(OUTPUT)/plain-alias.o" "$(FROZEN)/inputs/$(PETTA_CHECK_ALIAS)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c "$(OUTPUT)/src/checked.c" -o "$(OUTPUT)/checked-registry.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta-retained-opening-book.c" -o "$(OUTPUT)/retained-book.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -UNDEBUG -iquote "$(CURDIR)/src" "$(OUTPUT)/src/petta_retained_book_control.c" "$(OUTPUT)/retained-book.o" -o "$(OUTPUT)/retained-book-control" $(LDFLAGS)
	"$(OUTPUT)/retained-book-control"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/program.c" -o "$(OUTPUT)/program.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/program.c" -o "$(OUTPUT)/fault-program.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/alias.c" -o "$(OUTPUT)/alias.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/space-landings.c" -o "$(OUTPUT)/space-landings.o"
ifeq ($(PEO_ALIAS_PROVIDER),linked)
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -DPEO_LINKED_ALIAS_PROVIDER -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta-alias-origin-entry.c" -o "$(OUTPUT)/alias-origin.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -DPEO_LINKED_ALIAS_PROVIDER -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta-alias-origin-entry.c" -o "$(OUTPUT)/fault-alias-origin.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -DPEO_LINKED_ALIAS_PROVIDER -DPEO_ALIAS_PROVIDER_UNAVAILABLE -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta-alias-origin-entry.c" -o "$(OUTPUT)/unavailable-alias-origin.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta-alias-origin.c" -o "$(OUTPUT)/alias-reference.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -DPETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta-alias-origin.c" -o "$(OUTPUT)/fault-alias-reference.o"
else
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta-alias-origin-entry.c" -o "$(OUTPUT)/alias-origin.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -DPEO_ALIAS_FAULT_SIDECAR -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/petta-alias-origin-entry.c" -o "$(OUTPUT)/fault-alias-origin.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -fPIC -fvisibility=hidden -shared -iquote "$(CURDIR)/src" "$(OUTPUT)/src/petta-alias-origin.c" -o "$(OUTPUT)/alias-origin.so"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -DPETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS -fPIC -fvisibility=hidden -shared -iquote "$(CURDIR)/src" "$(OUTPUT)/src/petta-alias-origin.c" -o "$(OUTPUT)/fault-alias-origin.so"
endif
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/alias.c" -o "$(OUTPUT)/out-alias.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -c src/space_alias.c -o "$(OUTPUT)/out-plain-alias.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/space-landings.c" -o "$(OUTPUT)/out-space.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -c src/space.c -o "$(OUTPUT)/out-plain-space.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/ordinary.c" -o "$(OUTPUT)/ordinary.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/ordinary.c" -o "$(OUTPUT)/fault-ordinary.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/program.c" -o "$(OUTPUT)/out-program.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -c src/petta_program.c -o "$(OUTPUT)/out-plain-program.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/ordinary.c" -o "$(OUTPUT)/out-ordinary.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -c src/petta_search_machine.c -o "$(OUTPUT)/out-plain.o"
	objcopy --dump-section .text="$(OUTPUT)/out-plain-program.text" "$(OUTPUT)/out-plain-program.o"
	objcopy --dump-section .text="$(OUTPUT)/out-program.text" "$(OUTPUT)/out-program.o"
	objcopy --dump-section .text="$(OUTPUT)/out-plain.text" "$(OUTPUT)/out-plain.o"
	objcopy --dump-section .text="$(OUTPUT)/out-ordinary.text" "$(OUTPUT)/out-ordinary.o"
	objcopy --dump-section .text="$(OUTPUT)/out-alias.text" "$(OUTPUT)/out-alias.o"
	objcopy --dump-section .text="$(OUTPUT)/out-plain-alias.text" "$(OUTPUT)/out-plain-alias.o"
	objcopy --dump-section .text="$(OUTPUT)/out-space.text" "$(OUTPUT)/out-space.o"
	objcopy --dump-section .text="$(OUTPUT)/out-plain-space.text" "$(OUTPUT)/out-plain-space.o"
	cmp "$(OUTPUT)/out-plain-program.text" "$(OUTPUT)/out-program.text"
	cmp "$(OUTPUT)/out-plain.text" "$(OUTPUT)/out-ordinary.text"
	cmp "$(OUTPUT)/out-plain-alias.text" "$(OUTPUT)/out-alias.text"
	cmp "$(OUTPUT)/out-plain-space.text" "$(OUTPUT)/out-space.text"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/checked" $(PETTA_RET_CHECK_OBJS) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/fault" $(call PETTA_RETAINED_FAULT,$(subst $(OUTPUT)/ordinary.o,$(OUTPUT)/fault-ordinary.o,$(PETTA_RET_CHECK_OBJS))) $(LDFLAGS)
ifeq ($(PEO_ALIAS_PROVIDER),linked)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/without-alias-provider" $(call PETTA_WITHOUT_ALIAS,$(PETTA_RET_CHECK_OBJS)) $(LDFLAGS)
endif
	$(MAKE) --no-print-directory -s -f Makefile -f "$(lastword $(MAKEFILE_LIST))" FROZEN="$(FROZEN)" OUTPUT="$(OUTPUT)" petta-alias-overlay-controls

PETTA_COMPACT_OBJS = $(subst $(OUTPUT)/open.o,$(OUTPUT)/audited-open.o,$(PETTA_CHECK_OBJS)) $(OUTPUT)/stock-open.o $(OUTPUT)/tail.o
PETTA_SELECTOR ?= assembly
.PHONY: petta-selector-layout-probe
petta-selector-layout-probe:
	$(CC) $(CPPFLAGS) $(CFLAGS) "$(ABI_PROBE)/layouts.c" -o "$(ABI_PROBE)/provider-layout"
ifeq ($(COMPACT_REUSE_ORDINARY),1)
PETTA_COMPACT_LINK = $(call PETTA_RETAINED_LINK,$(PETTA_COMPACT_OBJS))
PETTA_COMPACT_FAULT = $(call PETTA_RETAINED_FAULT,$(subst $(OUTPUT)/observed.o,$(OUTPUT)/fault-observed.o,$(PETTA_COMPACT_LINK)))
else
PETTA_COMPACT_LINK = $(PETTA_COMPACT_OBJS)
PETTA_COMPACT_FAULT = $(PETTA_COMPACT_LINK)
endif
.PHONY: petta-compact-checked petta-compact-check-out
petta-compact-check-out:
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -c src/petta_search_machine.c -o "$(OUTPUT)/out-plain.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/observed.c" -o "$(OUTPUT)/out-ordinary.o"
	objcopy --dump-section .text="$(OUTPUT)/out-plain.text" "$(OUTPUT)/out-plain.o" "$(OUTPUT)/out-plain-dump.o"
	objcopy --dump-section .text="$(OUTPUT)/out-ordinary.text" "$(OUTPUT)/out-ordinary.o" "$(OUTPUT)/out-ordinary-dump.o"
	cmp "$(OUTPUT)/out-plain.text" "$(OUTPUT)/out-ordinary.text"

petta-compact-checked:
	@test "$(words $(ORIGIN_MACHINE))" = 1 && test "$(words $(ORIGIN_OPEN))" = 1 && test "$(words $(PETTA_CHECK_REGISTRY))" = 1
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/petta_search_machine.c -o "$(OUTPUT)/plain-machine.o"
	cmp "$(OUTPUT)/plain-machine.o" "$(FROZEN)/inputs/$(ORIGIN_MACHINE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/open_equation_machine.c -o "$(OUTPUT)/plain-open.o"
	cmp "$(OUTPUT)/plain-open.o" "$(FROZEN)/inputs/$(ORIGIN_OPEN)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/checked.c -o "$(OUTPUT)/plain-registry.o"
	cmp "$(OUTPUT)/plain-registry.o" "$(FROZEN)/inputs/$(PETTA_CHECK_REGISTRY)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c "$(OUTPUT)/src/checked.c" -o "$(OUTPUT)/checked-registry.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/observed.c" -o "$(OUTPUT)/observed.o"
ifeq ($(COMPACT_REUSE_ORDINARY),1)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/observed.c" -o "$(OUTPUT)/fault-observed.o"
endif
ifeq ($(PETTA_SELECTOR),typed)
	$(CC) $(CPPFLAGS) $(CFLAGS) -include "$(OUTPUT)/src/stock-bindings.h" -c src/open_equation_machine.c -o "$(OUTPUT)/stock-open.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -include "$(OUTPUT)/src/audited-bindings.h" -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/open.c" -o "$(OUTPUT)/audited-open.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -include "$(OUTPUT)/src/audited-bindings.h" -DPETTA_COMPILED_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/open.c" -o "$(OUTPUT)/audited-fault-open.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/selector.c" -o "$(OUTPUT)/tail.o"
else
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/open.c" -o "$(OUTPUT)/open.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPETTA_COMPILED_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/open.c" -o "$(OUTPUT)/fault-open.o"
	$(CC) -c "$(OUTPUT)/src/tail.S" -o "$(OUTPUT)/tail.o"
	objcopy --redefine-syms "$(OUTPUT)/stock.symbols" "$(OUTPUT)/plain-open.o" "$(OUTPUT)/stock-open.o"
	objcopy --redefine-syms "$(OUTPUT)/audited.symbols" "$(OUTPUT)/open.o" "$(OUTPUT)/audited-open.o"
	objcopy --redefine-syms "$(OUTPUT)/audited.symbols" "$(OUTPUT)/fault-open.o" "$(OUTPUT)/audited-fault-open.o"
endif
	objcopy --dump-section .text="$(OUTPUT)/stock.text" "$(OUTPUT)/plain-open.o" "$(OUTPUT)/stock-dump-copy.o"
	objcopy --dump-section .text="$(OUTPUT)/stock-entry.text" "$(OUTPUT)/stock-open.o" "$(OUTPUT)/entry-dump-copy.o"
	cmp "$(OUTPUT)/stock.text" "$(OUTPUT)/stock-entry.text"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/checked" $(PETTA_COMPACT_LINK) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/fault" $(subst $(OUTPUT)/audited-open.o,$(OUTPUT)/audited-fault-open.o,$(PETTA_COMPACT_FAULT)) $(LDFLAGS)
ifeq ($(PEO_ALIAS_PROVIDER),linked)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/without-alias-provider" $(call PETTA_WITHOUT_ALIAS,$(PETTA_COMPACT_LINK)) $(LDFLAGS)
endif
