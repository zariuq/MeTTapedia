# Use a configured CeTTa build's objects. Do not write to its runtime tree.
FRAME_CONTROL_SRC := $(dir $(lastword $(MAKEFILE_LIST)))check_equation_term_lifetime.c
.PHONY: equation-term-lifetime
equation-term-lifetime:
	@test -n "$(OUTPUT)" && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/equation-term-lifetime" "$(FRAME_CONTROL_SRC)" $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(BRIDGE_DEPS) $(LDFLAGS)
	"$(OUTPUT)/equation-term-lifetime"

