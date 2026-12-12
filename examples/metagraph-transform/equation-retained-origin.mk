EQUATION_RETRY_CONTROL := $(dir $(lastword $(MAKEFILE_LIST)))check_equation_retained_origin.c
EQUATION_POSITIONAL_CONTROL := $(dir $(lastword $(MAKEFILE_LIST)))check_equation_positional_receipts.c
.PHONY: equation-retained-origin
equation-retained-origin:
	@test -n "$(OUTPUT)" && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/equation-retained-origin" "$(EQUATION_RETRY_CONTROL)" $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(BRIDGE_DEPS) $(LDFLAGS)
	"$(OUTPUT)/equation-retained-origin"

.PHONY: equation-positional-receipts
equation-positional-receipts:
	@test -n "$(OUTPUT)" && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/equation-positional-receipts" "$(EQUATION_POSITIONAL_CONTROL)" $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(BRIDGE_DEPS) $(LDFLAGS)
