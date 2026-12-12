EQUATION_VISIT_CONTROL := $(dir $(lastword $(MAKEFILE_LIST)))check_equation_index_visits.c
.PHONY: equation-index-visits
equation-index-visits:
	@test -n "$(OUTPUT)" && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/equation-index-visits" "$(EQUATION_VISIT_CONTROL)" $(filter-out src/main.%,$(CONFIG_BIN_OBJ)) $(BRIDGE_DEPS) $(LDFLAGS)
