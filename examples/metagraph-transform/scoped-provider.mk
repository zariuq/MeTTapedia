# Non-installing link targets. The configured CeTTa tree supplies all other objects.
.PHONY: open-cli-original open-cli-candidate open-cli-contract open-cli-objects open-cli-checked open-cli-postings open-cli-owner
TCORE := $(filter native/tcalc/tcalc_core.%,$(CONFIG_BIN_OBJ))
TSPACE := $(filter native/tcalc/tcalc_space.%,$(CONFIG_BIN_OBJ))
TCLI := $(filter native/tcalc/tcalc_cli.%,$(CONFIG_BIN_OBJ))
# Substitute each tested object at the position of its production object.
# Moving the three tcalc objects to the end would also change unrelated code layout.
cli_objects = $(foreach o,$(CONFIG_BIN_OBJ),$(if $(filter $(TCORE),$(o)),$(1),$(if $(filter $(TSPACE),$(o)),$(2),$(if $(filter $(TCLI),$(o)),$(3),$(if $(and $(4),$(filter src/space.%,$(o))),$(4),$(o))))))
SPLIT_OBJ := $(call cli_objects,$(OVERLAY)/core.o,$(OVERLAY)/space.o,$(OVERLAY)/cli.o)
open-cli-objects:
	@printf '%s\n' $(CONFIG_BIN_OBJ) $(BRIDGE_DEPS)
open-cli-owner:
	@printf '%s\n' "$(CESTA)"
.PHONY: open-cli-preprocess
open-cli-preprocess:
	$(CC) $(CPPFLAGS) $(CFLAGS) -E -P -x c -iquote "$(OVERLAY)" -iquote "$(CURDIR)/native/tcalc" - < "$(WRAPPER)"
open-cli-original:
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/cetta-original" $(CONFIG_BIN_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)
open-cli-candidate:
	@test "$(words $(TCORE)) $(words $(TSPACE)) $(words $(TCLI))" = "1 1 1"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/native/tcalc" -c "$(OVERLAY)/tcalc_core.export.c" -o "$(OVERLAY)/core.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/native/tcalc" -c "$(OVERLAY)/tcalc_space.c" -o "$(OVERLAY)/space.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/native/tcalc" -c "$(OVERLAY)/tcalc_cli.c" -o "$(OVERLAY)/cli.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/$(EXE)" $(SPLIT_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)
open-cli-contract:
	$(CC) -I"$(OVERLAY)" $(CPPFLAGS) $(CFLAGS) -Inative/tcalc -o "$(OUTPUT)/provider-test" "$(TESTS)/check_resident_provider_v1.c" "$(OVERLAY)/core.o" $(LDFLAGS)

.PHONY: open-cli-repeat
.PHONY: open-cli-key-price
open-cli-key-price:
	$(CC) -I"$(OVERLAY)" $(CPPFLAGS) $(CFLAGS) -Inative/tcalc -o "$(OUTPUT)/key-$(EXE)" "$(TESTS)/price_canonical_key.c" "$(OVERLAY)/core.o" $(LDFLAGS)

open-cli-repeat:
	$(CC) $(CPPFLAGS) $(CFLAGS) -c "$(TESTS)/repeat_space_profile.c" -o "$(OVERLAY)/repeat.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -Wl,--wrap=cetta_tcalc_space_run_file -o "$(OUTPUT)/repeat-profile" "$(OVERLAY)/repeat.o" $(SPLIT_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)

CHECKED_OBJ := $(call cli_objects,$(OUTPUT)/split/core.o,$(OVERLAY)/bulk.o,$(OUTPUT)/split/cli.o,$(OVERLAY)/substrate.o)
open-cli-checked:
	@test "$(words $(filter src/space.%,$(CONFIG_BIN_OBJ)))" = "1"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OVERLAY)/space.c" -o "$(OVERLAY)/substrate.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/native/tcalc" -c "$(OVERLAY)/tcalc_space.c" -o "$(OVERLAY)/bulk.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/cetta-bulk" $(CHECKED_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -c -o "$(OVERLAY)/fault.o" "$(TESTS)/fault_projection_write.c"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -Wl,--wrap=cetta_tcalc_space_run_file,--wrap=space_add_atom_id,--wrap=space_add_atom_ids_batch,--wrap=realloc -o "$(OUTPUT)/fault" "$(OVERLAY)/fault.o" $(CHECKED_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)

POST_OBJ := $(call cli_objects,$(OUTPUT)/split/core.o,$(OUTPUT)/checked/bulk.o,$(OUTPUT)/split/cli.o,$(OVERLAY)/substrate.o)
open-cli-postings:
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OVERLAY)/space.c" -o "$(OVERLAY)/substrate.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/cetta-postings" $(POST_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o "$(OUTPUT)/membership-postings" "$(TESTS)/check_exact_open_membership.c" "$(OVERLAY)/substrate.o" $(filter-out src/space.%,$(STABLE_OCCURRENCE_TRANSPORT_TEST_LINK_OBJ)) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o "$(OUTPUT)/ordinary-member" "$(TESTS)/measure_exact_membership.c" $(STABLE_OCCURRENCE_TRANSPORT_TEST_LINK_OBJ) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o "$(OUTPUT)/posting-member" "$(TESTS)/measure_exact_membership.c" "$(OVERLAY)/substrate.o" $(filter-out src/space.%,$(STABLE_OCCURRENCE_TRANSPORT_TEST_LINK_OBJ)) $(LDFLAGS)
