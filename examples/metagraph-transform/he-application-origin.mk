ORIGIN_INPUTS = $(patsubst $(CURDIR)/%,%,$(CONFIG_BIN_OBJ) $(BRIDGE_DEPS))
HE_FROZEN = $(addprefix $(FROZEN)/inputs/,$(ORIGIN_INPUTS))
HE_SPACE = $(filter src/space.%,$(CONFIG_BIN_OBJ))
.PHONY: he-origin-observer he-origin-inputs he-equation-check-pair he-equation-check-guest
he-origin-inputs:
	@printf '%s\n' $(ORIGIN_INPUTS)
he-origin-observer:
	@test "$(words $(HE_SPACE))" = 1 && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/space.c -o "$(OUTPUT)/plain-space.o"
	cmp "$(OUTPUT)/plain-space.o" "$(FROZEN)/inputs/$(HE_SPACE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/space.c" -o "$(OUTPUT)/space.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/observer" $(subst $(FROZEN)/inputs/$(HE_SPACE),$(OUTPUT)/space.o,$(HE_FROZEN)) $(LDFLAGS)


HE_CUT_FIXTURE := $(dir $(lastword $(MAKEFILE_LIST)))he_member_visit_cut.c
HE_CUT_OBJ = $(filter-out $(FROZEN)/inputs/src/main.%,$(HE_FROZEN))
.PHONY: he-origin-member-cuts
he-origin-member-cuts:
	@test -d "$(OUTPUT)" && test -f "$(MEMBERS)/inputs.sha256"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/cut-control" "$(HE_CUT_FIXTURE)" $(HE_CUT_OBJ) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/cut-observed" "$(HE_CUT_FIXTURE)" $(subst $(FROZEN)/inputs/$(HE_SPACE),$(MEMBERS)/space.o,$(HE_CUT_OBJ)) $(LDFLAGS)

HE_CHECK_FIXTURE := $(dir $(lastword $(MAKEFILE_LIST)))he_equation_check_fixture.c
he-equation-check-pair:
	@test "$(words $(HE_SPACE))" = 1 && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/space.c -o "$(OUTPUT)/plain-space.o"
	cmp "$(OUTPUT)/plain-space.o" "$(FROZEN)/inputs/$(HE_SPACE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/space.c" -o "$(OUTPUT)/space.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/control" "$(HE_CHECK_FIXTURE)" $(HE_CUT_OBJ) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/observer" "$(HE_CHECK_FIXTURE)" $(subst $(FROZEN)/inputs/$(HE_SPACE),$(OUTPUT)/space.o,$(HE_CUT_OBJ)) $(LDFLAGS)

he-equation-check-guest:
	@test -f "$(OUTPUT)/space.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/guest-observer" $(subst $(FROZEN)/inputs/$(HE_SPACE),$(OUTPUT)/space.o,$(HE_FROZEN)) $(LDFLAGS)

HE_REGISTRY = $(filter src/checked.%,$(CONFIG_BIN_OBJ))
HE_BOUNDARY_FIXTURE := $(dir $(lastword $(MAKEFILE_LIST)))he_equation_boundary_controls.c
HE_PRIVATE_CHECKED = $(subst $(FROZEN)/inputs/$(HE_REGISTRY),$(OUTPUT)/checked-registry.o,$(subst $(FROZEN)/inputs/$(HE_SPACE),$(OUTPUT)/checked-space.o,$(HE_FROZEN)))
HE_PRIVATE_OUT = $(subst $(FROZEN)/inputs/$(HE_REGISTRY),$(OUTPUT)/out-registry.o,$(subst $(FROZEN)/inputs/$(HE_SPACE),$(OUTPUT)/out-space.o,$(HE_FROZEN)))
HE_PRIVATE_FAULT = $(subst $(OUTPUT)/checked-space.o,$(OUTPUT)/fault-space.o,$(HE_PRIVATE_CHECKED))
.PHONY: he-checked-tool he-checked-visit he-checked-boundary
he-checked-tool:
	@printf '%s\n' "$(CESTA)"

he-checked-visit:
	@test "$(words $(HE_SPACE))" = 1 && test "$(words $(HE_REGISTRY))" = 1
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/space.c -o "$(OUTPUT)/plain-space.o"
	cmp "$(OUTPUT)/plain-space.o" "$(FROZEN)/inputs/$(HE_SPACE)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/checked.c -o "$(OUTPUT)/plain-registry.o"
	cmp "$(OUTPUT)/plain-registry.o" "$(FROZEN)/inputs/$(HE_REGISTRY)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -Wno-missing-field-initializers -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/space.c" -o "$(OUTPUT)/checked-space.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -Wno-missing-field-initializers -DHE_EQUATION_CHECK_NEGATIVE_CONTROLS -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/space.c" -o "$(OUTPUT)/fault-space.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -iquote "$(CURDIR)/src" -c "$(OUTPUT)/src/space.c" -o "$(OUTPUT)/out-space.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c "$(OUTPUT)/src/checked.c" -o "$(OUTPUT)/checked-registry.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -c "$(OUTPUT)/src/checked.c" -o "$(OUTPUT)/out-registry.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/control" "$(HE_CHECK_FIXTURE)" $(HE_CUT_OBJ) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/checked-visit" "$(HE_CHECK_FIXTURE)" $(filter-out $(FROZEN)/inputs/src/main.%,$(HE_PRIVATE_CHECKED)) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/fault-visit" "$(HE_CHECK_FIXTURE)" $(filter-out $(FROZEN)/inputs/src/main.%,$(HE_PRIVATE_FAULT)) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/checked-guest" $(HE_PRIVATE_CHECKED) $(LDFLAGS)
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/out-guest" $(HE_PRIVATE_OUT) $(LDFLAGS)

he-checked-boundary:
	@test -f "$(OUTPUT)/checked-space.o" && test -f "$(OUTPUT)/out-space.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/boundary-control" "$(HE_BOUNDARY_FIXTURE)" $(HE_CUT_OBJ) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/boundary-checked" "$(HE_BOUNDARY_FIXTURE)" $(filter-out $(FROZEN)/inputs/src/main.%,$(HE_PRIVATE_CHECKED)) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/boundary-out" "$(HE_BOUNDARY_FIXTURE)" $(filter-out $(FROZEN)/inputs/src/main.%,$(HE_PRIVATE_OUT)) $(LDFLAGS)

HE_PREPARED = $(filter src/prepared_pure_machine.%,$(CONFIG_BIN_OBJ))
.PHONY: he-prepared-origin-observer
he-prepared-origin-observer:
	@test "$(words $(HE_PREPARED))" = 1 && test -d "$(OUTPUT)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c src/prepared_pure_machine.c -o "$(OUTPUT)/plain-prepared.o"
	cmp "$(OUTPUT)/plain-prepared.o" "$(FROZEN)/inputs/$(HE_PREPARED)"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -c "$(OUTPUT)/prepared_pure_machine.c" -o "$(OUTPUT)/prepared.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/observer" $(subst $(FROZEN)/inputs/$(HE_PREPARED),$(OUTPUT)/prepared.o,$(HE_FROZEN)) $(LDFLAGS)

.PHONY: he-prepared-trail-compiled-out
he-prepared-trail-compiled-out:
	$(CC) $(CPPFLAGS) $(CFLAGS) -DCETTA_CHECKED_EXECUTION_OFF -E -P src/prepared_pure_machine.c -o "$(OUTPUT)/prepared-base.i"
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -DCETTA_CHECKED_EXECUTION_OFF -E -P "$(OUTPUT)/prepared_pure_machine.c" -o "$(OUTPUT)/prepared-out.i"
	cmp "$(OUTPUT)/prepared-base.i" "$(OUTPUT)/prepared-out.i"

.PHONY: he-prepared-trail-fault
he-prepared-trail-fault:
	$(CC) $(CPPFLAGS) $(CFLAGS) -iquote "$(CURDIR)/src" -DCETTA_PREPARED_TRAIL_NEGATIVE_CONTROL -c "$(OUTPUT)/prepared_pure_machine.c" -o "$(OUTPUT)/prepared-fault.o"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/observer-fault" $(subst $(FROZEN)/inputs/$(HE_PREPARED),$(OUTPUT)/prepared-fault.o,$(HE_FROZEN)) $(LDFLAGS)

HE_TRAIL_FIXTURE := $(dir $(lastword $(MAKEFILE_LIST)))he_prepared_trail_fixture.c
.PHONY: he-prepared-trail-fixture
he-prepared-trail-fixture:
	@test -f "$(OUTPUT)/prepared.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/trail-control" "$(HE_TRAIL_FIXTURE)" $(HE_CUT_OBJ) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -Wall -Wextra -Werror -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/trail-observed" "$(HE_TRAIL_FIXTURE)" $(subst $(FROZEN)/inputs/$(HE_PREPARED),$(OUTPUT)/prepared.o,$(HE_CUT_OBJ)) $(LDFLAGS)

.PHONY: he-prepared-trail-regression
he-prepared-trail-regression:
	@test -f "$(OUTPUT)/prepared.o"
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/producer-control" tests/test_prepared_pure_answer_producer.c $(HE_CUT_OBJ) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -UNDEBUG $(CETTA_EXPORT_LDFLAGS) -o "$(OUTPUT)/producer-observed" tests/test_prepared_pure_answer_producer.c $(subst $(FROZEN)/inputs/$(HE_PREPARED),$(OUTPUT)/prepared.o,$(HE_CUT_OBJ)) $(LDFLAGS)
