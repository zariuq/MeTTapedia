# Include after the reference Makefile to use the exact same backend objects.
.PHONY: scoped-export-decline
scoped-export-decline: $(CORE_OBJ)
	$(CC) $(TESTFLAGS) -I. $(EXAMPLES)/check_scoped_export_decline.c $(CORE_OBJ) -o $(OUTPUT)/check_scoped_export_decline
	$(OUTPUT)/check_scoped_export_decline

.PHONY: live-guard-rollback
live-guard-rollback: $(CORE_OBJ)
	$(CC) $(TESTFLAGS) -I. $(EXAMPLES)/check_live_guard_rollback.c $(CORE_OBJ) -o $(OUTPUT)/check_live_guard_rollback
	$(OUTPUT)/check_live_guard_rollback
