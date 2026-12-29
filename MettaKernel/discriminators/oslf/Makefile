# Rebuild the table with CeTTa. The four consumers use ordinary PeTTa
# and can also run individually without either the emitter or a checkout
# of the source presentations.
CETTA ?= cetta
PETTA ?=
CONSUMERS := ../11_two_readings_of_comm.metta ../12_two_spellings_one_process.metta \
             ../13_counting_successor_classes.metta markings.metta
TABLE := measurements.metta

.PHONY: check check-table check-consumers check-refusal refresh

check: check-table check-refusal check-consumers

check-table refresh:
	@set -eu; table=$$(mktemp ./measurements.XXXXXX); \
	trap 'rm -f "$$table"' EXIT; \
	"$(CETTA)" --no-results --lang petta emit.metta > "$$table"; \
	grep -q '^(= (oslf-state ' "$$table"; \
	test "$$(tail -n 1 "$$table")" = '; End of finite observations.'; \
	if [ "$@" = refresh ]; then chmod 644 "$$table"; mv "$$table" "$(TABLE)"; \
	else cmp "$(TABLE)" "$$table"; fi

check-refusal:
	@set -eu; log=$$(mktemp ./refusal.XXXXXX); \
	trap 'rm -f "$$log" "$$log.out"' EXIT; \
	if "$(CETTA)" --no-results --lang petta missing-successor.metta >"$$log.out" 2>"$$log"; then \
		echo 'Accepted an incomplete graph' >&2; exit 1; \
	fi; \
	test ! -s "$$log.out"; \
	grep -q '(sample-unlisted ' "$$log" || { cat "$$log" >&2; exit 1; }

check-consumers:
	@set -eu; for program in $(CONSUMERS); do \
		echo "$$program"; \
		if [ -n "$(PETTA)" ]; then "$(PETTA)" "$(CURDIR)/$$program" --silent; \
		else "$(CETTA)" --lang petta --quiet "$$program"; fi; \
	done
