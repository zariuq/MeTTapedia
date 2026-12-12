/* Source-format adapter for the upstream Micromath snapshot and proof stream.
   Rule execution and challenge admission stay in the upstream checker. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

#include "snapshot.h"
#include "proof-stream.h"
#include "proof-file.h"

typedef struct {
    const char *name;
    size_t arity;
} Format;

static const Format opcodes[] = {
    [PROOF_END] = {"END", 0}, [PROOF_OPAQUE] = {"OPAQUE", 1},
    [PROOF_DEFINE] = {"DEF", 5}, [PROOF_PROJ1] = {"PROJ1", 3},
    [PROOF_PROJ2] = {"PROJ2", 3}, [PROOF_REFL] = {"REFL", 2},
    [PROOF_SUB1] = {"SUB1", 5}, [PROOF_SUB2] = {"SUB2", 5}
};

typedef struct {
    char *line;
    size_t capacity;
    char *name;
    uint64_t args[5];
    size_t count;
} Row;

static bool read_row(FILE *in, Row *row) {
    ssize_t length = getline(&row->line, &row->capacity, in);
    if (length < 0 || (size_t)length != strlen(row->line)) return false;
    char *end = NULL;
    const char *space = " \t\r\n";
    row->name = strtok_r(row->line, space, &end);
    row->count = 0;
    for (char *s; (s = strtok_r(NULL, space, &end)) != NULL;) {
        if (row->count == 5 || *s < '0' || *s > '9') return false;
        char *after;
        errno = 0;
        uintmax_t value = strtoumax(s, &after, 10);
        if (errno || *after || value > UINT64_MAX) return false;
        row->args[row->count++] = (uint64_t)value;
    }
    return row->name != NULL;
}

static bool write_row(const char *name, const uint64_t *args, size_t count) {
    if (fputs(name, stdout) == EOF) return false;
    for (size_t i = 0; i < count; ++i)
        if (printf(" %" PRIu64, args[i]) < 0) return false;
    return putchar('\n') != EOF;
}

static bool snapshot_row(Row *row, const char *name, const uint64_t args[5]) {
    if (!row) return write_row(name, args, 5);
    return read_row(stdin, row) && !strcmp(row->name, name) && row->count == 5 &&
           !memcmp(row->args, args, 5 * sizeof(*args));
}

static bool at_end(FILE *in) {
    return fgetc(in) == EOF && !ferror(in);
}

static bool load_snapshot(const char *path, uint64_t *slots, SnapshotRoles *roles) {
    FILE *f = fopen(path, "rb");
    if (!f) return false;
    unsigned version;
    uint64_t metadata;
    /* Preserve explicitly serialized trailing dummy slots as well. */
    bool ok = fseek(f, 16, SEEK_SET) == 0 && load_thmi(slots, f) &&
              fseek(f, 0, SEEK_SET) == 0 &&
              snapshot_load_prefix(f, &version, roles, &metadata) && version == 4 &&
              snapshot_skip_metadata(f, metadata) && at_end(f);
    return fclose(f) == 0 && ok;
}

static bool snapshot(const char *path, Row *row) {
    uint64_t slots;
    SnapshotRoles roles;
    if (!load_snapshot(path, &slots, &roles)) return false;
    if (!snapshot_row(row, "SNAP", (uint64_t[]){get_last_const(), slots,
                                               roles.truth, roles.falsity, roles.challenge})) return false;
    for (uint64_t slot = 0; slot < slots; ++slot) {
        const ThmBody *t = get_thm(slot);
        if (!snapshot_row(row, "SLOT", (uint64_t[]){slot, t->out, t->f, t->x, t->y})) return false;
    }
    return true;
}

static bool decode(FILE *in) {
    if (!proof_stream_header(in, false)) return false;
    for (;;) {
        int op = fgetc(in);
        if (op < PROOF_END || op > PROOF_SUB2) return false;
        uint64_t args[5];
        for (size_t i = 0; i < opcodes[op].arity; ++i)
            if (!proof_stream_read_number(in, &args[i])) return false;
        if (!write_row(opcodes[op].name, args, opcodes[op].arity)) return false;
        if (op == PROOF_END) return at_end(in);
    }
}

static bool encode(Row *row) {
    if (!proof_stream_header(stdout, true)) return false;
    while (read_row(stdin, row)) {
        int op = PROOF_END;
        while (op <= PROOF_SUB2 && strcmp(row->name, opcodes[op].name)) ++op;
        if (op > PROOF_SUB2 || row->count != opcodes[op].arity ||
            !proof_stream_write(stdout, op, row->args, row->count)) return false;
        if (op == PROOF_END) return at_end(stdin);
    }
    return false;
}

int main(int argc, char **argv) {
    bool ok = false;
    if (argc == 4 && !strcmp(argv[1], "decode")) {
        if (snapshot(argv[2], NULL)) {
            ProofFile proof;
            FILE *in = proof_file_open(&proof, argv[3], false);
            if (in) {
                ok = decode(in);
                if (!proof_file_close(&proof)) ok = false;
            }
        }
    } else if (argc == 4 && !strcmp(argv[1], "observe")) {
        uint64_t slots;
        SnapshotRoles roles;
        if (load_snapshot(argv[2], &slots, &roles)) {
            ProofFile proof;
            FILE *in = proof_file_open(&proof, argv[3], false);
            if (in) {
                ThmBody last;
                ok = proof_stream_replay(in, &last);
                if (!proof_file_close(&proof)) ok = false;
                if (ok) ok = write_row("LAST", (uint64_t[]){last.out, last.f, last.x, last.y}, 4);
            }
        }
    } else if (argc == 3 && !strcmp(argv[1], "encode")) {
        Row row = {0};
        ok = snapshot(argv[2], &row) && encode(&row);
        free(row.line);
    } else {
        fputs("Usage: native_micromath decode TRUSTED.umd INPUT.ump[.zst]\n"
              "       native_micromath observe TRUSTED.umd INPUT.ump[.zst]\n"
              "       native_micromath encode TRUSTED.umd < RETURNED.wire > RETURNED.ump\n", stderr);
        return EXIT_FAILURE;
    }
    if (!ok || fflush(stdout) == EOF) {
        fputs("Micromath conversion refused the input or its trusted snapshot\n", stderr);
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
