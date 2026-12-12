#include <stddef.h>
#include <stdint.h>

int probe_run(void);

#ifdef SELECTOR_PROBE_AARCH64_BARE
/* Arm semihosting for this isolated probe: only diagnostic output and
 * process exit. The test image never reads or writes host files. */
static void report(unsigned long operation, const void *parameter) {
    register unsigned long x0 __asm__("x0") = operation;
    register const void *x1 __asm__("x1") = parameter;
    __asm__ volatile ("hlt #0xf000" : "+r"(x0) : "r"(x1) : "memory");
}

static _Noreturn void done(unsigned long status) {
    const unsigned long args[] = {0x20026u, status};
    report(0x20u, args);
    for (;;)
        __asm__ volatile ("wfe" ::: "memory");
}

_Noreturn void probe_fail(const char *event) {
    report(4u, "FAIL ");
    report(4u, event);
    report(4u, "\n");
    done(1u);
}

void probe_ok(void) {
    report(4u, "PASS 57 typed selectors, both modes, two trials\n");
}

_Noreturn void probe_start(void) {
    done((unsigned long)probe_run());
}

/* A compiler may lower a by-value return record to one of these calls. */
void *memcpy(void *restrict dst, const void *restrict src, size_t count) {
    unsigned char *d = dst;
    const unsigned char *s = src;
    for (size_t i = 0u; i < count; ++i)
        d[i] = s[i];
    return dst;
}

void *memset(void *dst, int value, size_t count) {
    unsigned char *d = dst;
    for (size_t i = 0u; i < count; ++i)
        d[i] = (unsigned char)value;
    return dst;
}
#else
#include <stdio.h>
#include <stdlib.h>

_Noreturn void probe_fail(const char *event) {
    fprintf(stderr, "FAIL %s\n", event);
    exit(1);
}

void probe_ok(void) {
    puts("PASS 57 typed selectors, both modes, two trials");
}

int main(void) {
    return probe_run();
}
#endif
