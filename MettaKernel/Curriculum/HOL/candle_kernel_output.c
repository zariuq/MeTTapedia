/* Capture Candle's kernel_ffi event separately from every ordinary REPL write. */
#include <errno.h>
#include <limits.h>
#include <stdbool.h>
#include <stdlib.h>
#include <unistd.h>

void __wrap_ffikernel_ffi(unsigned char *bytes, long len, unsigned char *result, long result_len) {
    static bool emitted;
    const char *fd_text = getenv("CANDLE_KERNEL_OUTPUT_FD");
    char *end;
    if (emitted || !fd_text || len < 0 || result_len != 0) _exit(74);
    (void)result;
    errno = 0;
    long fd = strtol(fd_text, &end, 10);
    if (errno || end == fd_text || *end || fd < 0 || fd > INT_MAX) _exit(74);
    emitted = true;
    while (len > 0) {
        ssize_t n = write((int)fd, bytes, (size_t)len);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) _exit(74);
        bytes += n;
        len -= n;
    }
}
