#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#include <errno.h>
/* The command loop is entered only after every prefix in --chain has checked. */
static int course_children(void) {
    char *path = NULL;
    size_t capacity = 0;
    puts("@ready"); fflush(stdout);
    while (getline(&path, &capacity, stdin) >= 0) {
        path[strcspn(path, "\r\n")] = '\0';
        fflush(NULL);
        pid_t pid = fork();
        if (pid < 0) { perror("fork"); free(path); return 1; }
        if (pid == 0) {
            DkStats st = {0};
            dk->g_no_verdict = NULL;
            bool ok = check_dk_file(path, &st);
            fflush(NULL);
            _exit(ok ? 0 : 1);
        }
        int status;
        while (waitpid(pid, &status, 0) < 0) {
            if (errno == EINTR) continue;
            free(path); return 1;
        }
        puts(WIFEXITED(status) && WEXITSTATUS(status)==0 ? "@ok" : "@error");
        fflush(stdout);
    }
    free(path); return 0;
}
