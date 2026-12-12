/* Only the test executable links this wrapper. Every call goes through
 * the ordinary hosted file runner in the same process and on the same input. */
#include "native/tcalc/tcalc_space.h"
#include <stdio.h>
int __real_cetta_tcalc_space_run_file(const char *,const char *,const char *,const char *,SpaceEngine);
int __wrap_cetta_tcalc_space_run_file(const char *p,const char *profile,const char *version,
                                      const char *syntax,SpaceEngine engine) {
    const char *settings[] = {profile, "step=one", "step=one;store-atoms=ground", profile};
    for (unsigned i=0;i<sizeof settings/sizeof settings[0];++i) {
        int rc=__real_cetta_tcalc_space_run_file(p,settings[i],version,syntax,engine);
        fprintf(stdout,"[end %u %d]\n",i,rc);
        fprintf(stderr,"[end %u %d]\n",i,rc);
    }
    return 0;
}
