#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "micromath_leaf.h"

static void check(int cond, const char *msg) {
  if (!cond) {
    fprintf(stderr, "FAIL: %s\n", msg);
    exit(1);
  }
}

static int body_eq(MmBody a, MmBody b) {
  return a.out == b.out && a.f == b.f && a.x == b.x && a.y == b.y;
}

static void init_valid_sub2(MmBody slots[8]) {
  memset(slots, 0, sizeof(MmBody) * 8);
  /* p0: (o0=100, f0=10, x0=20, y0=30)
   * p1: (o1=200, f1=20, x1=40, y1=50)  -- f1 = x0
   * p2: (o2=300, f2=30, x2=40, y2=50)  -- f2 = y0, x2 = x1, y2 = y1
   * p3: (o3=400, f3=10, x3=200, y3=300) -- f3 = f0, x3 = o1, y3 = o2
   * Expected conclusion: (o3=400, o0=100, x1=40, y1=50) */
  slots[0] = (MmBody){100, 10, 20, 30};
  slots[1] = (MmBody){200, 20, 40, 50};
  slots[2] = (MmBody){300, 30, 40, 50};
  slots[3] = (MmBody){400, 10, 200, 300};
  slots[4] = (MmBody){999, 999, 999, 999};
}

int main(void) {
  MmBody slots[8];
  MmTable t;

  /* 1. Positive inside-table firing: returns 1 and writes (o3, o0, x1, y1). */
  init_valid_sub2(slots);
  t.slot = slots;
  t.nslot = 8;
  t.unset = (MmBody){0, 0, 0, 0};
  uint64_t r = mm_sub2_leaf(&t, 0, 1, 2, 3, 4);
  check(r == 1, "inside-table valid firing must return 1");
  check(body_eq(slots[4], (MmBody){400, 100, 40, 50}), "written conclusion body matches (o3, o0, x1, y1)");
  check(body_eq(slots[0], (MmBody){100, 10, 20, 30}), "premise slot 0 untouched");
  check(body_eq(slots[5], (MmBody){0, 0, 0, 0}), "unrelated slot 5 untouched");

  /* 2. Aliasing: dest == k0 (overwrite premise 0 in-place after all reads). */
  init_valid_sub2(slots);
  r = mm_sub2_leaf(&t, 0, 1, 2, 3, 0);
  check(r == 1, "aliased dest == k0 firing must return 1");
  check(body_eq(slots[0], (MmBody){400, 100, 40, 50}), "aliased dest == k0 writes exact (o3, o0, x1, y1)");

  /* 3. Outside-table destination (dest == nslot and dest > nslot): returns 2, writes nothing. */
  init_valid_sub2(slots);
  MmBody snapshot[8];
  memcpy(snapshot, slots, sizeof(slots));
  check(mm_sub2_leaf(&t, 0, 1, 2, 3, 8) == 2, "dest == nslot must return 2");
  check(mm_sub2_leaf(&t, 0, 1, 2, 3, 100) == 2, "dest > nslot must return 2");
  check(memcmp(slots, snapshot, sizeof(slots)) == 0, "outside-table dest must not modify slots");

  /* 4. Unset-slot fallback (k_i >= nslot reads t.unset = (0,0,0,0), which self-satisfies all 7 guards). */
  init_valid_sub2(slots);
  r = mm_sub2_leaf(&t, 99, 99, 99, 99, 5);
  check(r == 1, "unset-slot total fallback (0,0,0,0) must return 1");
  check(body_eq(slots[5], (MmBody){0, 0, 0, 0}), "unset-slot fallback writes (0,0,0,0)");

  /* Non-zero unset slot (7,7,7,7) also satisfies all 7 guards. */
  init_valid_sub2(slots);
  t.unset = (MmBody){7, 7, 7, 7};
  r = mm_sub2_leaf(&t, 99, 99, 99, 99, 5);
  check(r == 1, "all-equal unset slot (7,7,7,7) must return 1");
  check(body_eq(slots[5], (MmBody){7, 7, 7, 7}), "all-equal unset slot writes (7,7,7,7)");
  t.unset = (MmBody){0, 0, 0, 0};

  /* 5. All 7 individual single-guard mutations must refuse (return 0) and write nothing. */
  for (int g = 0; g < 7; ++g) {
    init_valid_sub2(slots);
    switch (g) {
      case 0: slots[1].f ^= 1; break;   /* f1 != x0 */
      case 1: slots[2].f ^= 1; break;   /* f2 != y0 */
      case 2: slots[2].x ^= 1; break;   /* x2 != x1 */
      case 3: slots[2].y ^= 1; break;   /* y2 != y1 */
      case 4: slots[3].f ^= 1; break;   /* f3 != f0 */
      case 5: slots[3].x ^= 1; break;   /* x3 != o1 */
      case 6: slots[3].y ^= 1; break;   /* y3 != o2 */
    }
    memcpy(snapshot, slots, sizeof(slots));
    r = mm_sub2_leaf(&t, 0, 1, 2, 3, 4);
    check(r == 0, "single-guard mismatch must return 0");
    check(memcmp(slots, snapshot, sizeof(slots)) == 0, "refused firing must not modify slots");
    /* Also refuses when dest >= nslot (guard refusal beats outside-table code 2). */
    r = mm_sub2_leaf(&t, 0, 1, 2, 3, 8);
    check(r == 0, "single-guard mismatch with outside dest must return 0");
  }

  printf("PASS: test_mm_sub2_leaf (inside, alias, outside, unset, 7/7 guard refusals).\n");
  return 0;
}
