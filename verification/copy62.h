#ifndef AIM_COPY62_H
#define AIM_COPY62_H
#include <stdint.h>
/* Preconditions: 0 < filled < total <= 64 MiB. */
static inline uint64_t aim_copy_step(uint64_t filled,uint64_t total) {
    uint64_t remaining=total-filled;
    return filled < remaining ? filled : remaining;
}
#endif
