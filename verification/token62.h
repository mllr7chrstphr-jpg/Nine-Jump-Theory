#ifndef AIM_TOKEN62_H
#define AIM_TOKEN62_H
#include <stdint.h>
/* Caller has established that input and output remaining lengths are exact. */
static inline int aim_token_valid(uint32_t width,uint32_t count,uint64_t input_remaining,uint64_t output_remaining) {
    return (width != 0) & (count != 0) & ((uint64_t)width <= input_remaining) & ((uint64_t)width * count <= output_remaining);
}
#endif
