#ifndef AIM_CORE63_H
#define AIM_CORE63_H
#include <stdint.h>
#include <stddef.h>
#ifdef __cplusplus
extern "C" {
#endif
/* Valid immutable input, writable nonoverlapping output; null only for zero length.
   No heap allocation. Return 1 on invalid representation, leaving output untouched. */
int aim_core63_decode(const uint8_t *input,size_t n,uint8_t *output,size_t expected);
#ifdef __cplusplus
}
#endif
#endif
