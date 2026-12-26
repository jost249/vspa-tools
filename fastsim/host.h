/* SPDX-License-Identifier: Apache-2.0 */
/* The host's side of a translated program: the IP registers that are known, and the call. */
#ifndef FASTSIM_HOST_H
#define FASTSIM_HOST_H
#include "rt.h"

/* Sleep and go: `done` puts the core to sleep; it goes on at address 0 in the cycle in which the host writes the go, or in the cycle after the
 * `done` if a go is already pending. The cycles go on while it sleeps. Only bit 0 of register 2 is modelled. */
typedef struct {
    uint32_t go;                /* the go bit that the core sees (1 after a reset); writing a one to bit 0 of register 2 clears it */
    uint32_t counting, latched; /* the cycle counter runs; the next read of its lower half returns latch */
    uint64_t base, latch;       /* running, the counter shows cycle - base */
    uint64_t held;              /* what it showed when it was stopped */
    struct { uint64_t cycle; uint32_t bundle, r[34]; } *log;    /* of a traced build: the state before each bundle: a, g, sp, flags */
    uint64_t room, logged;
} Host;

static __attribute__((unused)) void host_trace(State *S, uint32_t bundle, uint64_t cycle)
{
    Host *h = S->host;
    if (h->logged < h->room) {
        h->log[h->logged].cycle = cycle;
        h->log[h->logged].bundle = bundle;
        memcpy(h->log[h->logged].r, S->a, 34 * 4);
    }
    ++h->logged;
}

/* -> 0: done; 1: not known (the run ends with E_IO, S->bad is the register). Compared with the ISS: register 2 bit 0, and the counter
 * (0x26: bit 31 starts and stops it, a read gives the upper half and the running bit and holds the lower half for the next read of 0x27).
 * The counter is not reset by stopping it or by `done`. */
static __attribute__((unused)) int host_io(State *S, int write, uint32_t reg, uint32_t value, uint32_t mask, uint32_t *got)
{
    Host *h = S->host;
    value &= mask;
    if (write) {
        if (reg == 2 && !(value & ~1u)) { h->go &= ~value; return 0; }     /* other bits of this register do other things */
        if (reg == 0x26 && (mask >> 31)) {
            if (value >> 31) {
                if (!h->counting) h->base = S->now - h->held, h->counting = 1;
            } else if (h->counting) {
                h->held = S->now - h->base, h->counting = 0;
            }
            return 0;
        }
    } else {
        uint64_t c = h->counting ? S->now - h->base : h->held;
        if (reg == 2) { *got = h->go; return 0; }
        if (reg == 0x26) { *got = (uint32_t)(c >> 32) | h->counting << 31; h->latch = c; h->latched = 1; return 0; }
        if (reg == 0x27) { *got = (uint32_t)(h->latched ? h->latch : c); h->latched = 0; return 0; }
    }
    S->bad = reg;
    return 1;
}
#endif
