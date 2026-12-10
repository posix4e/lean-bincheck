/*
 * Oracle 3: Valgrind `ctgrind` Differential Meta-Oracle for `lean-bincheck` (Linux).
 *
 * Marks secret inputs as undefined via `VALGRIND_MAKE_MEM_UNDEFINED` (the ctgrind
 * technique) and runs each corpus symbol under `valgrind --error-exitcode=9`.
 * Used ONLY as an independent meta-oracle testing `lean-bincheck` itself:
 *   lean-bincheck = CLEAN  AND  Valgrind = LEAK (exit 9)  ==>  LIFTER BUG (CI FAIL!)
 *
 * Build on Linux (requires `valgrind` / `<valgrind/memcheck.h>`):
 *   clang -O3 -DCORPUS_NO_MAIN -c oracles/corpus.c -o oracles/build/corpus_vg.o
 *   clang -O1 oracles/valgrind_oracle.c oracles/build/corpus_vg.o -o oracles/build/valgrind_oracle
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/memcheck.h>

extern uint64_t bc_ct_eq(const uint64_t a[4], const uint64_t b[4]);
extern uint64_t bc_ct_select(uint64_t mask, uint64_t a, uint64_t b);
extern void     bc_wipe_explicit(uint64_t *p);
extern uint64_t bc_mut_branch(const uint64_t a[4], const uint64_t b[4]);
extern uint64_t bc_mut_table(uint64_t secret_idx);
extern uint64_t bc_mut_div(uint64_t a, uint64_t b);
extern void     bc_mut_dse_wipe(uint64_t *p);
extern uint64_t bc_mut_spill(uint64_t a, uint64_t b, uint64_t c, uint64_t d);

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s <symbol>\n", argv[0]);
        return 2;
    }
    const char *sym = argv[1];

    if (strcmp(sym, "bc_ct_eq") == 0) {
        uint64_t a[4] = {1, 2, 3, 4};
        uint64_t b[4] = {1, 2, 3, 4};
        VALGRIND_MAKE_MEM_UNDEFINED(a, sizeof(a));
        VALGRIND_MAKE_MEM_UNDEFINED(b, sizeof(b));
        uint64_t r = bc_ct_eq(a, b);
        VALGRIND_MAKE_MEM_DEFINED(&r, sizeof(r));
        return (int)(r == 0);
    } else if (strcmp(sym, "bc_ct_select") == 0) {
        uint64_t mask = 1, a = 0x1111, b = 0x2222;
        VALGRIND_MAKE_MEM_UNDEFINED(&mask, sizeof(mask));
        VALGRIND_MAKE_MEM_UNDEFINED(&a, sizeof(a));
        VALGRIND_MAKE_MEM_UNDEFINED(&b, sizeof(b));
        uint64_t r = bc_ct_select(mask, a, b);
        VALGRIND_MAKE_MEM_DEFINED(&r, sizeof(r));
        return (int)(r == 0);
    } else if (strcmp(sym, "bc_wipe_explicit") == 0) {
        uint64_t *p = (uint64_t *)malloc(32);
        if (!p) return 2;
        for (int i = 0; i < 4; i++) p[i] = 0xA55A5AA5DEADBEEFULL;
        VALGRIND_MAKE_MEM_UNDEFINED(p, 32);
        bc_wipe_explicit(p);
        return 0;
    } else if (strcmp(sym, "bc_mut_branch") == 0) {
        uint64_t a[4] = {1, 2, 3, 4};
        uint64_t b[4] = {1, 2, 3, 5};
        VALGRIND_MAKE_MEM_UNDEFINED(a, sizeof(a));
        VALGRIND_MAKE_MEM_UNDEFINED(b, sizeof(b));
        uint64_t r = bc_mut_branch(a, b);
        VALGRIND_MAKE_MEM_DEFINED(&r, sizeof(r));
        return (int)(r & 0);
    } else if (strcmp(sym, "bc_mut_table") == 0) {
        uint64_t idx = 0x42;
        VALGRIND_MAKE_MEM_UNDEFINED(&idx, sizeof(idx));
        uint64_t r = bc_mut_table(idx);
        VALGRIND_MAKE_MEM_DEFINED(&r, sizeof(r));
        return (int)(r & 0);
    } else if (strcmp(sym, "bc_mut_div") == 0) {
        uint64_t a = 0x123456789ABCDEF0ULL, b = 0x3ULL;
        VALGRIND_MAKE_MEM_UNDEFINED(&a, sizeof(a));
        VALGRIND_MAKE_MEM_UNDEFINED(&b, sizeof(b));
        uint64_t r = bc_mut_div(a, b);
        VALGRIND_MAKE_MEM_DEFINED(&r, sizeof(r));
        return (int)(r & 0);
    } else if (strcmp(sym, "bc_mut_dse_wipe") == 0) {
        uint64_t *p = (uint64_t *)malloc(32);
        if (!p) return 2;
        for (int i = 0; i < 4; i++) p[i] = 0xA55A5AA5DEADBEEFULL;
        VALGRIND_MAKE_MEM_UNDEFINED(p, 32);
        bc_mut_dse_wipe(p);
        return 0;
    } else if (strcmp(sym, "bc_mut_spill") == 0) {
        uint64_t a = 1, b = 2, c = 3, d = 4;
        VALGRIND_MAKE_MEM_UNDEFINED(&a, sizeof(a));
        VALGRIND_MAKE_MEM_UNDEFINED(&b, sizeof(b));
        VALGRIND_MAKE_MEM_UNDEFINED(&c, sizeof(c));
        VALGRIND_MAKE_MEM_UNDEFINED(&d, sizeof(d));
        uint64_t r = bc_mut_spill(a, b, c, d);
        VALGRIND_MAKE_MEM_DEFINED(&r, sizeof(r));
        return (int)(r & 0);
    }

    fprintf(stderr, "unknown symbol: %s\n", sym);
    return 2;
}
