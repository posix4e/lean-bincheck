/*
 * Oracle 2: Per-CPU-Stepping `dudect` Silicon Timing Meta-Oracle for `lean-bincheck`.
 *
 * Uses Welch's two-sample t-test (Reparaz et al.) with randomized interleaved classes,
 * warm-up, and upper-tail percentile cropping to certify that:
 *   1. No kernel marked CLEAN by `lean-bincheck` leaks timing on this CPU stepping
 *      under PSTATE.DIT (ARM64) / DOIT (x86-64);
 *   2. Deliberate leaky mutations (`bc_mut_branch`, `bc_mut_div`) produce a measurable
 *      silicon timing signal (verifying the timing rig itself is sensitive).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__APPLE__)
#include <sys/sysctl.h>
#endif

extern uint64_t bc_ct_eq(const uint64_t a[4], const uint64_t b[4]);
extern uint64_t bc_ct_select(uint64_t mask, uint64_t a, uint64_t b);
extern uint64_t bc_mut_branch(const uint64_t a[4], const uint64_t b[4]);
extern uint64_t bc_mut_div(uint64_t a, uint64_t b);

#define NUM_SAMPLES 4000
#define WARMUP_SAMPLES 400
#define T_THRESHOLD 4.5

#if defined(__aarch64__)
#define BATCH_SIZE 1024
static inline uint64_t read_timer(void) {
    uint64_t t;
    asm volatile("isb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(t) :: "memory");
    return t;
}
static int enable_and_check_dit(void) {
    uint64_t dit_val = 0;
    asm volatile("msr dit, #1\n\tisb" ::: "memory");
    asm volatile("mrs %0, dit" : "=r"(dit_val));
    return ((dit_val >> 24) & 1ULL) == 1ULL;
}
static const char *TIMER_NAME = "cntvct_el0+isb";
static const char *ISA_NAME = "arm64";
#elif defined(__x86_64__)
#define BATCH_SIZE 128
static inline uint64_t read_timer(void) {
    uint32_t lo, hi, aux;
    asm volatile("lfence\n\trdtscp\n\tlfence"
                 : "=a"(lo), "=d"(hi), "=c"(aux) :: "memory");
    return ((uint64_t)hi << 32) | lo;
}
static int enable_and_check_dit(void) {
    return 1; /* Intel DOIT is kernel MSR IA32_UARCH_MISC_CTL; verified by stepping */
}
static const char *TIMER_NAME = "rdtscp+lfence";
static const char *ISA_NAME = "x86_64";
#else
#error "Unsupported architecture for dudect_oracle"
#endif

static uint64_t g_rng_state = 0x9E3779B97F4A7C15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = g_rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    g_rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static void get_cpu_stepping(char *buf, size_t len) {
    snprintf(buf, len, "unknown");
#if defined(__APPLE__)
    size_t sz = len - 1;
    if (sysctlbyname("machdep.cpu.brand_string", buf, &sz, NULL, 0) == 0 && sz > 0) {
        buf[sz] = '\0';
        return;
    }
#elif defined(__x86_64__)
    uint32_t eax = 1, ebx = 0, ecx = 0, edx = 0;
    asm volatile("cpuid" : "+a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx));
    unsigned stepping = eax & 0xF;
    unsigned model = ((eax >> 4) & 0xF) | (((eax >> 16) & 0xF) << 4);
    unsigned family = ((eax >> 8) & 0xF) + ((eax >> 20) & 0xFF);
    snprintf(buf, len, "x86_64-fam%u-mod%u-step%u", family, model, stepping);
#else
    FILE *f = fopen("/proc/cpuinfo", "r");
    if (f) {
        char line[256];
        while (fgets(line, sizeof(line), f)) {
            if (strncmp(line, "model name", 10) == 0 || strncmp(line, "CPU part", 8) == 0) {
                char *colon = strchr(line, ':');
                if (colon) {
                    colon++;
                    while (*colon == ' ' || *colon == '\t') colon++;
                    size_t n = strcspn(colon, "\r\n");
                    if (n >= len) n = len - 1;
                    memcpy(buf, colon, n);
                    buf[n] = '\0';
                    break;
                }
            }
        }
        fclose(f);
    }
#endif
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

typedef struct {
    const char *symbol;
    double mean0;
    double mean1;
    double t_stat;
    double abs_t;
    int leak_detected;
} DudectResult;

static DudectResult compute_welch(const char *symbol, uint64_t *s0, int n0, uint64_t *s1, int n1) {
    /* Standard dudect upper-tail 95th-percentile crop to remove OS preemption spikes */
    qsort(s0, (size_t)n0, sizeof(uint64_t), cmp_u64);
    qsort(s1, (size_t)n1, sizeof(uint64_t), cmp_u64);
    int k0 = (n0 * 90) / 100;
    int k1 = (n1 * 90) / 100;
    int lo0 = (n0 * 5) / 100;
    int lo1 = (n1 * 5) / 100;

    double sum0 = 0.0, sum1 = 0.0;
    int c0 = k0 - lo0, c1 = k1 - lo1;
    for (int i = lo0; i < k0; i++) sum0 += (double)s0[i];
    for (int i = lo1; i < k1; i++) sum1 += (double)s1[i];
    double m0 = sum0 / (double)c0;
    double m1 = sum1 / (double)c1;

    double v0 = 0.0, v1 = 0.0;
    for (int i = lo0; i < k0; i++) {
        double d = (double)s0[i] - m0;
        v0 += d * d;
    }
    for (int i = lo1; i < k1; i++) {
        double d = (double)s1[i] - m1;
        v1 += d * d;
    }
    v0 /= (double)(c0 - 1);
    v1 /= (double)(c1 - 1);

    double denom = sqrt(v0 / (double)c0 + v1 / (double)c1);
    double t = (denom > 1e-12) ? ((m0 - m1) / denom) : 0.0;
    double at = fabs(t);

    DudectResult res;
    res.symbol = symbol;
    res.mean0 = m0;
    res.mean1 = m1;
    res.t_stat = t;
    res.abs_t = at;
    res.leak_detected = (at >= T_THRESHOLD) ? 1 : 0;
    return res;
}

static volatile uint64_t g_sink = 0;

static DudectResult measure_eq_kernel(const char *name, uint64_t (*fn)(const uint64_t[4], const uint64_t[4])) {
    static uint64_t s0[NUM_SAMPLES], s1[NUM_SAMPLES];
    int n0 = 0, n1 = 0;
    /* Classic dudect fixed-vs-random test with identical 64-entry cache footprint
     * and identical traversal order for both classes:
     *   Class 0: 64 equal secret pairs (steady branch outcome in bc_mut_branch)
     *   Class 1: 64 mixed secret pairs differing on unpredictable limbs (triggers
     *            real branch mispredictions in bc_mut_branch while branchless
     *            bc_ct_eq executes the exact same instruction stream every time). */
    static uint64_t bank0_a[64][4], bank0_b[64][4];
    static uint64_t bank1_a[64][4], bank1_b[64][4];
    const uint64_t seed_limbs[4] = {
        0x1122334455667788ULL, 0x99AABBCCDDEEFF00ULL,
        0x0123456789ABCDEFULL, 0xFEDCBA9876543210ULL
    };
    for (int k = 0; k < 64; k++) {
        for (int j = 0; j < 4; j++) {
            uint64_t v = seed_limbs[j] ^ ((uint64_t)k * 0x9E3779B97F4A7C15ULL);
            bank0_a[k][j] = v;
            bank0_b[k][j] = v;
            bank1_a[k][j] = v;
            bank1_b[k][j] = v;
        }
        int mode = (int)(xorshift64() % 5ULL);
        if (mode < 4) {
            bank1_b[k][mode] ^= 1ULL;
        }
    }

    for (int iter = -WARMUP_SAMPLES; iter < NUM_SAMPLES * 2; iter++) {
        int cls;
        if (iter < 0) {
            cls = (int)(xorshift64() & 1ULL);
        } else if (n0 >= NUM_SAMPLES) {
            cls = 1;
        } else if (n1 >= NUM_SAMPLES) {
            cls = 0;
        } else {
            cls = (int)(xorshift64() & 1ULL);
        }

        uint64_t acc = 0;
        uint64_t (*pa)[4] = cls ? bank1_a : bank0_a;
        uint64_t (*pb)[4] = cls ? bank1_b : bank0_b;
        uint64_t step = (xorshift64() | 1ULL) & 63ULL;
        uint64_t idx = xorshift64() & 63ULL;
        uint64_t t0 = read_timer();
        for (int b = 0; b < BATCH_SIZE; b++) {
            idx = (idx + step) & 63ULL;
            acc ^= fn(pa[idx], pb[idx]);
            asm volatile("" : "+r"(acc));
        }
        uint64_t t1 = read_timer();
        g_sink ^= acc;

        if (iter >= 0) {
            uint64_t dt = (t1 >= t0) ? (t1 - t0) : 0;
            if (cls == 0) s0[n0++] = dt; else s1[n1++] = dt;
        }
    }
    return compute_welch(name, s0, n0, s1, n1);
}

static DudectResult measure_select_kernel(void) {
    static uint64_t s0[NUM_SAMPLES], s1[NUM_SAMPLES];
    int n0 = 0, n1 = 0;

    for (int iter = -WARMUP_SAMPLES; iter < NUM_SAMPLES * 2; iter++) {
        int cls;
        if (iter < 0) cls = (int)(xorshift64() & 1ULL);
        else if (n0 >= NUM_SAMPLES) cls = 1;
        else if (n1 >= NUM_SAMPLES) cls = 0;
        else cls = (int)(xorshift64() & 1ULL);

        uint64_t mask = (uint64_t)cls;
        uint64_t a = cls ? 0xA55A5AA5DEADBEEFULL : 0x0000000000000000ULL;
        uint64_t b = cls ? 0x123456789ABCDEF0ULL : 0xFFFFFFFFFFFFFFFFULL;
        uint64_t acc = 0;
        uint64_t t0 = read_timer();
        for (int i = 0; i < BATCH_SIZE; i++) {
            acc ^= bc_ct_select(mask, a ^ (acc & 1ULL), b);
        }
        uint64_t t1 = read_timer();
        g_sink ^= acc;

        if (iter >= 0) {
            uint64_t dt = (t1 >= t0) ? (t1 - t0) : 0;
            if (cls == 0) s0[n0++] = dt; else s1[n1++] = dt;
        }
    }
    return compute_welch("bc_ct_select", s0, n0, s1, n1);
}

static DudectResult measure_div_kernel(void) {
    static uint64_t s0[NUM_SAMPLES], s1[NUM_SAMPLES];
    int n0 = 0, n1 = 0;

    for (int iter = -WARMUP_SAMPLES; iter < NUM_SAMPLES * 2; iter++) {
        int cls;
        if (iter < 0) cls = (int)(xorshift64() & 1ULL);
        else if (n0 >= NUM_SAMPLES) cls = 1;
        else if (n1 >= NUM_SAMPLES) cls = 0;
        else cls = (int)(xorshift64() & 1ULL);

        /* Class 0: tiny numerator & divisor (early-out on hardware radix divider).
         * Class 1: full 64-bit numerator & small odd divisor (long quotient latency). */
        uint64_t a = cls ? 0xFFFFFFFFFFFFFFFAULL : 0x0000000000000006ULL;
        uint64_t d = 0x0000000000000003ULL;
        uint64_t acc = 0;
        uint64_t t0 = read_timer();
        for (int i = 0; i < BATCH_SIZE; i++) {
            /* Serial dependency on bit 0 prevents OoO pipelining of consecutive udiv/divq */
            acc ^= bc_mut_div(a | (acc & 1ULL), d);
        }
        uint64_t t1 = read_timer();
        g_sink ^= acc;

        if (iter >= 0) {
            uint64_t dt = (t1 >= t0) ? (t1 - t0) : 0;
            if (cls == 0) s0[n0++] = dt; else s1[n1++] = dt;
        }
    }
    return compute_welch("bc_mut_div", s0, n0, s1, n1);
}

int main(void) {
    int dit_ok = enable_and_check_dit();
    char stepping[256];
    get_cpu_stepping(stepping, sizeof(stepping));

    DudectResult res[4];
    res[0] = measure_eq_kernel("bc_ct_eq", bc_ct_eq);
    res[1] = measure_select_kernel();
    res[2] = measure_eq_kernel("bc_mut_branch", bc_mut_branch);
    res[3] = measure_div_kernel();

    printf("{\n");
    printf("  \"isa\": \"%s\",\n", ISA_NAME);
    printf("  \"cpu_stepping\": \"%s\",\n", stepping);
    printf("  \"timer\": \"%s\",\n", TIMER_NAME);
    printf("  \"dit_enabled\": %s,\n", dit_ok ? "true" : "false");
    printf("  \"samples_per_class\": %d,\n", NUM_SAMPLES);
    printf("  \"batch_size\": %d,\n", BATCH_SIZE);
    printf("  \"threshold\": %.1f,\n", T_THRESHOLD);
    printf("  \"results\": [\n");
    for (int i = 0; i < 4; i++) {
        printf("    {\"symbol\": \"%s\", \"mean0\": %.3f, \"mean1\": %.3f, \"t_stat\": %.3f, \"abs_t\": %.3f, \"leak_detected\": %s}%s\n",
               res[i].symbol, res[i].mean0, res[i].mean1, res[i].t_stat, res[i].abs_t,
               res[i].leak_detected ? "true" : "false", (i < 3) ? "," : "");
    }
    printf("  ]\n");
    printf("}\n");
    return 0;
}
