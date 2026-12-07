#!/usr/bin/env python3
"""
Exact rational (Fraction) verification of official NIST Round-4 (NIST IR 8545)
HQC-128, HQC-192, and HQC-256 parameters, algebraic ring structure, exact
marginal bit error probability p*, exact pairwise covariance Cov(e'_0, e'_d),
exact Var(wt(e')), exact Radon-Nikodym shift factors, and exact i.i.d. BSC(p*)
baseline DFR bounds.

Zero floating-point arithmetic is used in any certified rational comparison.
"""

from fractions import Fraction
import math


PARAMS = [
    {
        "name": "HQC-128",
        "level": 1,
        "n": 17669,
        "n1": 46,
        "n2": 384,
        "m": 3,
        "k": 16,
        "delta": 15,
        "w": 66,
        "wr": 75,
        "we": 75,
        "target_bits": 128,
    },
    {
        "name": "HQC-192",
        "level": 3,
        "n": 35851,
        "n1": 56,
        "n2": 640,
        "m": 5,
        "k": 24,
        "delta": 16,
        "w": 100,
        "wr": 114,
        "we": 114,
        "target_bits": 192,
    },
    {
        "name": "HQC-256",
        "level": 5,
        "n": 57637,
        "n1": 90,
        "n2": 640,
        "m": 5,
        "k": 32,
        "delta": 29,
        "w": 131,
        "wr": 149,
        "we": 149,
        "target_bits": 256,
    },
]


def is_prime_exact(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_factors(m: int) -> list[int]:
    factors = []
    d = 2
    tmp = m
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    return factors


def is_primitive_root_2(p: int) -> bool:
    assert is_prime_exact(p)
    assert pow(2, p - 1, p) == 1
    for q in prime_factors(p - 1):
        if pow(2, (p - 1) // q, p) == 1:
            return False
    return True


def krawtchouk_norm_exact(n: int, u: int, wr: int) -> Fraction:
    """Exact Fraction value of K_wr(u; n) / C(n, wr) = E[(-1)^Hyp(n, u, wr)]."""
    den = math.comb(n, wr)
    num = 0
    for j in range(min(u, wr) + 1):
        term = math.comb(u, j) * math.comb(n - u, wr - j)
        if j & 1:
            num -= term
        else:
            num += term
    return Fraction(num, den)


def frac_log2_approx(x: Fraction) -> float:
    """Display-only log2 of positive Fraction (never used in assertions)."""
    assert x > 0
    num, den = x.numerator, x.denominator
    bn = num.bit_length()
    bd = den.bit_length()
    # Scale top 60 bits into float safely
    shift_n = max(0, bn - 60)
    shift_d = max(0, bd - 60)
    return (
        math.log2(num >> shift_n)
        + shift_n
        - (math.log2(den >> shift_d) + shift_d)
    )


def exact_rn_factor(n: int, w: int) -> Fraction:
    """Exact Fraction value of n^w / (n)_w (without-replacement to i.i.d. RN ratio)."""
    num = n ** w
    den = 1
    for j in range(w):
        den *= n - j
    return Fraction(num, den)


def bracket_dyadic(x: Fraction, bits: int = 200) -> tuple[Fraction, Fraction]:
    """Return exact dyadic rationals (lo, hi) with lo <= x <= hi and hi - lo <= 2^(-bits)."""
    scale = 1 << bits
    lo_int = (x.numerator * scale) // x.denominator
    hi_int = (x.numerator * scale + x.denominator - 1) // x.denominator
    lo = Fraction(lo_int, scale)
    hi = Fraction(hi_int, scale)
    assert lo <= x <= hi
    return lo, hi


def exact_iid_dfr(n1: int, m: int, delta: int, p: Fraction, tie_weight: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """
    Exact rational (Fraction) upper bound under i.i.d. BSC(p) via exact monotone
    dyadic bracketing p <= p_hi (with 200-bit exact dyadic precision, zero float!):
      (1) p_blk_union = min(1, 254 * (Pr[Bin(64m, p_hi) > 32m] + tie_weight * Pr[= 32m]))
      (2) p_blk_trunc = sum_{b=32m}^{128m} Pr[Bin(128m, p_hi) = b] * min(1, 254 * Pr_hyp(b))
      (3) dfr_trunc   = sum_{j=delta+1}^{n1} C(n1, j) * p_blk_trunc^j * (1 - p_blk_trunc)^{n1 - j}
    Monotonicity in p holds strictly because every block failure indicator is non-decreasing in weight!
    """
    _, p_hi = bracket_dyadic(p, bits=200)
    assert p <= p_hi < Fraction(1, 2)
    N = 128 * m
    W = 64 * m
    a = 32 * m

    pn, pd = p_hi.numerator, p_hi.denominator
    qn = pd - pn

    # Precompute integer powers without intermediate GCDs
    pn_pow = [1] * (N + 1)
    qn_pow = [1] * (N + 1)
    for i in range(1, N + 1):
        pn_pow[i] = pn_pow[i - 1] * pn
        qn_pow[i] = qn_pow[i - 1] * qn

    # (1) Untruncated union bound over 254 codewords of weight W
    tw_num, tw_den = tie_weight.numerator, tie_weight.denominator
    num_gt = 0
    for t in range(a + 1, W + 1):
        num_gt += math.comb(W, t) * pn_pow[t] * qn_pow[W - t]
    num_eq = math.comb(W, a) * pn_pow[a] * qn_pow[W - a]
    p_cw = Fraction(num_gt * tw_den + num_eq * tw_num, tw_den * (pd ** W))
    p_blk_union = min(Fraction(1, 1), 254 * p_cw)

    # (2) Weight-truncated block bound (single exact numerator sum over common denominator tw_den * pd^N)
    total_trunc_num = 0
    for b in range(a, N + 1):
        cNb = math.comb(N, b)
        h_gt = 0
        for j in range(a + 1, min(W, b) + 1):
            h_gt += math.comb(W, j) * math.comb(W, b - j)
        h_eq = math.comb(W, a) * math.comb(W, b - a) if 0 <= b - a <= W else 0
        scaled_num = 254 * (h_gt * tw_den + h_eq * tw_num)
        scaled_den = cNb * tw_den
        if scaled_num >= scaled_den:
            total_trunc_num += (cNb * tw_den) * pn_pow[b] * qn_pow[N - b]
        else:
            total_trunc_num += scaled_num * pn_pow[b] * qn_pow[N - b]
    p_blk_trunc = Fraction(total_trunc_num, tw_den * (pd ** N))

    # (3) Exact RS outer binomial tail at upper-bracketed p_blk_trunc_hi
    _, pb_hi = bracket_dyadic(p_blk_trunc, bits=200)
    assert p_blk_trunc <= pb_hi
    pbn, pbd = pb_hi.numerator, pb_hi.denominator
    qbn = pbd - pbn
    rs_num = 0
    for j in range(delta + 1, n1 + 1):
        rs_num += math.comb(n1, j) * (pbn ** j) * (qbn ** (n1 - j))
    dfr_rs_exact_ub = Fraction(rs_num, pbd ** n1)

    return p_blk_union, p_blk_trunc, dfr_rs_exact_ub


def main() -> None:
    print("=== EXACT RATIONAL VERIFICATION OF NIST HQC PARAMETERS & MOMENTS ===")
    for P in PARAMS:
        name = P["name"]
        n, n1, n2, m, k, delta = P["n"], P["n1"], P["n2"], P["m"], P["k"], P["delta"]
        w, wr, we, target = P["w"], P["wr"], P["we"], P["target_bits"]

        # 1. Exact algebraic & code parameter checks
        assert is_prime_exact(n), f"{name}: n={n} not prime"
        assert is_primitive_root_2(n), f"{name}: 2 not primitive mod {n}"
        assert n2 == 128 * m
        assert n1 * n2 < n
        assert delta == (n1 - k) // 2
        assert (n1 - k) % 2 == 0
        assert delta + 1 <= k, f"{name}: MDS tie-breaking requires delta+1 <= k"
        assert m % 2 == 1, f"{name}: Parseval all-ones elimination requires odd m"

        # 2. Exact marginal p* = Pr[e'_0 = 1]
        a1_xr = krawtchouk_norm_exact(n, w, wr)
        a1_e = Fraction(n - 2 * we, n)
        a1 = a1_xr * a1_xr * a1_e
        p_star = (Fraction(1, 1) - a1) / 2

        # Exact i.i.d.-shift marginal (with-replacement r1, r2; exact without-replacement e)
        a1_xr_wr = Fraction(n - 2 * w, n) ** wr
        a1_wr = a1_xr_wr * a1_xr_wr * a1_e
        p_wr = (Fraction(1, 1) - a1_wr) / 2

        # 3. Exact pairwise covariance Cov(e'_0, e'_d) via AGL(1, F_n) + cycle-run formula
        # Exact Fraction sum over lam = 0..w-1 (only keep non-zero; all exact!)
        # Note: C(n, w) and K_wr(2w-2lam; n) are exact!
        den_x = math.comb(n, w)
        a2_xr_num = 0
        den_r = math.comb(n, wr)
        # Check sum of cycle-run counts equals C(n, w)
        cnt_sum = 0
        for lam in range(w):
            r = w - lam
            cnt = (n * math.comb(w - 1, r - 1) * math.comb(n - w - 1, r - 1)) // r
            cnt_sum += cnt
            # Compute K_wr(2w - 2*lam; n) exactly
            u = 2 * w - 2 * lam
            k_num = 0
            for j in range(min(u, wr) + 1):
                term = math.comb(u, j) * math.comb(n - u, wr - j)
                k_num += term if (j % 2 == 0) else -term
            a2_xr_num += cnt * k_num
        assert cnt_sum == den_x, f"{name}: cycle-run sum mismatch!"
        a2_xr = Fraction(a2_xr_num, den_x * den_r)
        a2_e = krawtchouk_norm_exact(n, 2, we)
        a2 = a2_xr * a2_xr * a2_e
        cov_exact = (a2 - a1 * a1) / 4
        assert cov_exact < 0, f"{name}: expected negative pairwise covariance!"
        assert 0 < a2_xr < a1_xr * a1_xr
        assert 0 < a2_e < a1_e * a1_e

        var_bin = n * p_star * (1 - p_star)
        var_true = var_bin + n * (n - 1) * cov_exact
        assert var_true < var_bin

        # Compare to exact S_n-Hypergeometric variance Z = U_1 ^ ... ^ U_{2*wr} ^ E
        a1_u = Fraction(n - 2 * w, n)
        a2_u = Fraction(n * (n - 1) - 4 * w * (n - w), n * (n - 1))
        a2_sn = (a2_u ** (2 * wr)) * a2_e
        cov_sn = (a2_sn - a1_wr * a1_wr) / 4
        var_sn = n * p_wr * (1 - p_wr) + n * (n - 1) * cov_sn

        # 4. Exact Radon-Nikodym factors
        rn_r1r2 = exact_rn_factor(n, wr) ** 2
        rn_all5 = (exact_rn_factor(n, w) ** 2) * (exact_rn_factor(n, wr) ** 2) * exact_rn_factor(n, we)

        # 5. Exact i.i.d. BSC(p*) DFR bounds (worst-case tie = 1, MDS half-tie = 1/2)
        pb_u1, pb_t1, dfr_t1 = exact_iid_dfr(n1, m, delta, p_star, Fraction(1, 1))
        pb_uh, pb_th, dfr_th = exact_iid_dfr(n1, m, delta, p_star, Fraction(1, 2))

        target_frac = Fraction(1, 1 << target)
        passes_iid_worst = dfr_t1 < target_frac
        passes_iid_half = dfr_th < target_frac
        assert not passes_iid_worst, f"{name}: unexpected worst-case i.i.d. pass"
        assert passes_iid_half, f"{name}: expected uniform-msg i.i.d. pass"

        print(f"\n[{name}] n={n} (prime, 2 prim), n1={n1}, n2={n2}=128*{m}, k={k}, delta={delta} (delta+1={delta+1}<=k)")
        print(f"  w={w}, wr={wr}, we={we}, n1*n2={n1*n2} < {n} (pad={n - n1*n2} bits)")
        print(f"  Exact p*          = {float(p_star):.10f}  (exact Fraction verified)")
        print(f"  Exact p_wr (i.i.d. shifts) = {float(p_wr):.10f}")
        print(f"  Exact Cov(e'_0,e'_d) = {float(cov_exact):.6e}  (< 0 PROVED EXACTLY)")
        print(f"  Exact E[wt(e')]   = {float(n * p_star):.4f}  (S_n-Hyp: {float(n * p_wr):.4f})")
        print(f"  Exact Var(wt(e')) = {float(var_true):.4f}  vs Bin(n,p*): {float(var_bin):.4f} (ratio {float(var_true/var_bin):.6f})")
        print(f"  Exact Var(Z_Sn)   = {float(var_sn):.4f}  (Var(e')/Var(Z_Sn) = {float(var_true/var_sn):.6f})")
        print(f"  Exact RN(r1,r2)   = {float(rn_r1r2):.6f} (+{frac_log2_approx(rn_r1r2):.4f} bits)")
        print(f"  Exact RN(all 5)   = {float(rn_all5):.6f} (+{frac_log2_approx(rn_all5):.4f} bits)")
        print(f"  Exact i.i.d. BSC(p*) [worst-tie 1  ]: p_blk_u=2^{frac_log2_approx(pb_u1):.3f}, p_blk_t=2^{frac_log2_approx(pb_t1):.3f}, DFR_t=2^{frac_log2_approx(dfr_t1):.3f} (< 2^-{target}? {passes_iid_worst})")
        print(f"  Exact i.i.d. BSC(p*) [MDS half 1/2 ]: p_blk_u=2^{frac_log2_approx(pb_uh):.3f}, p_blk_t=2^{frac_log2_approx(pb_th):.3f}, DFR_t=2^{frac_log2_approx(dfr_th):.3f} (< 2^-{target}? {passes_iid_half})")

    print("\nALL EXACT PARAMETER, RING, COVARIANCE, AND I.I.D. RATIONAL CHECKS PASSED!")


if __name__ == "__main__":
    main()
