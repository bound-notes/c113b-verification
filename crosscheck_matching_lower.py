#!/usr/bin/env python3
"""
Independent Second Cross-Verifier for the Step-2 Long-Edge Lower Bound (d=3).

ZERO code imported from verify_matching_lower.py; ZERO floating-point arithmetic;
ZERO HP branch; ZERO prefilled Step-2 answers used as inputs.

Cross-verifies 100% of the full new contribution on 24x18x12 and 72x44x24 using
THREE mathematically distinct routes from the primary verifier:
  - Route 2A (128-bit W=10^16 Pure-Integer Spherical-Triangle K_3D):
      Uses Dahse's 3-term arctan series for pi, a fresh 1025-knot monotone cos/sin
      table + guarded alternating-Taylor bisection for acos at scale W=10^16, and the
      direct 3D spherical-triangle excess volume formula (NO FP_TABLE, NO A_STEP=10^4,
      NO Q_2 sector reduction). Verifies EVERY SINGLE positive cell (all non-rescued
      positive cells + all rescued cells) across the entire grid!
  - Route 2B (Direct 1D Gauss-Bonnet Spherical-Lens Riemann Quadrature on gamma):
      Integrates the unified acute+obtuse Gauss-Bonnet lens area
        L_3(alpha, beta; gamma) = 2*(pi - gamma_ang - cos(alpha)*beta1 - cos(beta)*beta2)
      weighted by sin(gamma)/(4*pi) directly over gamma in [arccos(A), pi].
      Cross-checks ALL rescued cells, ALL step-dip cells, ALL 3-point-diff cells, and
      computes a rigorous 128-bit integer two-sided bracket [K_lo, K_hi] for the single
      excluded 24x18x12 cell (23, 21, False, 7) (which remains strictly excluded = 0 in
      the primary conservative total).
  - Route 2C (Pure-Integer Monotone Interval Branch-and-Bound + Rational Quadratic
      Discriminant B_q^2 <= A_q * C_q — ZERO kinks, ZERO derivatives, ZERO sqrt/isqrt):
      Independently certifies min_{D in [l, h]} f(D) >= u_ex / U and g(D) >= v_ex / U
      for EVERY SINGLE subcell on the grid (all 5,355 on 24x18x12 and all 101,466 on
      72x44x24), and includes real negative controls rejecting inflated bounds.
"""

import argparse
from bisect import bisect_right
from fractions import Fraction
import json
import math
import time
import traceback

# =============================================================================
# 1. Exact Fixed-Point & 128-Bit (W = 10^16) Pure-Integer Constants
# =============================================================================

U = 10 ** 8
U2 = U * U
U3 = U2 * U
PL = 314159265
PH = 314159266
A_STEP = 10000
S = 10 ** 22
PSI3_9_PUB = 922784000
DEN17 = 10 ** 17
DEN_RAW = S * (U ** 9)

W = 10 ** 16
W2 = W * W
W_OVER_U = W // U  # 10^8 exact

# Read-only public baseline reference (gain3.json.txt), ONLY for Step-0 zero-diff check:
PUB_GAIN3_72 = {
    "cells": 52471,
    "core_floor": 2116329999716,
    "shell_floor": 9286582939989,
    "increment_floor": 11402912939705,
}
PUB_ARB_72_INC = 11403213355193
PUB_MAIN_C113B_20 = 29974659995553394553


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def icbrt(n: int) -> int:
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            assert x ** 3 <= n < (x + 1) ** 3
            return x
        x = y


UNIT_3D = icbrt(3 * (U ** 4) // (4 * PH))
assert UNIT_3D ** 3 <= (3 * (U ** 4)) // (4 * PH) < (UNIT_3D + 1) ** 3


# Internal guard precision G = 10^24 (10^8x finer than external scale W = 10^16)
G = 10 ** 24
G2 = G * G
SH_G = G // W


def _certify_pi_w_dahse() -> tuple:
    """
    Independent pi certification at scales W = 10^16 and internal guard G = 10^24 via Dahse's 3-term identity:
      (2 + i)*(5 + i)*(8 + i) = 65*(1 + i)  =>  pi = 4*atan(1/2) + 4*atan(1/5) + 4*atan(1/8).
    Accumulates the exact rational partial sums + exact Leibniz tail bounds BEFORE ONE
    outward rounding at scale G and ONE outward rounding at scale W.
    """
    assert (2 + 1j) * (5 + 1j) * (8 + 1j) == 65 * (1 + 1j)

    def _atan_inv_exact(k: int, pairs: int) -> tuple:
        s = Fraction(0)
        for j in range(pairs):
            s += Fraction(1, (4 * j + 1) * (k ** (4 * j + 1)))
            s -= Fraction(1, (4 * j + 3) * (k ** (4 * j + 3)))
        rem = Fraction(1, (4 * pairs + 1) * (k ** (4 * pairs + 1)))
        return s, rem

    s2, r2 = _atan_inv_exact(2, 55)   # rem < 2^-221 < 10^-66
    s5, r5 = _atan_inv_exact(5, 28)   # rem < 5^-113 < 10^-79
    s8, r8 = _atan_inv_exact(8, 22)   # rem < 8^-89  < 10^-80
    pi_lo_exact = 4 * (s2 + s5 + s8)
    pi_hi_exact = pi_lo_exact + 4 * (r2 + r5 + r8)
    pi_g_lo = (pi_lo_exact.numerator * G) // pi_lo_exact.denominator
    pi_g_hi = ceil_div(pi_hi_exact.numerator * G, pi_hi_exact.denominator)
    pi_w_lo = pi_g_lo // SH_G
    pi_w_hi = ceil_div(pi_g_hi, SH_G)
    assert 1 <= pi_g_hi - pi_g_lo <= 2
    assert Fraction(PL, U) < Fraction(pi_w_lo, W) < Fraction(pi_w_hi, W) < Fraction(PH, U)
    assert 1 <= pi_w_hi - pi_w_lo <= 2
    return pi_w_lo, pi_w_hi, pi_g_lo, pi_g_hi


PI_W_LO, PI_W_HI, PI_G_LO, PI_G_HI = _certify_pi_w_dahse()


# =============================================================================
# 2. Route 2A: 128-Bit (W = 10^16) Bounded-Exact acos & Spherical-Triangle K_3D
# =============================================================================

def _cos_sin_w(t_lo_w: int, t_hi_w: int, n_terms: int = 16) -> tuple:
    """
    Certified pure-integer bounds (c_lo, c_hi, s_lo, s_hi) at scale W = 10^16 for
    W * cos(t) and W * sin(t) on 0 <= t_lo_w <= t_hi_w <= PI_W_HI // 2 (< pi/2 strictly).
    Evaluates internally at guard precision K = 10^24 with EVEN n_terms >= 2 (default 16 => degree 32/33),
    explicitly checks the alternating-series decreasing-term condition t_hi^2 < (2n+2)*(2n+3) at scale K^2
    (and on t2_hi at scale K), attaches the proved one-sided Leibniz remainder for even n
      S_n(t) - R_n(t) <= f(t) <= S_n(t)
    plus +-1 integer rounding margin at scale K, intersects with the proved global elementary bounds
      1 - t^2/2 <= cos(t) <= 1    and    t - t^3/6 <= sin(t) <= t    (t >= 0),
    strictly asserts non-emptiness, and performs ONE outward rounding to scale W.
    """
    assert n_terms >= 2 and (n_terms & 1) == 0, "_cos_sin_w requires even n_terms >= 2"
    assert 0 <= t_lo_w <= t_hi_w <= PI_W_HI // 2
    K = 10 ** 24
    SH = K // W
    t_lo_k = t_lo_w * SH
    t_hi_k = t_hi_w * SH
    t2_lo = (t_lo_k * t_lo_k) // K
    t2_hi = ceil_div(t_hi_k * t_hi_k, K)
    p_lo = K
    p_hi = K
    c_lo = K
    c_hi = K
    s_lo = t_lo_k
    s_hi = t_hi_k
    fact = 1
    for k in range(1, n_terms + 1):
        fact *= (2 * k - 1) * (2 * k)
        p_lo = (p_lo * t2_lo) // K
        p_hi = ceil_div(p_hi * t2_hi, K)
        s_den = K * fact * (2 * k + 1)
        if k & 1:
            c_lo -= ceil_div(p_hi, fact)
            c_hi -= p_lo // fact
            s_lo -= ceil_div(p_hi * t_hi_k, s_den)
            s_hi -= (p_lo * t_lo_k) // s_den
        else:
            c_lo += p_lo // fact
            c_hi += ceil_div(p_hi, fact)
            s_lo += (p_lo * t_lo_k) // s_den
            s_hi += ceil_div(p_hi * t_hi_k, s_den)
    # Strict decreasing-term condition for alternating Taylor series (scale K^2 and scale K on t2_hi):
    dec_rhs = (2 * n_terms + 2) * (2 * n_terms + 3)
    assert t_hi_k * t_hi_k < K * K * dec_rhs and t2_hi < K * dec_rhs
    # For EVEN n_terms, the last summed term k = n is POSITIVE and the first omitted term k = n+1 is NEGATIVE:
    #   S_n(t) - R_n(t) <= f(t) <= S_n(t)   (plus +-1 rounding guard at scale K).
    fact_c_next = fact * (2 * n_terms + 1) * (2 * n_terms + 2)
    fact_s_next = fact_c_next * (2 * n_terms + 3)
    p_hi_next = ceil_div(p_hi * t2_hi, K)
    rem_c_hi = ceil_div(p_hi_next, fact_c_next)
    rem_s_hi = ceil_div(p_hi_next * t_hi_k, K * fact_s_next)
    assert rem_c_hi <= 2 and rem_s_hi <= 2
    c_lo -= rem_c_hi + 1
    c_hi += 1
    s_lo -= rem_s_hi + 1
    s_hi += 1
    assert c_lo <= c_hi and s_lo <= s_hi
    # Intersect with proved global elementary bounds on [0, pi/2):
    #   1 - t^2/2 <= cos(t) <= 1,   t - t^3/6 <= sin(t) <= t (for all t >= 0),
    #   and cos(t), sin(t) >= 0 on [0, pi/2).
    c_min_k = 0 if t_hi_w <= PI_W_LO // 2 else -16
    c_cos_lb = max(c_min_k, K - ceil_div(t_hi_k * t_hi_k, 2 * K))
    s_sin_lb = max(0, t_lo_k - ceil_div(t_hi_k * t2_hi, 6 * K))
    s_sin_ub = min(K, t_hi_k)
    c_lo = max(c_cos_lb, c_lo)
    c_hi = min(K, c_hi)
    s_lo = max(s_sin_lb, s_lo)
    s_hi = min(s_sin_ub, s_hi)
    assert c_cos_lb <= c_lo <= c_hi <= K, f"_cos_sin_w empty cos range: [{c_lo},{c_hi}]"
    assert s_sin_lb <= s_lo <= s_hi <= s_sin_ub, f"_cos_sin_w empty sin range: [{s_lo},{s_hi}]"
    # ONE outward rounding to scale W + proved scale-W range intersection (including sin(x) <= x):
    c_min_w = 0 if t_hi_w <= PI_W_LO // 2 else -1
    c_lo_w = max(c_min_w, c_lo // SH)
    c_hi_w = min(W, ceil_div(c_hi, SH))
    s_hi_cap = min(W, t_hi_w)
    s_lo_w = max(0, s_lo // SH)
    s_hi_w = min(s_hi_cap, ceil_div(s_hi, SH))
    assert c_min_w <= c_lo_w <= c_hi_w <= W, f"_cos_sin_w empty cos_w range: [{c_lo_w},{c_hi_w}]"
    assert 0 <= s_lo_w <= s_hi_w <= s_hi_cap, f"_cos_sin_w empty sin_w range: [{s_lo_w},{s_hi_w}]"
    return c_lo_w, c_hi_w, s_lo_w, s_hi_w


def _cos_sin_k(t_lo_k: int, t_hi_k: int, n_terms: int = 16) -> tuple:
    """
    Certified pure-integer bounds (c_lo_k, c_hi_k, s_lo_k, s_hi_k) at internal guard scale G = 10^24
    for G * cos(t) and G * sin(t) on 0 <= t_lo_k <= t_hi_k <= PI_G_HI // 2 (< pi/2 strictly;
    even n_terms=16 => degree 32/33), explicitly checking the decreasing-term condition
    t_hi^2 < (2n+2)*(2n+3) at scale G^2 (and t2_hi at G), attaching the proved one-sided Leibniz
    remainder S_n(t) - R_n(t) <= f(t) <= S_n(t), and intersecting with 1 - t^2/2 <= cos(t) <= 1
    and t - t^3/6 <= sin(t) <= t.
    """
    assert n_terms >= 2 and (n_terms & 1) == 0, "_cos_sin_k requires even n_terms >= 2"
    assert 0 <= t_lo_k <= t_hi_k <= PI_G_HI // 2
    t2_lo = (t_lo_k * t_lo_k) // G
    t2_hi = ceil_div(t_hi_k * t_hi_k, G)
    p_lo = G
    p_hi = G
    c_lo = G
    c_hi = G
    s_lo = t_lo_k
    s_hi = t_hi_k
    fact = 1
    for k in range(1, n_terms + 1):
        fact *= (2 * k - 1) * (2 * k)
        p_lo = (p_lo * t2_lo) // G
        p_hi = ceil_div(p_hi * t2_hi, G)
        s_den = G * fact * (2 * k + 1)
        if k & 1:
            c_lo -= ceil_div(p_hi, fact)
            c_hi -= p_lo // fact
            s_lo -= ceil_div(p_hi * t_hi_k, s_den)
            s_hi -= (p_lo * t_lo_k) // s_den
        else:
            c_lo += p_lo // fact
            c_hi += ceil_div(p_hi, fact)
            s_lo += (p_lo * t_lo_k) // s_den
            s_hi += ceil_div(p_hi * t_hi_k, s_den)
    dec_rhs = (2 * n_terms + 2) * (2 * n_terms + 3)
    assert t_hi_k * t_hi_k < G * G * dec_rhs and t2_hi < G * dec_rhs
    # For EVEN n_terms, first omitted term k = n+1 is NEGATIVE: S_n(t) - R_n(t) <= f(t) <= S_n(t).
    fact_c_next = fact * (2 * n_terms + 1) * (2 * n_terms + 2)
    fact_s_next = fact_c_next * (2 * n_terms + 3)
    p_hi_next = ceil_div(p_hi * t2_hi, G)
    rem_c_hi = ceil_div(p_hi_next, fact_c_next)
    rem_s_hi = ceil_div(p_hi_next * t_hi_k, G * fact_s_next)
    assert rem_c_hi <= 2 and rem_s_hi <= 2
    c_lo -= rem_c_hi + 1
    c_hi += 1
    s_lo -= rem_s_hi + 1
    s_hi += 1
    c_min_range = 0 if t_hi_k <= PI_G_LO // 2 else -16
    c_cos_lb = max(c_min_range, G - ceil_div(t_hi_k * t_hi_k, 2 * G))
    s_sin_lb = max(0, t_lo_k - ceil_div(t_hi_k * t2_hi, 6 * G))
    s_sin_ub = min(G, t_hi_k)
    c_lo = max(c_cos_lb, c_lo)
    c_hi = min(G, c_hi)
    s_lo = max(s_sin_lb, s_lo)
    s_hi = min(s_sin_ub, s_hi)
    assert c_cos_lb <= c_lo <= c_hi <= G, f"_cos_sin_k empty cos range: [{c_lo},{c_hi}]"
    assert s_sin_lb <= s_lo <= s_hi <= s_sin_ub, f"_cos_sin_k empty sin range: [{s_lo},{s_hi}]"
    return c_lo, c_hi, s_lo, s_hi


def _cos_k(t_lo_k: int, t_hi_k: int, n_terms: int = 16) -> tuple:
    """Certified pure-integer bounds (c_lo_k, c_hi_k) at scale G = 10^24 for G * cos(t)."""
    c_lo, c_hi, _, _ = _cos_sin_k(t_lo_k, t_hi_k, n_terms)
    return c_lo, c_hi


def _asin_pos_bounds_g(c_num: int, c_den: int, n_terms: int) -> tuple:
    """
    Certified pure-integer (ZERO Fraction / ZERO big-int GCD!) bounds (s_lo, s_hi) at guard scale
    G = 10^24 for G * arcsin(c_num / c_den) where 0 < c_num / c_den <= 1/2.
    Evaluates the positive-term Taylor series at internal scale S = G^2 = 10^48 via the exact
    integer recurrence T_k = T_{k-1} * (2k-1)^2 * x^2 / (2k * (2k+1)), adds the proved geometric
    tail bound T_n / (1 - x_hi^2) (valid since x_hi <= 1/2 => ratio < x_hi^2 <= 1/2), and rounds
    outward ONCE to scale G = 10^24.
    """
    assert 0 < c_num <= c_den and 2 * c_num <= c_den
    assert n_terms >= 20
    S = G2
    x_lo = (c_num * S) // c_den
    x_hi = ceil_div(c_num * S, c_den)
    x2_lo = (x_lo * x_lo) // S
    x2_hi = ceil_div(x_hi * x_hi, S)
    assert 2 * x2_hi <= S
    t_lo = x_lo
    t_hi = x_hi
    s_lo = t_lo
    s_hi = t_hi
    for k in range(1, n_terms):
        m1 = (2 * k - 1) * (2 * k - 1)
        d_k = S * (2 * k) * (2 * k + 1)
        t_lo = (t_lo * m1 * x2_lo) // d_k
        t_hi = ceil_div(t_hi * m1 * x2_hi, d_k)
        s_lo += t_lo
        s_hi += t_hi
    rem_hi = ceil_div(t_hi * S, S - x2_hi)
    s_hi += rem_hi
    assert 0 <= s_lo <= s_hi
    s_lo_g = s_lo // G
    s_hi_g = ceil_div(s_hi, G)
    max_w_g = ceil_div(rem_hi, G) + 4
    assert 0 <= s_lo_g <= s_hi_g and s_hi_g - s_lo_g <= max_w_g, (
        f"_asin_pos_bounds_g width blowup: [{s_lo_g},{s_hi_g}] (diff={s_hi_g - s_lo_g} > {max_w_g})"
    )
    return s_lo_g, s_hi_g


def _asin_pos_bounds_w(c_num: int, c_den: int, n_terms: int) -> tuple:
    """
    Certified pure-integer bounds (s_lo, s_hi) at scale W = 10^16 for
      W * arcsin(c_num / c_den)   where 0 < c_num / c_den <= 1/2.
    """
    g_lo, g_hi = _asin_pos_bounds_g(c_num, c_den, n_terms)
    s_lo = g_lo // SH_G
    s_hi = ceil_div(g_hi, SH_G)
    assert 0 <= s_lo <= s_hi
    return s_lo, s_hi


# Precompute strictly ASCENDING table _NEG_COS_TAB[k] = -c_lo(t_k) <= -W*cos(t_k) on [0, pi_lo/2].
# Since -cos(t) is strictly increasing on [0, pi/2], bisect_right works directly in O(log N)!
_HALF_N = 1024
_COS_TAB_KNOTS = [((k * PI_W_LO) // (2 * _HALF_N)) for k in range(_HALF_N + 1)]
_NEG_COS_TAB = []
for _tk in _COS_TAB_KNOTS:
    _cl, _, _, _ = _cos_sin_w(_tk, _tk, n_terms=16)
    _NEG_COS_TAB.append(-_cl)
assert _NEG_COS_TAB == sorted(_NEG_COS_TAB), "_NEG_COS_TAB must be strictly ascending!"


_LENS_STATS = {"acos_calls": 0, "reg3_iters": 0, "lens_calls": 0, "lens_panels": 0}


def _acos_pos_g(c_num: int, c_den: int) -> tuple:
    """
    Bounded, guaranteed-terminating pure-integer bracket (lo_g, hi_g) at internal guard
    scale G = 10^24 for G * arccos(c_num / c_den) with 0 < c_num <= c_den.
    Three complete regimes with zero unbounded loops:
      - Near +1 (c >= 3/4):  exact half-angle 2*arcsin(sqrt((1-c)/2)) series (40 terms at S=10^48).
      - Near  0 (0 < c <= 1/4): exact arcsin(c) series (40 terms at S=10^48), pi/2 - arcsin(c).
      - Middle (1/4 < c < 3/4): ascending _NEG_COS_TAB + bounded widening + quadratic convex
        tangent/secant contraction (with monotone bisection fallback) at G=10^24,
        explicitly certifying BOTH sound endpoint inequalities.
    """
    assert 0 < c_num <= c_den
    _LENS_STATS["acos_calls"] += 1
    if c_num == c_den:
        return 0, 0

    # Regime 2: c in [3/4, 1) => arccos(c) = 2 * arcsin(sqrt((1 - c)/2))
    if 4 * c_num >= 3 * c_den:
        rad_num_g = (c_den - c_num) * G2
        rad_den_g = 2 * c_den
        k_y = math.isqrt(rad_num_g // rad_den_g)
        k_y_hi = k_y if k_y * k_y * rad_den_g == rad_num_g else k_y + 1
        assert k_y * k_y * rad_den_g <= rad_num_g <= k_y_hi * k_y_hi * rad_den_g
        assert 2 * k_y_hi <= G
        as_lo = _asin_pos_bounds_g(k_y, G, 40)[0] if k_y > 0 else 0
        as_hi = _asin_pos_bounds_g(k_y_hi, G, 40)[1]
        lo_g, hi_g = 2 * as_lo, 2 * as_hi
        assert 0 <= lo_g <= hi_g <= PI_G_HI
        return lo_g, hi_g

    # Regime 1: c in (0, 1/4] => arccos(c) = pi/2 - arcsin(c)
    if 4 * c_num <= c_den:
        s_lo, s_hi = _asin_pos_bounds_g(c_num, c_den, 40)
        lo_g = PI_G_LO // 2 - s_hi
        hi_g = ceil_div(PI_G_HI, 2) - s_lo
        assert 0 <= lo_g <= hi_g <= PI_G_HI
        return lo_g, hi_g

    # Regime 3: c strictly in (1/4, 3/4) => theta in (0.722, 1.318), sin(theta) >= 0.661.
    # EVERY fast tangent/secant candidate is STRICTLY VERIFIED by _cos_sin_k before updating lo_g/hi_g;
    # if any boundary is ambiguous or fast contraction stalls, falls back to the proved monotone bisection
    # + adjacent-point contraction (left_p/right_p verified by _cos_k) with exact 10^-24 certification!
    c_w_hi = ceil_div(c_num * W, c_den)
    idx = bisect_right(_NEG_COS_TAB, -c_w_hi) - 1
    lo_w0 = _COS_TAB_KNOTS[idx] if idx >= 0 else 0
    hi_w0 = _COS_TAB_KNOTS[idx + 1] if 0 <= idx < _HALF_N else (PI_G_HI // 2) // SH_G
    lo_g = lo_w0 * SH_G
    hi_cap = PI_G_HI // 2
    hi_g = min(hi_cap, hi_w0 * SH_G)

    def _eval_pt(t_g: int) -> tuple:
        cl, ch, sl, _ = _cos_sin_k(t_g, t_g, 16)
        return (cl * c_den >= c_num * G), (ch * c_den <= c_num * G), cl, ch, sl

    ok_lo, _, c_lo_l, c_hi_l, s_lo_l = _eval_pt(lo_g)
    if not ok_lo:
        step = 4 * SH_G
        for _ in range(16):
            lo_g = max(0, lo_g - step)
            ok_lo, _, c_lo_l, c_hi_l, s_lo_l = _eval_pt(lo_g)
            if lo_g == 0 or ok_lo:
                break
            step *= 4
    _, ok_hi, c_lo_u, c_hi_u, s_lo_u = _eval_pt(hi_g)
    if not ok_hi:
        step = 4 * SH_G
        for _ in range(16):
            hi_g = min(hi_cap, hi_g + step)
            _, ok_hi, c_lo_u, c_hi_u, s_lo_u = _eval_pt(hi_g)
            if hi_g == hi_cap or ok_hi:
                break
            step *= 4

    # Safe fallback to full [0, hi_cap] if knot-table widening ever failed to bracket c:
    if not (ok_lo and ok_hi):
        lo_g, hi_g = 0, hi_cap
        ok_lo, _, c_lo_l, c_hi_l, s_lo_l = _eval_pt(lo_g)
        _, ok_hi, c_lo_u, c_hi_u, s_lo_u = _eval_pt(hi_g)
    assert ok_lo, f"_acos_pos_g(1/4,3/4) init lo_g failed at {c_num}/{c_den}: lo_g={lo_g} c_lo={c_lo_l} rhs={c_num*G}"
    assert ok_hi, f"_acos_pos_g(1/4,3/4) init hi_g failed at {c_num}/{c_den}: hi_g={hi_g} c_hi={c_hi_u} rhs={c_num*G}"

    # Fast strictly-verified convex tangent + secant phase (up to 12 steps, breaks immediately to proven bisection):
    for _ in range(12):
        span = hi_g - lo_g
        if span <= 16:
            break
        _LENS_STATS["reg3_iters"] += 1
        moved = False
        # 1) Convex tangent upper candidate at lo_g: accepted ONLY if strictly verified by _cos_sin_k(hi)!
        if s_lo_l > 0:
            num_t = c_hi_l * c_den - c_num * G
            if num_t >= 0:
                u_cand = lo_g + ceil_div(num_t * G, c_den * s_lo_l)
                if lo_g < u_cand < hi_g:
                    ok_u, _, cl_c, ch_c, sl_c = _eval_pt(u_cand)
                    if ok_u:
                        hi_g = u_cand
                        c_lo_u, c_hi_u, s_lo_u = cl_c, ch_c, sl_c
                        moved = True
        # 2) Convex secant lower candidate on [lo_g, hi_g]: accepted ONLY if strictly verified by _cos_sin_k(lo)!
        if hi_g - lo_g > 16:
            num_s = c_lo_l * c_den - c_num * G
            den_s = c_hi_l * c_den - c_lo_u * c_den
            if num_s >= 0 and den_s > 0:
                l_cand = lo_g + ((hi_g - lo_g) * num_s) // den_s
                if lo_g < l_cand < hi_g:
                    ok_l, _, cl_c, ch_c, sl_c = _eval_pt(l_cand)
                    if ok_l:
                        lo_g = l_cand
                        c_lo_l, c_hi_l, s_lo_l = cl_c, ch_c, sl_c
                        moved = True
        if not moved or (hi_g - lo_g) > (span // 2):
            break

    # Proved monotone bisection + adjacent-point contraction fallback (guaranteed exact certification):
    for _ in range(80):
        if hi_g - lo_g <= 16:
            break
        mid = (lo_g + hi_g) // 2
        ok_ml, ok_mh, c_lo_m, c_hi_m, s_lo_m = _eval_pt(mid)
        if ok_ml:
            lo_g = mid
            c_lo_l, c_hi_l, s_lo_l = c_lo_m, c_hi_m, s_lo_m
        elif ok_mh:
            hi_g = mid
            c_lo_u, c_hi_u, s_lo_u = c_lo_m, c_hi_m, s_lo_m
        else:
            # Proved adjacent-point contraction on Regime 3 (|cos'(t)| >= 0.661, c_hi_m - c_lo_m <= 20):
            #   |mid/G - arccos(c)| < 20 / (0.661 * G) < 31 / G, so mid - 32 < G*arccos(c) < mid + 32!
            left_p = mid - 32
            if left_p > lo_g and _eval_pt(left_p)[0]:
                lo_g = left_p
            right_p = mid + 32
            if right_p < hi_g and _eval_pt(right_p)[1]:
                hi_g = right_p
            break

    # Final strict outward-widening guard if hi_g/lo_g landed within 1-3 ULPs of G*arccos(c):
    if not _eval_pt(hi_g)[1]:
        for delta in (1, 2, 4, 8, 16, 32, 64):
            cand = min(hi_cap, hi_g + delta)
            if _eval_pt(cand)[1]:
                hi_g = cand
                break
    if not _eval_pt(lo_g)[0]:
        for delta in (1, 2, 4, 8, 16, 32, 64):
            cand = max(0, lo_g - delta)
            if _eval_pt(cand)[0]:
                lo_g = cand
                break

    c_lo_fin, c_hi_fin = _cos_k(lo_g, lo_g, 16)
    assert 0 <= lo_g <= hi_g <= PI_G_HI and hi_g - lo_g <= 64, (
        f"_acos_pos_g width failed at {c_num}/{c_den}: [{lo_g},{hi_g}] (w={hi_g - lo_g})"
    )
    assert c_lo_fin * c_den >= c_num * G, (
        f"_acos_pos_g lo_g cert failed at {c_num}/{c_den}: lo_g={lo_g} c_lo*c_den={c_lo_fin*c_den} < c_num*G={c_num*G}"
    )
    c_lo_fin2, c_hi_fin2 = _cos_k(hi_g, hi_g, 16)
    assert c_hi_fin2 * c_den <= c_num * G, (
        f"_acos_pos_g hi_g cert failed at {c_num}/{c_den}: hi_g={hi_g} c_hi*c_den={c_hi_fin2*c_den} > c_num*G={c_num*G}"
    )
    return lo_g, hi_g


def acos_g_exact(c_num: int, c_den: int) -> tuple:
    """
    100% ZERO-FLOAT, bounded certified bracket (a_lo_g, a_hi_g) at internal guard scale G = 10^24
    for G * arccos(c_num / c_den), for ANY exact rational c_num / c_den in [-1, 1].
    """
    assert c_den > 0 and -c_den <= c_num <= c_den
    if c_num == 0:
        return PI_G_LO // 2, ceil_div(PI_G_HI, 2)
    if c_num == c_den:
        return 0, 0
    if c_num == -c_den:
        return PI_G_LO, PI_G_HI
    if c_num < 0:
        p_lo, p_hi = _acos_pos_g(-c_num, c_den)
        res_lo = max(PI_G_LO // 2, PI_G_LO - p_hi)
        res_hi = min(PI_G_HI, PI_G_HI - p_lo)
        assert 0 <= res_lo <= res_hi <= PI_G_HI and res_hi - res_lo <= 128
        return res_lo, res_hi
    return _acos_pos_g(c_num, c_den)


def acos_w_exact(c_num: int, c_den: int) -> tuple:
    """
    100% ZERO-FLOAT, bounded certified bracket (a_lo_w, a_hi_w) at scale W = 10^16
    for W * arccos(c_num / c_den), for ANY exact rational c_num / c_den in [-1, 1].
    Evaluates at internal guard scale G = 10^24 with ONE final outward rounding to W.
    """
    g_lo, g_hi = acos_g_exact(c_num, c_den)
    lo_w = g_lo // SH_G
    hi_w = ceil_div(g_hi, SH_G)
    if hi_w < lo_w:
        hi_w = lo_w
    assert 0 <= lo_w <= hi_w <= PI_W_HI
    return lo_w, hi_w


def _acos_w_over_sqrt(c_num: int, rad: int) -> tuple:
    """
    Certified two-sided bracket (a_lo_w, a_hi_w) at scale W = 10^16 for
      W * arccos(c_num / sqrt(rad))
    for ANY DIMENSIONLESS integer numerator c_num and positive integer radicand rad > 0
    with |c_num| <= sqrt(rad) (strictly asserted, ZERO silent clamping!).
    Uses root = isqrt(rad) <= sqrt(rad) <= r_hi with exact sign-dependent monotonicity.
    """
    assert rad > 0
    root = math.isqrt(rad)
    r_hi = root if root * root == rad else root + 1
    assert root * root <= rad <= r_hi * r_hi
    assert -root <= c_num <= root, f"_acos_w_over_sqrt out-of-domain numerator: |{c_num}| > {root}"

    def _checked_acos(num: int, den: int) -> tuple:
        assert den > 0 and -den <= num <= den, f"_checked_acos out of [-1,1]: {num}/{den}"
        f = Fraction(num, den)
        return acos_w_exact(f.numerator, f.denominator)

    if c_num >= 0:
        # 0 <= c_num / r_hi <= c_num / sqrt(rad) <= c_num / root <= 1
        # => acos(c_num / root) <= acos(c_num / sqrt(rad)) <= acos(c_num / r_hi)
        lo_w = _checked_acos(c_num, root)[0]
        hi_w = _checked_acos(c_num, r_hi)[1]
    else:
        # -1 <= c_num / root <= c_num / sqrt(rad) <= c_num / r_hi <= 0
        # => acos(c_num / r_hi) <= acos(c_num / sqrt(rad)) <= acos(c_num / root)
        lo_w = _checked_acos(c_num, r_hi)[0]
        hi_w = _checked_acos(c_num, root)[1]
    assert 0 <= lo_w <= hi_w <= PI_W_HI
    return lo_w, hi_w


def k3d_triangle_w_bounds(A_i: int, u_i: int, v_i: int) -> int:
    """
    Route 2A: 128-bit (W = 10^16) pure-integer lower bound for U * K_3D(A_i/U, u_i/U, v_i/U),
    where K_3D(A, u, v) = P(Y.Z <= A, Y.e <= u, Z.e <= v), using the direct spherical-triangle
    excess formula (NO FP_TABLE, NO Q_2).
    Exact symmetry convention (matching gain.py / gain_arb.py):
      1) Sort the three probability cosine thresholds FIRST: s <= t <= u = sorted(A, u, v),
         because K_3D(A, u, v) is S_3-symmetric in (A, u, v).
      2) Set directed triangle variables (s_w, C_w, D_w) = (s, -t, -u) * W_OVER_U,
         so D_w <= C_w and s_w + D_w <= 0 (the directed partial-overlap integral over z in [D, s]).
      3) Take max(bound, triangle_bound), where bound = (W + s_w) * max(0, t_w + u_w) / (4 * W)
         follows from Q_2(z; t, u) = (t + u)/2 + P(c.a > t, c.b > u | a.b = z) >= (t + u)/2.
    """
    A_c = max(-U, min(U, A_i))
    u_c = max(-U, min(U, u_i))
    v_c = max(-U, min(U, v_i))
    s_c, t_c, u_c = sorted((A_c, u_c, v_c))
    if s_c <= -U:
        return 0
    if u_c >= U:
        return ((U + s_c) * (U + t_c)) // (4 * U)
    if t_c >= U:
        return ((U + s_c) * (U + u_c)) // (4 * U)
    if s_c >= U:
        return ((U + t_c) * (U + u_c)) // (4 * U)

    s_w = s_c * W_OVER_U
    t_w = t_c * W_OVER_U
    u_w = u_c * W_OVER_U
    C_w = -t_w
    D_w = -u_w
    assert -W < s_w <= t_w <= u_w < W and D_w <= C_w

    bound_num = (W + s_w) * max(0, t_w + u_w)
    bound_u = (bound_num * U) // (4 * W2)

    base = max(0, s_w - D_w) * (W - C_w)
    q = s_w * D_w
    r2 = (W2 - s_w * s_w) * (W2 - D_w * D_w)
    p = C_w * W - q

    if p * p >= r2:
        if p < 0:
            # Full partial-overlap regime (T = pi): exact closed form
            corr = -(C_w * W + q) - ((W - C_w) * abs(s_w - D_w)) // 2 + ((W + C_w) * abs(s_w + D_w)) // 2
            num_lo = base + max(0, corr)
        else:
            num_lo = base
        tri_u = (num_lo * U) // (4 * W2)
        return bound_u if bound_u >= tri_u else tri_u

    z_lo = math.isqrt(r2 - p * p)
    # Exact spherical-triangle dihedral cosines (dimensionless integer ratios, identical to triple.py / gain_arb.py):
    #   cos(theta) = p / sqrt(r2)                              (num: W^2, sqrt(rad): W^2)
    # For phi and psi, pass the numerator and the square of the denominator.
    # The factor W^2 is included in both squared denominators below.
    # The inverse cosine routine checks the admissible range.
    # The denominator squares are W^2*(W - C_w)^2*r2
    # and W^2*(W + C_w)^2*r2 respectively.
    th_lo, th_hi = _acos_w_over_sqrt(p, r2)
    ph_lo, ph_hi = _acos_w_over_sqrt((W2 - q) * p - r2, W2 * ((W - C_w) ** 2) * r2)
    ps_lo, ps_hi = _acos_w_over_sqrt((W2 + q) * p + r2, W2 * ((W + C_w) ** 2) * r2)

    cq = C_w * W + q
    term_th = cq * (th_hi if cq >= 0 else th_lo)
    term_ph = (W - C_w) * abs(s_w - D_w) * ph_hi  # minus sign -> use upper bound ph_hi
    term_ps = (W + C_w) * abs(s_w + D_w) * ps_lo  # plus sign  -> use lower bound ps_lo

    v_lo = 2 * z_lo * W - 2 * term_th - term_ph + term_ps
    num_lo = base + (v_lo // (2 * PI_W_HI) if v_lo > 0 else 0)
    tri_u = (num_lo * U) // (4 * W2)
    return bound_u if bound_u >= tri_u else tri_u


# =============================================================================
# 3. Route 2B: Direct 1D Gauss-Bonnet Spherical-Lens Integral on gamma in [acos(A), pi]
# =============================================================================

def _half_bounds_w(n_ex: int, lower_only: bool) -> tuple:
    """
    Certified two-sided bracket (v_lo, v_hi) at scale W = 10^16 for W * (n_ex / (2*W)) = n_ex / 2.
    Always proves two-sided containment 2*v_lo <= n_ex <= 2*v_hi (0 <= v_hi - v_lo <= 1) on the full
    bracket before selecting (v_lo, v_lo) when lower_only=True or (v_lo, v_hi) when lower_only=False.
    """
    assert n_ex >= 0
    v_lo = n_ex // 2
    v_hi = ceil_div(n_ex, 2)
    assert 2 * v_lo <= n_ex <= 2 * v_hi and 0 <= v_hi - v_lo <= 1
    return (v_lo, v_lo) if lower_only else (v_lo, v_hi)


def _ov_acute_bounds_w(ua_w: int, ta_w: int, za_w: int, lower_only: bool = False) -> tuple:
    """
    Certified pure-integer bracket (lo_w, hi_w) at scale W = 10^16 for
      W * CapOverlap_acute(acos(ua_w/W), acos(ta_w/W); acos(za_w/W))
    where 0 <= ua_w <= W, 0 <= ta_w <= W, -W <= za_w <= W (STRICTLY ACUTE caps, ZERO silent clamping!).
    Exact spherical-sector inclusion-exclusion:
      ov_acute(u_a, t_a; z_a) = (pi - Gamma - u_a * B_1 - t_a * B_2) / (2*pi),
    where B_1 is the interior angle at vertex a (opposite side beta = acos(t_a), multiplies u_a = cos(alpha)),
          B_2 is the interior angle at vertex b (opposite side alpha = acos(u_a), multiplies t_a = cos(beta)),
          Gamma is the interior angle at intersection p (opposite side gamma = acos(z_a)).
    Exact 0-ULP algebraic containment and disjointness/external-tangency are handled in closed form
    at scale W before any division by sin(alpha), sin(beta), sin(gamma) > 0.
    """
    assert 0 <= ua_w <= W and 0 <= ta_w <= W and -W <= za_w <= W
    if ua_w >= W or ta_w >= W or za_w <= -W:
        return 0, 0
    if za_w >= W:
        m_w = ua_w if ua_w >= ta_w else ta_w
        return _half_bounds_w(W - m_w, lower_only)

    d_zu = W * za_w - ua_w * ta_w
    r2_ut = (W2 - ua_w * ua_w) * (W2 - ta_w * ta_w)
    if d_zu <= 0 and d_zu * d_zu >= r2_ut:
        return 0, 0
    if d_zu >= 0 and d_zu * d_zu >= r2_ut:
        m_w = ua_w if ua_w >= ta_w else ta_w
        return _half_bounds_w(W - m_w, lower_only)

    # Evaluate interior kernel at guard scale G = 10^24 (10^8x finer than W = 10^16)
    # with ONE final outward rounding to scale W = 10^16 (ZERO precision loss in angle sums!):
    sa2 = W2 - ua_w * ua_w
    sb2 = W2 - ta_w * ta_w
    sg2 = W2 - za_w * za_w
    assert sa2 > 0 and sb2 > 0 and sg2 > 0
    sh2 = SH_G * SH_G
    sa2_g, sb2_g, sg2_g = sa2 * sh2, sb2 * sh2, sg2 * sh2
    sa_lo_g = math.isqrt(sa2_g)
    sa_hi_g = sa_lo_g if sa_lo_g * sa_lo_g == sa2_g else sa_lo_g + 1
    sb_lo_g = math.isqrt(sb2_g)
    sb_hi_g = sb_lo_g if sb_lo_g * sb_lo_g == sb2_g else sb_lo_g + 1
    sg_lo_g = math.isqrt(sg2_g)
    sg_hi_g = sg_lo_g if sg_lo_g * sg_lo_g == sg2_g else sg_lo_g + 1

    ua_g, ta_g, za_g = ua_w * SH_G, ta_w * SH_G, za_w * SH_G

    # Dimensionless cosine c_num / true_den with d_lo_g <= true_den_g <= d_hi_g (scale G^2).
    # Strictly asserts |c_num| <= d_hi_g (proving |true_cos| <= 1 with ZERO silent clamping!).
    def _ang_from_rat_g(c_num: int, d_lo_g: int, d_hi_g: int) -> tuple:
        assert d_lo_g > 0 and d_hi_g >= d_lo_g
        assert abs(c_num) <= d_hi_g, f"_ang_from_rat_g out-of-domain cosine: |{c_num}| > {d_hi_g}"
        if c_num >= 0:
            a_lo = acos_g_exact(c_num, d_hi_g)[0]
            a_hi = 0 if c_num > d_lo_g else acos_g_exact(c_num, d_lo_g)[1]
        else:
            a_lo = PI_G_LO if -c_num > d_lo_g else acos_g_exact(c_num, d_lo_g)[0]
            a_hi = acos_g_exact(c_num, d_hi_g)[1]
        return a_lo, a_hi

    # Exact coefficient pairing:
    #   B_1 (at a, opposite beta=acos(ta)) has cos(B_1) = (ta - ua*za) / (sin(alpha)*sin(gamma)), multiplies ua!
    #   B_2 (at b, opposite alpha=acos(ua)) has cos(B_2) = (ua - ta*za) / (sin(beta)*sin(gamma)), multiplies ta!
    #   Gamma (at p, opposite gamma) has cos(Gamma) = (za - ua*ta) / (sin(alpha)*sin(beta)).
    b1_lo_g, b1_hi_g = _ang_from_rat_g(G * ta_g - ua_g * za_g, sa_lo_g * sg_lo_g, sa_hi_g * sg_hi_g)
    b2_lo_g, b2_hi_g = _ang_from_rat_g(G * ua_g - ta_g * za_g, sb_lo_g * sg_lo_g, sb_hi_g * sg_hi_g)
    ga_lo_g, ga_hi_g = _ang_from_rat_g(G * za_g - ua_g * ta_g, sa_lo_g * sb_lo_g, sa_hi_g * sb_hi_g)

    # Exact scale at G: every term G*(PI_G - ga), ua_g*b1, ta_g*b2 has scale G^2;
    # dividing by 2*PI_G (scale G) yields scale G; ONE outward rounding gives scale W!
    num_lo_g = G * (PI_G_LO - ga_hi_g) - ua_g * b1_hi_g - ta_g * b2_hi_g
    p_lo_g = num_lo_g // (2 * PI_G_HI) if num_lo_g > 0 else 0
    c_lo = 0 if p_lo_g <= 0 else (W if p_lo_g >= G else (p_lo_g // SH_G))
    if lower_only:
        return c_lo, c_lo
    num_hi_g = G * (PI_G_HI - ga_lo_g) - ua_g * b1_lo_g - ta_g * b2_lo_g
    assert num_hi_g >= 0, f"_ov_acute_bounds_w negative upper numerator: {num_hi_g}"
    p_hi_g = ceil_div(num_hi_g, 2 * PI_G_LO) if num_hi_g > 0 else 0
    c_hi = 0 if p_hi_g <= 0 else (W if p_hi_g >= G else ceil_div(p_hi_g, SH_G))
    if c_hi < c_lo:
        c_hi = c_lo
    assert 0 <= c_lo <= c_hi <= W
    return c_lo, c_hi


def _lens3_prob_from_cos_w(t_w: int, u_w: int, g_w: int, lower_only: bool = False) -> tuple:
    """
    Certified pure-integer bracket (lo_w, hi_w) at scale W = 10^16 for
      W * P(c.a <= t_w/W, c.b <= u_w/W | a.b = g_w/W)
    for ALL t_w, u_w, g_w in [-W, W] (ALL return paths strictly at scale W, ZERO silent clamping!).
    Exact 4-quadrant set reduction to strictly acute caps (_ov_acute_bounds_w) avoids any
    obtuse-cap sign flip or negative overlap artifact near gamma = pi.
    """
    assert -W <= t_w <= W and -W <= u_w <= W and -W <= g_w <= W
    # Exact closed-form degenerate boundaries (ALL at scale W):
    #   t=-W or u=-W: Q_2 == 0 identically;
    #   t=+W:         c.a <= 1 always => Q_2 == (1 + u) / 2;
    #   u=+W:         c.b <= 1 always => Q_2 == (1 + t) / 2;
    #   g=-W (gamma=pi, antipodal):  P(c.a<=t, c.(-a)<=u) = max(0, t + u) / 2;
    #   g=+W (gamma=0,  coincident): P(c.a<=t, c.a<=u)    = (1 + min(t, u)) / 2.
    if t_w <= -W or u_w <= -W:
        return 0, 0
    if t_w >= W:
        return _half_bounds_w(W + u_w, lower_only)
    if u_w >= W:
        return _half_bounds_w(W + t_w, lower_only)
    if g_w <= -W:
        return _half_bounds_w(max(0, t_w + u_w), lower_only)
    if g_w >= W:
        return _half_bounds_w(W + (t_w if t_w < u_w else u_w), lower_only)

    # Strict interior: t_w, u_w, g_w in (-W, W) — exact 4-quadrant reduction to strictly acute caps:
    if t_w >= 0 and u_w >= 0:
        ov_lo, ov_hi = _ov_acute_bounds_w(t_w, u_w, g_w, lower_only=lower_only)
        s_tu = t_w + u_w
        c_lo = s_tu // 2 + ov_lo
        if c_lo > W:
            c_lo = W
        if lower_only:
            return c_lo, c_lo
        c_hi = ceil_div(s_tu, 2) + ov_hi
        if c_hi > W:
            c_hi = W
    elif t_w < 0 and u_w >= 0:
        # Subtracting ov_hi requires the UPPER bound ov_hi even when lower_only=True!
        ov_lo, ov_hi = _ov_acute_bounds_w(-t_w, u_w, -g_w, lower_only=False)
        s_base = W + t_w
        c_lo = s_base // 2 - ov_hi
        if c_lo < 0:
            c_lo = 0
        if lower_only:
            return c_lo, c_lo
        c_hi = ceil_div(s_base, 2) - ov_lo
        if c_hi < 0:
            c_hi = 0
    elif t_w >= 0 and u_w < 0:
        # Subtracting ov_hi requires the UPPER bound ov_hi even when lower_only=True!
        ov_lo, ov_hi = _ov_acute_bounds_w(t_w, -u_w, -g_w, lower_only=False)
        s_base = W + u_w
        c_lo = s_base // 2 - ov_hi
        if c_lo < 0:
            c_lo = 0
        if lower_only:
            return c_lo, c_lo
        c_hi = ceil_div(s_base, 2) - ov_lo
        if c_hi < 0:
            c_hi = 0
    else:
        c_lo, c_hi = _ov_acute_bounds_w(-t_w, -u_w, g_w, lower_only=lower_only)

    if c_hi < c_lo:
        c_hi = c_lo
    assert 0 <= c_lo <= c_hi <= W
    return c_lo, c_hi


def _sin_gamma_bounds_w(gamma_w: int) -> tuple:
    """
    Certified (s_lo, s_hi) for W * sin(gamma_w / W) on 0 <= gamma_w <= PI_W_LO (< pi strictly).
    Across pi-reflection (gamma_w > PI_W_HI // 2), t_lo <= pi*W - gamma_w <= t_hi and sin is strictly
    increasing on [0, pi/2), so sin(gamma_w/W) in [sin(t_lo/W), sin(t_hi/W)]. Evaluating the point
    lower bound at t_lo and upper bound at t_hi eliminates interval-dependency widening near pi/2
    while preserving strict containment!
    """
    assert 0 <= gamma_w <= PI_W_LO
    if gamma_w <= PI_W_HI // 2:
        _, _, sl, sh = _cos_sin_w(gamma_w, gamma_w, 16)
    else:
        t_lo = PI_W_LO - gamma_w
        t_hi = PI_W_HI - gamma_w
        assert 0 <= t_lo <= t_hi <= PI_W_HI // 2
        _, _, sl, _ = _cos_sin_w(t_lo, t_lo, 16)
        _, _, _, sh = _cos_sin_w(t_hi, t_hi, 16)
    assert 0 <= sl <= sh <= W, f"_sin_gamma_bounds_w({gamma_w}) out of [0,W]: [{sl},{sh}]"
    return sl, sh


def _cos_gamma_bounds_w(gamma_w: int) -> tuple:
    """
    Certified (c_lo, c_hi) for W * cos(gamma_w / W) for any gamma_w in [0, PI_W_HI] via [0, pi/2] reduction.
    For gamma_w > PI_W_HI // 2 (strictly > pi/2), t_lo <= pi*W - gamma_w <= t_hi and cos is strictly
    decreasing on [0, pi/2), so:
      -cos_hi(t_lo) <= -W*cos(t_lo/W) <= W*cos(gamma_w/W) <= -W*cos(t_hi/W) <= -cos_lo(t_hi).
    Intersected with the proved range [-W, 0], strictly guaranteeing containment and non-emptiness!
    """
    assert 0 <= gamma_w <= PI_W_HI
    if gamma_w <= PI_W_HI // 2:
        cl, ch, _, _ = _cos_sin_w(gamma_w, gamma_w, 16)
        r_lo = 0
        r_hi = W
    else:
        t_lo = max(0, PI_W_LO - gamma_w)
        t_hi = max(0, PI_W_HI - gamma_w)
        assert 0 <= t_lo <= t_hi <= PI_W_HI // 2
        _, ch_lo_pt, _, _ = _cos_sin_w(t_lo, t_lo, 16)
        cl_hi_pt, _, _, _ = _cos_sin_w(t_hi, t_hi, 16)
        cl, ch = -ch_lo_pt, -cl_hi_pt
        r_lo = -W
        r_hi = 0
    c_lo = max(r_lo, cl)
    c_hi = min(r_hi, ch)
    assert -W <= r_lo <= c_lo <= c_hi <= r_hi <= W, (
        f"_cos_gamma_bounds_w({gamma_w}) empty intersection: [{cl},{ch}] & [{r_lo},{r_hi}]"
    )
    return c_lo, c_hi


def k3d_lens_1d_bounds(
    A_i: int, u_i: int, v_i: int, n_steps: int = 32, max_panels: int = 1024, stop_below_lo=None
) -> tuple:
    """
    Route 2B: Direct 1D pure-integer Riemann integral (lower, upper) at scale U = 10^8 for
      K_3D(A, u, v) = (1/2) * int_{arccos(A)}^{pi} P(c.a <= t, c.b <= u | a.b = cos(gamma)) * sin(gamma) dgamma
    where s <= t <= u are sorted (A/u/v).
    Integrates directly in gamma (COMPLETELY DIFFERENT variable and integrand from Route 1's Q_2(z)!):
      - Disjoint tail [max(g0, g_max), pi]: integrand == 0 identically;
      - Contained head [g0, min(pi, g_min)]: integrand == (1 + min(t, u))/2 identically,
        integral == ((1 + min(t, u))/2) * (cos(g0) - cos(g1)) / 2 (EXACT closed form!);
      - Overlap interval [g_lo, g_hi]: since L_3(alpha, beta; gamma)/(4*pi) is monotone nonincreasing
        in gamma and sin(gamma) >= 0, left-endpoint sum <= true <= right-endpoint sum!
    """
    s, t, u = sorted(max(-U, min(U, x)) for x in (A_i, u_i, v_i))
    if s <= -U or t <= -U or u <= -U:
        return 0, 0
    if u >= U:
        num_ex, den_ex = (U + s) * (U + t), 4 * U
        return num_ex // den_ex, ceil_div(num_ex, den_ex)
    if t >= U:
        num_ex, den_ex = (U + s) * (U + u), 4 * U
        return num_ex // den_ex, ceil_div(num_ex, den_ex)
    if s >= U:
        num_ex, den_ex = (U + t) * (U + u), 4 * U
        return num_ex // den_ex, ceil_div(num_ex, den_ex)

    s_w, t_w, u_w = s * W_OVER_U, t * W_OVER_U, u * W_OVER_U
    g0_lo, g0_hi = acos_w_exact(s_w, W)
    a_lo, a_hi = acos_w_exact(t_w, W)
    b_lo, b_hi = acos_w_exact(u_w, W)
    pi_lo, pi_hi = PI_W_LO, PI_W_HI

    # Exact 3-regime decomposition of f(gamma) = P(c.a <= t, c.b <= u | a.b = cos(gamma)) on [g0, pi]:
    #   Regime 1 [0, |alpha - beta|]:                          f = (1 + min(t, u)) / 2 (empty here since g0 >= alpha >= |alpha - beta|)
    #   Regime 2 [|alpha - beta|, min(pi, alpha+beta, 2pi-a-b)]: f = (pi - gamma_ang - cos(a)*b1 - cos(b)*b2) / (2*pi) (nonincreasing!)
    #   Regime 3 [min(pi, alpha+beta, 2pi-a-b), pi]:           f = max(0, t + u) / 2 (exact constant closed form!)
    gmax_lo = min(pi_lo, a_lo + b_lo, 2 * pi_lo - a_hi - b_hi)
    gmax_hi = min(pi_hi, a_hi + b_hi, 2 * pi_hi - a_lo - b_lo)
    int_start_lo, int_start_hi = g0_hi, g0_lo
    int_end_lo, int_end_hi = gmax_lo, gmax_hi

    # All integral terms (Regime-3 tail, Regime-2 panels, outer overhang) share ONE exact scale W^2 = 10^32,
    # converted ONCE at the end to scale U = 10^8 via exact divisor W2_PER_U = W^2 // U = 10^24.
    W2_PER_U = W2 // U
    assert W2 == W2_PER_U * U

    # Regime 3 exact closed-form tail integral at scale W^2 (combined with Riemann sum BEFORE final U rounding!):
    #   (1/2) * int_{cos(ov_end)}^{-1} max(0, t + u)/2 dz = max(0, t + u) * (1 + cos(ov_end)) / 4.
    # Since int_end_lo <= ov_end <= int_end_hi and cos is strictly decreasing:
    #   cos(int_end_hi) <= cos(ov_end) <= cos(int_end_lo).
    # Thus lower bound uses c_end_lo = cos_lo(int_end_hi); upper bound uses c_end_hi = cos_hi(int_end_lo)!
    tail_lo_w2 = 0
    tail_hi_w2 = 0
    if t_w + u_w > 0:
        c_end_lo, _ = _cos_gamma_bounds_w(min(pi_hi, int_end_hi))
        _, c_end_hi = _cos_gamma_bounds_w(min(pi_hi, int_end_lo))
        tail_lo_w2 = ((t_w + u_w) * max(0, W + c_end_lo)) // 4
        tail_hi_w2 = ceil_div((t_w + u_w) * max(0, W + c_end_hi), 4)

    half_pi_lo = pi_lo // 2
    half_pi_hi = ceil_div(pi_hi, 2)
    trig_cache = {}
    panel_evals = [0]

    def _trig_at(gw: int) -> tuple:
        res = trig_cache.get(gw)
        if res is None:
            cl, ch = _cos_gamma_bounds_w(gw)
            sl, sh = _sin_gamma_bounds_w(gw) if gw <= PI_W_LO else (0, 0)
            res = (cl, ch, sl, sh)
            trig_cache[gw] = res
        return res

    def _panel_bounds(a_w: int, b_w: int, is_inner: bool = True) -> tuple:
        """
        Certified pure-integer (lo_w2, hi_w2) at scale W^2 for
          W^2 * (1/2) * int_{a_w/W}^{b_w/W} f(gamma) * sin(gamma) dgamma
        where f(gamma) = P(c.a <= t, c.b <= u | a.b = cos(gamma)) is NONINCREASING in gamma!
        On [a_w, b_w] (a_w < b_w):
          cos(b_w) <= cos(gamma) <= cos(a_w)  ==>  f(b_w) <= f(gamma) <= f(a_w).
        Thus LOWER bound uses f_lo(b_w) via cb_lo; UPPER bound uses f_hi(a_w) via ca_hi!
        Dimensional check: plb, sin_lo, width are at scale W => product is scale W^3 => / (2*W) is scale W^2!
        """
        assert b_w > a_w
        panel_evals[0] += 1
        width = b_w - a_w
        _, ca_hi, sa_lo, sa_hi = _trig_at(a_w)
        cb_lo, _, sb_lo, sb_hi = _trig_at(b_w)

        # Monotone sin(gamma) bounds on [a_w/W, b_w/W]:
        if b_w <= half_pi_lo:
            sin_lo, sin_hi = sa_lo, sb_hi
        elif a_w >= half_pi_hi:
            sin_lo, sin_hi = sb_lo, sa_hi
        else:
            sin_lo = sa_lo if sa_lo < sb_lo else sb_lo
            sin_hi = W

        if is_inner:
            plb, _ = _lens3_prob_from_cos_w(t_w, u_w, cb_lo, lower_only=True)
            _, pha = _lens3_prob_from_cos_w(t_w, u_w, ca_hi, lower_only=False)
        else:
            # Outer overhang sliver: trivial sound bounds [0, 1] on f(gamma) avoid boundary kinks
            plb = 0
            pha = W

        assert 0 <= plb <= pha <= W
        lo_v = (plb * sin_lo * width) // (2 * W)
        hi_v = ceil_div(pha * sin_hi * width, 2 * W)
        assert 0 <= lo_v <= hi_v, f"_panel_bounds inverted: lo_v={lo_v} > hi_v={hi_v}"
        return lo_v, hi_v

    # Adaptive 1D Gauss-Bonnet panel refinement on the inner interval [int_start_lo, int_end_lo]:
    r2_lo_w2 = 0
    r2_hi_w2 = 0
    span_lo = int_end_lo - int_start_lo
    if span_lo > 0:
        n0 = min(n_steps, span_lo)
        panels = []
        for k in range(n0):
            ak = int_start_lo + (k * span_lo) // n0
            bk = int_end_lo if k == n0 - 1 else int_start_lo + ((k + 1) * span_lo) // n0
            if bk > ak:
                lk, uk = _panel_bounds(ak, bk)
                panels.append((ak, bk, lk, uk))
                r2_lo_w2 += lk
                r2_hi_w2 += uk
        while panels and len(panels) < max_panels:
            if stop_below_lo is not None and ((tail_lo_w2 + r2_lo_w2) // W2_PER_U) >= stop_below_lo:
                break
            best_idx = -1
            best_gap = 0
            for idx, (_, _, lk, uk) in enumerate(panels):
                gap = uk - lk
                if gap > best_gap:
                    best_gap = gap
                    best_idx = idx
            if best_idx < 0 or best_gap == 0:
                break
            ak, bk, lk, uk = panels.pop(best_idx)
            mid = (ak + bk) // 2
            if mid <= ak or mid >= bk:
                panels.append((ak, bk, lk, uk))
                break
            r2_lo_w2 -= lk
            r2_hi_w2 -= uk
            l1, u1 = _panel_bounds(ak, mid)
            l2, u2 = _panel_bounds(mid, bk)
            panels.append((ak, mid, l1, u1))
            panels.append((mid, bk, l2, u2))
            r2_lo_w2 += l1 + l2
            r2_hi_w2 += u1 + u2

    # Outer-interval slack for rigorous upper bound: [int_start_hi, int_end_hi] \ [int_start_lo, int_end_lo].
    # For any overhang segment [seg_a, seg_b] with 0 <= seg_a < seg_b <= pi_hi:
    #   - If seg_b <= pi_lo (< pi strictly): evaluate via _panel_bounds(seg_a, seg_b, is_inner=False);
    #   - If seg_b > pi_lo (may reach true pi in [pi_lo/W, pi_hi/W]): since 0 <= f(gamma) <= 1 and
    #     0 <= sin(gamma) <= 1 on [0, pi], the ENTIRE positive tail on [seg_a/W, min(pi, seg_b/W)]
    #     has length <= (seg_b - seg_a)/W and integral <= (seg_b - seg_a)/(2*W), giving the proved
    #     scale-W^2 upper bound ceil_div(W * (seg_b - seg_a), 2) with ZERO dropped positive tail
    #     and ZERO pi-overshoot!
    extra_hi_w2 = 0
    if int_end_hi > int_start_hi:
        for seg_a, seg_b in (
            (int_start_hi, min(int_end_hi, int_start_lo)),
            (max(int_start_hi, int_end_lo), int_end_hi),
        ):
            if seg_b > seg_a:
                if seg_b <= pi_lo:
                    _, eu = _panel_bounds(seg_a, seg_b, is_inner=False)
                else:
                    eu = ceil_div(W * (seg_b - seg_a), 2)
                extra_hi_w2 += eu

    head_part_lo = (tail_lo_w2 + r2_lo_w2) // W2_PER_U
    head_part_hi = ceil_div(tail_hi_w2 + r2_hi_w2 + extra_hi_w2, W2_PER_U)
    assert 0 <= head_part_lo <= head_part_hi <= U
    _LENS_STATS["lens_calls"] += 1
    _LENS_STATS["lens_panels"] += panel_evals[0]
    return head_part_lo, head_part_hi


# =============================================================================
# 4. Route 2C: Pure-Integer Monotone Interval B&B + Rational Discriminant B_q^2 <= A_q*C_q
#    (ZERO kinks, ZERO derivatives, ZERO d0*, ZERO sqrt/isqrt!)
# =============================================================================

def _eval_R_num_int(p: int, q: int, v_i: int, e_i: int, C_i: int, B_i: int) -> int:
    """
    Exact integer numerator of R(D) at D = p / q (p > 0, q > 0) over common denominator Q = 200 * U * q:
      R(D) = max(D, min(B, max(C, min(m + (33/50)*D, b + (3/4)*D))))
    with physical parameters m = v_i/(200*U), b = e_i/(100*U), C = C_i/U, B = B_i/U:
      (200*U*q) * D        = 200 * U * p
      (200*U*q) * B        = 200 * B_i * q
      (200*U*q) * C        = 200 * C_i * q
      (200*U*q) * (m + cD) = v_i * q + 132 * U * p      (since 200 * 33/50 = 132)
      (200*U*q) * (b + aD) = 2 * e_i * q + 150 * U * p  (since 200 * 3/4 = 150)
    All five terms are homogeneous of degree 1 in (p, q): _eval_R_num_int(k*p, k*q, ...) == k * _eval_R_num_int(p, q, ...).
    """
    assert p > 0 and q > 0
    s1 = v_i * q + 132 * U * p
    s2 = 2 * e_i * q + 150 * U * p
    sC = 200 * C_i * q
    sB = 200 * B_i * q
    sD = 200 * U * p
    return max(sD, min(sB, max(sC, min(s1, s2))))


def verify_cos_min_bnb_int(
    l_i: int, h_i: int, rho_den_i: int, v_i: int, e_i: int, C_i: int, B_i: int, target_i: int
) -> bool:
    """
    Independent zero-float, zero-sqrt proof that
      min_{D in [l_i/U, h_i/U]} (L^2 + D^2 - R(D)^2) / (2*L*D) >= target_i / U
    via pure-integer monotone interval branch-and-bound + exact rational quadratic
    discriminant B_q^2 <= A_q * C_q on breakpoint-free leaves!
    """
    assert l_i > 0 and h_i >= l_i and rho_den_i > 0 and C_i > 0 and B_i >= C_i
    if l_i == h_i:
        rl = _eval_R_num_int(l_i, U, v_i, e_i, C_i, B_i)
        n_pt = (rho_den_i * 200 * U) ** 2 + (l_i * 200 * U) ** 2 - rl * rl
        return n_pt >= target_i * 80000 * U * rho_den_i * l_i

    # Exact cross-multiplied check for ALL 9 rational breakpoints k_j = num / (den * U):
    #   k_1 = C_i/U, k_2 = B_i/U, k_3 = v_i/(68*U), k_4 = e_i/(25*U),
    #   k_5 = (200*C_i - v_i)/(132*U), k_6 = (200*B_i - v_i)/(132*U),
    #   k_7 = (100*C_i - e_i)/(75*U),  k_8 = (100*B_i - e_i)/(75*U),
    #   k_9 = (v_i - 2*e_i)/(18*U).
    bp_specs = (
        (C_i, 1), (B_i, 1), (v_i, 68), (e_i, 25),
        (200 * C_i - v_i, 132), (200 * B_i - v_i, 132),
        (100 * C_i - e_i, 75), (100 * B_i - e_i, 75),
        (v_i - 2 * e_i, 18),
    )

    def _no_bp_in_open(a_p: int, b_p: int, q: int) -> bool:
        # True iff for all 9 k_j = num / (den * U): num*q <= a_p*den*U or num*q >= b_p*den*U
        for num, den in bp_specs:
            lhs = num * q
            if a_p * den * U < lhs < b_p * den * U:
                return False
        return True

    # Check exact endpoints first:
    for p_ep in (l_i, h_i):
        r_ep = _eval_R_num_int(p_ep, U, v_i, e_i, C_i, B_i)
        n_ep = (rho_den_i * 200 * U) ** 2 + (p_ep * 200 * U) ** 2 - r_ep * r_ep
        if n_ep < target_i * 80000 * U * rho_den_i * p_ep:
            return False

    # Adaptive dyadic interval branch-and-bound + exact kink splitting:
    stack = [(l_i, h_i, U, 0)]
    while stack:
        a_p, b_p, q, depth = stack.pop()
        assert 0 < a_p < b_p and q > 0
        ra = _eval_R_num_int(a_p, q, v_i, e_i, C_i, B_i)
        rb = _eval_R_num_int(b_p, q, v_i, e_i, C_i, B_i)
        assert 0 < ra <= rb  # R(D) > 0 is proved monotone nondecreasing!

        # Monotone interval lower bound on (L^2 + D^2 - R(D)^2) * (200 * U * q)^2:
        #   2 * (rho/U) * (target/U) * (p/q) * (200*U*q)^2 == 80000 * target * rho * q * p
        n_lo = (rho_den_i * 200 * q) ** 2 + (a_p * 200 * U) ** 2 - rb * rb
        d_mult = target_i * 80000 * q * rho_den_i
        if n_lo >= 0:
            if n_lo >= d_mult * b_p:
                continue
        else:
            if n_lo >= d_mult * a_p:
                continue

        # Exact breakpoint-free rational quadratic check Q_quad(D) = A_q*D^2 - 2*B_q*D + C_q >= 0 on [a_D, b_D]:
        #   With a_D = a_p/q, b_D = b_p/q, dx = b_p - a_p:
        #     alpha = (ra * b_p - rb * a_p) / (200 * U * q * dx),
        #     beta  = (rb - ra)             / (200 * U * dx)       in {0, 33/50, 3/4, 1}.
        #   Note: q cancels in beta because b_D - a_D = dx / q while R(b_D) - R(a_D) = (rb - ra) / (200 * U * q).
        if _no_bp_in_open(a_p, b_p, q):
            dx = b_p - a_p
            Q_al = 200 * U * q * dx
            Q_be = 200 * U * dx
            al_n = ra * b_p - rb * a_p
            be_n = rb - ra
            assert 0 <= be_n <= Q_be and be_n in (0, 132 * U * dx, 150 * U * dx, 200 * U * dx), (
                f"B&B breakpoint-free slope invariant failed: be_n={be_n}, dx={dx}, U={U}"
            )
            L_f = Fraction(rho_den_i, U)
            t_f = Fraction(target_i, U)
            al_f = Fraction(al_n, Q_al)
            be_f = Fraction(be_n, Q_be)
            aD = Fraction(a_p, q)
            bD = Fraction(b_p, q)
            assert al_f + be_f * aD == Fraction(ra, 200 * U * q)
            assert al_f + be_f * bD == Fraction(rb, 200 * U * q)
            Aq = Fraction(1) - be_f * be_f
            Bq = L_f * t_f + al_f * be_f
            Cq = L_f * L_f - al_f * al_f
            if be_n == Q_be:
                # beta == 1 => Aq == 0 => Q_quad(D) = Cq - 2*Bq*D is affine linear on [aD, bD]
                if Cq - 2 * Bq * aD >= 0 and Cq - 2 * Bq * bD >= 0:
                    continue
            elif Bq <= Aq * aD:
                if Aq * aD * aD - 2 * Bq * aD + Cq >= 0:
                    continue
            elif Bq >= Aq * bD:
                if Aq * bD * bD - 2 * Bq * bD + Cq >= 0:
                    continue
            else:
                if Bq * Bq <= Aq * Cq:
                    continue

        if depth >= 48:
            return False
        # If depth >= 2 and an exact rational breakpoint k_j = num / (den * U) lies strictly inside (a_p/q, b_p/q),
        # split EXACTLY at k_j (reducing gcd(q, den*U)) so k_j becomes a certified endpoint of both children:
        split_done = False
        if depth >= 2:
            for num, den in bp_specs:
                lhs = num * q
                if a_p * den * U < lhs < b_p * den * U:
                    du = den * U
                    g_L = math.gcd(q, du)
                    q_new = (q // g_L) * du
                    a_new = a_p * (du // g_L)
                    m_new = num * (q // g_L)
                    b_new = b_p * (du // g_L)
                    assert a_new * q == a_p * q_new and m_new * du == num * q_new and b_new * q == b_p * q_new
                    assert 0 < a_new < m_new < b_new
                    # Immediately check exact value at the breakpoint m_new / q_new:
                    rm = _eval_R_num_int(m_new, q_new, v_i, e_i, C_i, B_i)
                    n_m = (rho_den_i * 200 * q_new) ** 2 + (m_new * 200 * U) ** 2 - rm * rm
                    if n_m < target_i * 80000 * q_new * rho_den_i * m_new:
                        return False
                    stack.append((m_new, b_new, q_new, depth + 1))
                    stack.append((a_new, m_new, q_new, depth + 1))
                    split_done = True
                    break
        if not split_done:
            mid = a_p + b_p
            stack.append((mid, 2 * b_p, 2 * q, depth + 1))
            stack.append((2 * a_p, mid, 2 * q, depth + 1))
    return True


def _compute_exact_cos_indep(
    l_i: int, h_i: int, rho_den_i: int, v_i: int, e_i: int, C_i: int, B_i: int
) -> int:
    """
    Standalone independent exact-Fraction computation of floor(U * min_{D in [l, h]} f(D)).
    Its output target_i is NEVER trusted on its own: EVERY SINGLE subcell is independently
    certified by Route 2C (verify_cos_min_bnb_int) without kinks, derivatives, or sqrt!
    """
    assert l_i > 0 and h_i >= l_i and rho_den_i > 0 and C_i > 0 and B_i >= C_i
    A_F, C_F = Fraction(3, 4), Fraction(33, 50)
    L = Fraction(rho_den_i, U)
    L2 = L * L
    l, h = Fraction(l_i, U), Fraction(h_i, U)
    m, b = Fraction(v_i, 200 * U), Fraction(e_i, 100 * U)
    C, B = Fraction(C_i, U), Fraction(B_i, U)

    def R_fn(D: Fraction) -> Fraction:
        p = min(B, max(C, min(m + C_F * D, b + A_F * D)))
        return p if p >= D else D

    best = None
    for ep in (l, h):
        vf = (L2 + ep * ep - R_fn(ep) ** 2) / (2 * L * ep)
        ci = (vf.numerator * U) // vf.denominator
        if best is None or ci < best:
            best = ci

    pts = [l] if l == h else [l, h]
    for kp in (
        C, B, m / Fraction(17, 50), b / Fraction(1, 4),
        (C - m) / C_F, (B - m) / C_F, (C - b) / A_F, (B - b) / A_F,
        (m - b) / Fraction(9, 100),
    ):
        if l < kp < h and kp not in pts:
            pts.append(kp)
    pts.sort()
    assert all(pts[i] < pts[i + 1] for i in range(len(pts) - 1))

    for idx in range(len(pts) - 1):
        x0, x1 = pts[idx], pts[idx + 1]
        assert x1 > x0
        r0, r1 = R_fn(x0), R_fn(x1)
        be = (r1 - r0) / (x1 - x0)
        al = r0 - be * x0
        assert R_fn((x0 + x1) / 2) == al + be * ((x0 + x1) / 2)
        for ep, rep in ((x0, r0), (x1, r1)):
            vf = (L2 + ep * ep - rep * rep) / (2 * L * ep)
            ci = (vf.numerator * U) // vf.denominator
            if ci < best:
                best = ci
        diff_L = L2 - al * al
        if diff_L > 0 and be < 1:
            om_b2 = 1 - be * be
            if x0 * x0 * om_b2 < diff_L < x1 * x1 * om_b2:
                prod_f = diff_L * om_b2
                ab_f = al * be
                s_lo_u2 = math.isqrt((prod_f.numerator * (U2 * U2)) // prod_f.denominator)
                ab_hi_u2 = ceil_div(ab_f.numerator * U2, ab_f.denominator)
                ci = (s_lo_u2 - ab_hi_u2) // rho_den_i
                if ci < best:
                    best = ci
    assert best is not None
    return best


# =============================================================================
# 5. Independent Verbatim Fixed-Point Geometry / Rates / FP_TABLE Primitives
# =============================================================================

def _build_fp_table_indep() -> tuple:
    f18 = math.factorial(18)
    coeff = [((-1) ** i) * (f18 // math.factorial(2 * i)) * (U ** (18 - 2 * i)) for i in range(10)]
    denom = f18 * (U ** 17)
    out = []
    for a in range(0, PL + 1, A_STEP):
        c = 0
        a2 = a * a
        for k in reversed(coeff):
            c = c * a2 + k
        out.append(-(c // denom))
    assert out == sorted(out) and (PL ** 20) < math.factorial(20) * (U ** 19)
    return tuple(out)


_FP_TAB = _build_fp_table_indep()


def _acoslo(c: int) -> int:
    if c >= U:
        return 0
    idx = bisect_right(_FP_TAB, -c) - 1
    assert idx >= 0
    return idx * A_STEP


def _expdown_pub(e_num: int) -> int:
    v = S + (e_num // 65536)
    if v <= 0:
        return 0
    for _ in range(16):
        v = (v * v) // S
    return v


def _fp_angular_3d(A: int, u: int, v: int) -> int:
    A, u, v = sorted(max(-U, min(U, i)) for i in (A, u, v))
    if A <= -U:
        return 0
    bound = (U + A) * max(0, u + v) // (4 * U)
    C, D = -u, -v
    if C * U - A * D <= 0 and (C * U - A * D) ** 2 >= (U2 - A * A) * (U2 - D * D):
        return max(bound, ((U - D) * (U + A) - (U + C) * min(U - D, U + A)) // (4 * U))
    base = max(0, A - D) * (U - C)
    if C >= U or D >= U or D <= -U:
        return max(bound, base // (4 * U))
    q = A * D
    r2 = (U2 - A * A) * (U2 - D * D)
    p = C * U - q
    if p * p >= r2:
        return max(bound, base // (4 * U))
    root = math.isqrt(r2)
    low = lambda n, m: n // ((root + (1 if n >= 0 else 0)) * m)
    theta = (PH - _acoslo(-low(U * p, 1))) if (C * U + q >= 0) else _acoslo(-low(-U * p, 1))
    phi = PH - _acoslo(-low((U2 - q) * p - r2, U - C))
    psi = _acoslo(-low(-(U2 + q) * p - r2, U + C))
    z = math.isqrt(r2 - p * p)
    val = 2 * z * U - 2 * (C * U + q) * theta - (U - C) * abs(A - D) * phi + (U + C) * abs(A + D) * psi
    return max(bound, (base + max(0, val // (2 * PH))) // (4 * U))


def _fp_overlap_3d(x: int, z: int, s: int) -> int:
    if s >= x + z:
        return 0
    if s <= abs(x - z):
        return (min(x, z) ** 3) // U2
    return ((x + z - s) ** 2) * (s * s + 2 * s * (x + z) - 3 * ((x - z) ** 2)) // (16 * s * U2)


def _fp_box_setup(r_i: int, R_i: int, t_i: int, T_i: int, m: int, j_sub: int):
    assert m >= 1 and j_sub >= 1
    a, c = 75, 66
    Y_lo = min(2 * c * U, 175 * U - a * r_i)
    x_i = 100 * r_i + max(0, 200 * t_i - (200 * U - 100 * r_i - Y_lo))
    Y_hi = min(2 * c * U, 175 * U - a * R_i)
    X_i = 100 * R_i + max(0, 200 * T_i - (200 * U - 100 * R_i - Y_hi))
    # Since Y(rr) = min(2*c*U, (100+a)*U - a*rr) is nonincreasing in rr:
    #   zlo = min_{rr in [r,R], tt in [t,T]} (Y(rr) + 200*tt) = Y(R) + 200*t = Y_hi + 200*t_i
    #   zhi = max_{rr in [r,R], tt in [t,T]} (Y(rr) + 200*T)  = Y(r) + 200*T = Y_lo + 200*T_i
    z_i = Y_hi + 200 * t_i
    Z_i = Y_lo + 200 * T_i
    assert z_i <= Z_i

    def _rad(v: int, h: int, up: bool):
        div = ceil_div if up else int.__floordiv__
        e = v - a * h
        C = max(U, div(v, 100))
        B = max(C, min(div(v, 200 - 2 * c), div(e, 100 - a)))
        return C, B, e

    C_xl, B_xl, _ = _rad(x_i, r_i, False)
    C_xh, B_xh, e_xh = _rad(X_i, R_i, True)
    C_zl, B_zl, _ = _rad(z_i, U, False)
    C_zh, B_zh, e_zh = _rad(Z_i, U, True)

    def A_xh(k: int) -> int:
        return min(B_xh, max(C_xh, ceil_div(min(X_i + 2 * c * k, 2 * e_xh + 2 * a * k), 200)))

    def A_zh(k: int) -> int:
        return min(B_zh, max(C_zh, ceil_div(min(Z_i + 2 * c * k, 2 * e_zh + 2 * a * k), 200)))

    if B_xl <= U:
        return None
    assert B_xh >= B_xl and B_zh >= B_xl

    # Shells & shape rates (verbatim gain.py.txt:76 k0 = 50*U // c with c = 66):
    k0 = 50 * U // c
    H_tab = []
    for i in range(m + 1):
        k = k0 + (B_zh - k0) * i * (i + 2 * m) // (3 * m * m)
        xk, zk = A_xh(k), A_zh(k)
        hk = ceil_div(2 * (xk ** 3) + (zk ** 3), U2) - _fp_overlap_3d(xk, xk, R_i) - _fp_overlap_3d(xk, zk, U)
        lx, lz = min(B_xl, max(C_xl, min(x_i + 2 * c * k, 2 * (x_i - a * r_i) + 2 * a * k) // 200)), \
                 min(B_zl, max(C_zl, min(z_i + 2 * c * k, 2 * (z_i - a * U) + 2 * a * k) // 200))
        rot = ceil_div(R_i * U, 6 * lx) + ceil_div(U2, 6 * math.isqrt(lx * lz))
        lin = 3 * k * U // (16 * zk)
        wk = ((k ** 3) * ((U // 2) - rot + lin)) // U3
        assert wk >= 0 and hk > 0
        H_tab.append((hk, wk))
    for idx_h in range(m - 1, -1, -1):
        H_tab[idx_h] = (min(H_tab[idx_h][0], H_tab[idx_h + 1][0]), H_tab[idx_h][1])

    h0 = H_tab[0][0]
    psi3_u8 = PSI3_9_PUB // 10
    rates = []
    for ell in (9, 13, 19, 28):
        hh = (h0 * ell) // 10
        F = H_tab[0][0] * U
        f = 0
        for i in range(len(H_tab) - 2, -1, -1):
            vv, ww = H_tab[i]
            f = max(f, ceil_div(U * (hh ** 4), (hh + ww) ** 4))
            F += f * (H_tab[i + 1][0] - vv)
        pre = 2 * icbrt((S ** 3) * (U ** 10) // (hh ** 10))
        exp_i = ((psi3_u8 * hh + 9 * (hh * U - F)) * S) // (3 * U * hh)
        rates.append((hh, pre, exp_i))

    subcells = []
    if C_xl > U:
        mc = max(1, j_sub // 4)
        for i_c in range(mc):
            subcells.append((U + (C_xl - U) * i_c // mc, U + (C_xl - U) * (i_c + 1) // mc, True))
    for i_s in range(j_sub):
        subcells.append((C_xl + (B_xl - C_xl) * i_s // j_sub, C_xl + (B_xl - C_xl) * (i_s + 1) // j_sub, False))
    return a, c, x_i, X_i, Z_i, C_xl, B_xl, C_xh, B_xh, C_zh, B_zh, e_xh, e_zh, A_xh, A_zh, rates, subcells


# =============================================================================
# 6. Independent Cross-Verifier Self-Checks (6 Modular Groups) & Full-Grid Driver
# =============================================================================

def _indep_cos_sin_ref_w(th_w: int) -> tuple:
    """
    Completely independent pure-Fraction direct alternating Taylor series reference for cos(t), sin(t)
    on [0, pi/2) (even N = 20 => degree 40/41, ZERO double-angle squaring, ZERO shared code with _cos_sin_w!).
    For even N with t^2 < (2N+2)*(2N+3), the last summed term k = N is POSITIVE and the first omitted term
    k = N+1 is NEGATIVE, proving exact two-sided containment:
      S_{N,c}(t) - t^(2N+2)/(2N+2)! <= cos(t) <= S_{N,c}(t),
      S_{N,s}(t) - t^(2N+3)/(2N+3)! <= sin(t) <= S_{N,s}(t).
    """
    assert 0 <= th_w <= PI_W_LO // 2
    n_ref = 20
    assert n_ref >= 2 and (n_ref & 1) == 0
    t_f = Fraction(th_w, W)
    t2_f = t_f * t_f
    assert t2_f < (2 * n_ref + 2) * (2 * n_ref + 3), f"alt-series decreasing condition failed at {th_w}/W"
    c_hi_f = Fraction(1)
    s_hi_f = t_f
    pow_c = Fraction(1)
    for k in range(1, n_ref + 1):
        pow_c = pow_c * t2_f / ((2 * k - 1) * (2 * k))
        pow_s = pow_c * t_f / (2 * k + 1)
        if k & 1:
            c_hi_f -= pow_c
            s_hi_f -= pow_s
        else:
            c_hi_f += pow_c
            s_hi_f += pow_s
    rem_c_f = pow_c * t2_f / ((2 * n_ref + 1) * (2 * n_ref + 2))
    rem_s_f = rem_c_f * t_f / (2 * n_ref + 3)
    c_lo_f = c_hi_f - rem_c_f
    s_lo_f = s_hi_f - rem_s_f
    assert Fraction(0) <= c_hi_f - c_lo_f < Fraction(1, 10 ** 30)
    assert Fraction(0) <= s_hi_f - s_lo_f < Fraction(1, 10 ** 30)
    c_lo_r = max(0, (c_lo_f.numerator * W) // c_lo_f.denominator)
    c_hi_r = min(W, ceil_div(c_hi_f.numerator * W, c_hi_f.denominator))
    s_lo_r = max(0, (s_lo_f.numerator * W) // s_lo_f.denominator)
    s_hi_r = min(W, ceil_div(s_hi_f.numerator * W, s_hi_f.denominator))
    assert 0 <= c_lo_r <= c_hi_r <= W and c_hi_r - c_lo_r <= 1, (
        f"_indep_cos_sin_ref_w cos width > 1 at {th_w}/W: [{c_lo_r},{c_hi_r}]"
    )
    assert 0 <= s_lo_r <= s_hi_r <= W and s_hi_r - s_lo_r <= 1, (
        f"_indep_cos_sin_ref_w sin width > 1 at {th_w}/W: [{s_lo_r},{s_hi_r}]"
    )
    return c_lo_r, c_hi_r, s_lo_r, s_hi_r


def _indep_cos_g_ref(t_g: int) -> tuple:
    """
    Completely independent pure-Fraction direct alternating Taylor series reference for cos(t_g / G)
    on [0, pi/2) (even N = 20 => degree 40, ZERO shared code with _cos_k / _cos_sin_k!).
    For even N with t^2 < (2N+2)*(2N+3), the last summed term k = N is POSITIVE and the first omitted
    term k = N+1 is NEGATIVE, proving exact two-sided containment with width < 10^-38 << 1/G:
      S_{20,c}(t) - t^42/42! <= cos(t) <= S_{20,c}(t).
    """
    assert 0 <= t_g <= PI_G_LO // 2
    n_ref = 20
    t_f = Fraction(t_g, G)
    t2_f = t_f * t_f
    assert t2_f < (2 * n_ref + 2) * (2 * n_ref + 3), f"_indep_cos_g_ref decreasing cond failed at {t_g}/G"
    c_hi_f = Fraction(1)
    pow_c = Fraction(1)
    for k in range(1, n_ref + 1):
        pow_c = pow_c * t2_f / ((2 * k - 1) * (2 * k))
        if k & 1:
            c_hi_f -= pow_c
        else:
            c_hi_f += pow_c
    rem_c_f = pow_c * t2_f / ((2 * n_ref + 1) * (2 * n_ref + 2))
    c_lo_f = c_hi_f - rem_c_f
    assert Fraction(0) <= c_hi_f - c_lo_f < Fraction(1, 10 ** 38)
    return c_lo_f, c_hi_f


def _ctrl_2a() -> tuple:
    """Control Group 2A: extreme/boundary acos_w_exact + all original 2A.1 & 2A.2 checks + negative controls."""
    print("  [CTRL 2A.0] testing extreme & regime-boundary inputs for acos_w_exact (strict interval verification)...", flush=True)
    extreme_cases = (
        ("1/3", 1, 3),
        ("-1/3", -1, 3),
        ("1/4_bdry", 1, 4),
        ("-1/4_bdry", -1, 4),
        ("1/4+1e-12", 10**12 + 1, 4 * 10**12),
        ("1/4-1e-12", 10**12 - 1, 4 * 10**12),
        ("-1/4+1e-12", -(10**12 - 1), 4 * 10**12),
        ("-1/4-1e-12", -(10**12 + 1), 4 * 10**12),
        ("3/4_bdry", 3, 4),
        ("-3/4_bdry", -3, 4),
        ("3/4+1e-12", 3 * 10**12 + 1, 4 * 10**12),
        ("3/4-1e-12", 3 * 10**12 - 1, 4 * 10**12),
        ("1-1e-12", 10**12 - 1, 10**12),
        ("-(1-1e-12)", -(10**12 - 1), 10**12),
        ("1-1e-18", 10**18 - 1, 10**18),
        ("-(1-1e-18)", -(10**18 - 1), 10**18),
        ("1/10^12", 1, 10**12),
        ("-1/10^12", -1, 10**12),
        ("1/10^24", 1, 10**24),
        ("(10^24-1)/10^24", 10**24 - 1, 10**24),
        ("10^12/(3*10^12)", 10**12, 3 * 10**12),
        ("1/2", 1, 2),
        ("3/5", 3, 5),
    )
    for lbl_ex, cn_ex, cd_ex in extreme_cases:
        glo_ex, ghi_ex = acos_g_exact(cn_ex, cd_ex)
        lo_ex, hi_ex = acos_w_exact(cn_ex, cd_ex)
        assert 0 <= glo_ex <= ghi_ex <= PI_G_HI and ghi_ex - glo_ex <= 128, (
            f"CTRL 2A.0 extreme acos_g {lbl_ex} ({cn_ex}/{cd_ex}) failed: [{glo_ex},{ghi_ex}] (w={ghi_ex - glo_ex})"
        )
        assert 0 <= lo_ex <= hi_ex <= PI_W_HI and hi_ex - lo_ex <= 128 and lo_ex == glo_ex // SH_G and hi_ex == ceil_div(ghi_ex, SH_G), (
            f"CTRL 2A.0 extreme acos_w {lbl_ex} ({cn_ex}/{cd_ex}) failed: [{lo_ex},{hi_ex}] vs g=[{glo_ex},{ghi_ex}]"
        )
        if cn_ex == 1 and cd_ex == 10**24:
            assert lo_ex == PI_W_LO // 2 and hi_ex == ceil_div(PI_W_HI, 2), (
                f"CTRL 2A.0 extreme 1/10^24 acos_w != pi/2: [{lo_ex},{hi_ex}]"
            )
        elif 0 < cn_ex < cd_ex and cd_ex <= 10**18:
            # Independent exact-Fraction G-scale certification (width < 10^-38 << 1/G, ZERO 16-ULP _cos_k floor artifact!):
            #   c_ref_lo_f <= cos(glo_ex/G) <= c_ref_hi_f, so c_ref_lo_f >= c_exact_f strictly proves cos(glo_ex/G) >= c!
            #   c_ref_lo2_f <= cos(ghi_ex/G) <= c_ref_hi2_f, so c_ref_hi2_f <= c_exact_f strictly proves cos(ghi_ex/G) <= c!
            c_exact_f = Fraction(cn_ex, cd_ex)
            c_ref_lo_f, c_ref_hi_f = _indep_cos_g_ref(glo_ex)
            c_ref_lo2_f, c_ref_hi2_f = _indep_cos_g_ref(ghi_ex)
            assert c_ref_lo_f <= c_ref_hi_f and c_ref_lo_f >= c_exact_f, (
                f"CTRL 2A.0 extreme {lbl_ex} G-scale cos(glo_ex/G) >= {cn_ex}/{cd_ex} FAILED: "
                f"glo_ex={glo_ex} cos_ref=[{c_ref_lo_f},{c_ref_hi_f}] < {c_exact_f}"
            )
            assert c_ref_lo2_f <= c_ref_hi2_f and c_ref_hi2_f <= c_exact_f, (
                f"CTRL 2A.0 extreme {lbl_ex} G-scale cos(ghi_ex/G) <= {cn_ex}/{cd_ex} FAILED: "
                f"ghi_ex={ghi_ex} cos_ref=[{c_ref_lo2_f},{c_ref_hi2_f}] > {c_exact_f}"
            )
            if cd_ex <= 10**12:
                c_lo_chk, _ = _cos_k(lo_ex * SH_G, lo_ex * SH_G, 16)
                _, c_hi_chk = _cos_k(hi_ex * SH_G, hi_ex * SH_G, 16)
                assert c_lo_chk * cd_ex >= cn_ex * G and c_hi_chk * cd_ex <= cn_ex * G, (
                    f"CTRL 2A.0 extreme {lbl_ex} W-scale cos cert failed: [{lo_ex},{hi_ex}] "
                    f"c_lo*den={c_lo_chk*cd_ex} c_hi*den={c_hi_chk*cd_ex} vs num*G={cn_ex*G}"
                )
    print(f"  [PASS CTRL 2A.0] all {len(extreme_cases)} extreme & regime-boundary acos_w_exact cases strictly certified!", flush=True)
    print("  [CTRL 2A.1] testing bounded acos_w_exact & _asin_pos_bounds_w with independent exact truths + neg-ctrls...", flush=True)
    # 1) Independent exact check: arcsin(1/2) == pi/6 (24 terms, single outward rounding => width <= 4)
    as_half_lo, as_half_hi = _asin_pos_bounds_w(1, 2, 24)
    pi6_lo, pi6_hi = PI_W_LO // 6, ceil_div(PI_W_HI, 6)
    assert max(as_half_lo, pi6_lo) <= min(as_half_hi, pi6_hi) and as_half_hi - as_half_lo <= 6, (
        f"asin(1/2) vs pi/6 failed: [{as_half_lo},{as_half_hi}] vs [{pi6_lo},{pi6_hi}]"
    )
    # 2) Buggy series negative control: missing (2k-1)/(2k) computes atanh(1/2) ~ 0.5493 != arcsin(1/2) = pi/6 ~ 0.5236!
    x_bug = Fraction(1, 2)
    p_bug = x_bug
    atanh_half_w = 0
    for k in range(24):
        tk = p_bug / (2 * k + 1)
        atanh_half_w += (tk.numerator * W) // tk.denominator
        p_bug *= x_bug * x_bug
    assert atanh_half_w > pi6_hi + 10 ** 13, "Buggy atanh series neg-ctrl failed!"
    # 3) Independent exact check for Region-2 boundary c = 3/4:
    #    Exact identity: acos(3/4) = pi/4 - atan(8 - 3*sqrt(7)) (since tan(pi/4 - delta) = (1-(8-3r7))/(1+(8-3r7)) = r7/3).
    #    Note 8 - 3*sqrt(7) = 1 / (8 + 3*sqrt(7)) ~ 0.062746 (strictly < 1/15).
    #    AND real negative control: acos(3/4) ~ 0.722734 != pi/4 ~ 0.785398 (strictly below pi/4 by > 0.0626)!
    k7_lo = math.isqrt(7 * W2)
    k7_hi = k7_lo + 1
    assert k7_lo * k7_lo <= 7 * W2 <= k7_hi * k7_hi
    u_lo_f = Fraction(8 * W - 3 * k7_hi, W)  # <= 8 - 3*sqrt(7) < 1/15
    u_hi_f = Fraction(8 * W - 3 * k7_lo, W)  # >= 8 - 3*sqrt(7) < 1/15
    assert Fraction(0) < u_lo_f <= u_hi_f < Fraction(1, 15)

    def _atan_pos_bracket_w(u_f: Fraction, pairs: int = 12) -> tuple:
        s = Fraction(0)
        u2 = u_f * u_f
        u4 = u2 * u2
        up = u_f
        for j in range(pairs):
            s += up / (4 * j + 1)
            s -= (up * u2) / (4 * j + 3)
            up *= u4
        lo_f = s
        hi_f = s + up / (4 * pairs + 1)
        return (lo_f.numerator * W) // lo_f.denominator, ceil_div(hi_f.numerator * W, hi_f.denominator)

    at_u_lo, _ = _atan_pos_bracket_w(u_lo_f, 12)
    _, at_u_hi = _atan_pos_bracket_w(u_hi_f, 12)
    pi4_lo, pi4_hi = PI_W_LO // 4, ceil_div(PI_W_HI, 4)
    ac34_ref_lo = pi4_lo - at_u_hi
    ac34_ref_hi = pi4_hi - at_u_lo
    ac34_lo, ac34_hi = acos_w_exact(3, 4)
    assert max(ac34_lo, ac34_ref_lo) <= min(ac34_hi, ac34_ref_hi) and ac34_hi - ac34_lo <= 8, (
        f"acos(3/4) mismatch: [{ac34_lo},{ac34_hi}] vs ref [{ac34_ref_lo},{ac34_ref_hi}]"
    )
    # Negative control: bogus identity acos(3/4) == pi/4 MUST FAIL by > 0.0626 rad!
    assert ac34_hi < pi4_lo - 6 * 10 ** 14, "Bogus acos(3/4)==pi/4 neg-ctrl failed!"
    # 4) Region-2 interior check bracketing cos(pi/6) = sqrt(3)/2 = 0.8660254037844386...
    assert acos_w_exact(8660254, 10 ** 7)[0] > pi6_hi and acos_w_exact(8660255, 10 ** 7)[1] < pi6_lo
    # 5) Region-3 interior check bracketing cos(pi/4) = sqrt(2)/2 = 0.7071067811865475...
    assert acos_w_exact(70710678, 10 ** 8)[0] > pi4_hi and acos_w_exact(70710679, 10 ** 8)[1] < pi4_lo
    for c_num, c_den in (
        (-1, 1), (-999999999999, 10**12), (-3, 4), (-1, 2), (-1, 4), (-1, 10**12),
        (0, 1), (1, 10**12), (1, 4), (1, 2), (3, 4), (999999999999, 10**12), (1, 1),
    ):
        lo_w, hi_w = acos_w_exact(c_num, c_den)
        assert 0 <= lo_w <= hi_w <= PI_W_HI and hi_w - lo_w <= 128, f"acos_w_exact failed at {c_num}/{c_den}: [{lo_w},{hi_w}]"
    # Real negative control on acos_w_exact: verify invalid/reversed endpoints are caught
    c_t_num, c_t_den = 1, 2
    t_lo_ok, t_hi_ok = acos_w_exact(c_t_num, c_t_den)
    assert max(t_lo_ok, PI_W_LO // 3) <= min(t_hi_ok, ceil_div(PI_W_HI, 3))
    assert _cos_sin_w(t_lo_ok, t_lo_ok, 16)[0] * c_t_den >= c_t_num * W
    assert _cos_sin_w(t_hi_ok, t_hi_ok, 16)[1] * c_t_den <= c_t_num * W
    assert t_lo_ok < t_lo_ok + 1000 and _cos_sin_w(t_lo_ok + 1000, t_lo_ok + 1000, 16)[0] * c_t_den < c_t_num * W
    assert t_hi_ok > t_hi_ok - 1000 and _cos_sin_w(t_hi_ok - 1000, t_hi_ok - 1000, 16)[1] * c_t_den > c_t_num * W
    print(
        f"  [PASS CTRL 2A.1] all 13 acos_w_exact regimes + exact pi/3, pi/6, pi/4-pi/4-shift & atanh/acos(3/4) neg-ctrls OK "
        f"(acos(1/2)=[{t_lo_ok},{t_hi_ok}], acos(3/4)=[{ac34_lo},{ac34_hi}])",
        flush=True,
    )

    assert k3d_triangle_w_bounds(U, 0, 0) == U // 4
    assert k3d_triangle_w_bounds(U, U // 2, U // 2) == (9 * U) // 16
    k_m5 = k3d_triangle_w_bounds(-U // 2, U // 2, U // 2)
    assert k_m5 == U // 8, f"K_3D(-0.5,0.5,0.5) exact 1/8 failed: {k_m5}"
    k_pyt = k3d_triangle_w_bounds(0, 3 * U // 5, 4 * U // 5)
    assert k_pyt == (7 * U) // 20, f"K_3D(0,3/5,4/5) exact tangent boundary 7/20 failed: {k_pyt}"
    k_00 = k3d_triangle_w_bounds(0, 0, 0)
    assert abs(k_00 - 7957747) <= 2, f"K_3D(0,0,0) exact 1/(4*pi) failed: {k_00}"
    k_m5_0_p5 = k3d_triangle_w_bounds(-U // 2, 0, U // 2)
    perms_s3 = [k3d_triangle_w_bounds(a, b, c) for a, b, c in (
        (-U // 2, 0, U // 2), (-U // 2, U // 2, 0), (0, -U // 2, U // 2),
        (0, U // 2, -U // 2), (U // 2, -U // 2, 0), (U // 2, 0, -U // 2),
    )]
    assert max(perms_s3) - min(perms_s3) == 0 and perms_s3[0] == k_m5_0_p5
    k2_lo, k2_hi = math.isqrt(2 * W2), math.isqrt(2 * W2) + 1
    assert k2_lo * k2_lo <= 2 * W2 < k2_hi * k2_hi
    ac13_lo, ac13_hi = acos_w_exact(1, 3)
    v_s3_lo = Fraction(k2_lo, W) + Fraction(3, 2) * Fraction(ac13_lo, W) - Fraction(PI_W_HI, 2 * W)
    v_s3_hi = Fraction(k2_hi, W) + Fraction(3, 2) * Fraction(ac13_hi, W) - Fraction(PI_W_LO, 2 * W)
    ref_s3_lo_f = v_s3_lo / (8 * Fraction(PI_W_HI, W))
    ref_s3_hi_f = v_s3_hi / (8 * Fraction(PI_W_LO, W))
    ref_s3_lo = (ref_s3_lo_f.numerator * U) // ref_s3_lo_f.denominator
    ref_s3_hi = ceil_div(ref_s3_hi_f.numerator * U, ref_s3_hi_f.denominator)
    assert ref_s3_lo <= k_m5_0_p5 <= ref_s3_hi and ref_s3_hi - ref_s3_lo <= 1, (
        f"K_3D(-1/2,0,1/2) mismatch: got {k_m5_0_p5} vs exact [{ref_s3_lo},{ref_s3_hi}]"
    )
    # Negative control on _acos_w_over_sqrt: out-of-domain |c_num| > root MUST raise AssertionError (zero silent clamping!)
    try:
        _acos_w_over_sqrt(-(W2 * W2), W2 * W2 * W2)
        raise AssertionError("_acos_w_over_sqrt failed to reject out-of-domain numerator!")
    except AssertionError as exc:
        if "failed to reject" in str(exc):
            raise
    perms_1 = (
        (-U // 2, -U // 4, U // 2),
        (-U // 2, U // 2, -U // 4),
        (-U // 4, -U // 2, U // 2),
        (-U // 4, U // 2, -U // 2),
        (U // 2, -U // 2, -U // 4),
        (U // 2, -U // 4, -U // 2),
    )
    p_2a = [k3d_triangle_w_bounds(a, b, c) for a, b, c in perms_1]
    ac35_lo, ac35_hi = acos_w_exact(3, 5)
    v_m5_lo = Fraction(3, 2) - Fraction(PI_W_HI, 2 * W) + Fraction(5, 4) * Fraction(ac35_lo, W)
    v_m5_hi = Fraction(3, 2) - Fraction(PI_W_LO, 2 * W) + Fraction(5, 4) * Fraction(ac35_hi, W)
    ref_m5_lo_f = v_m5_lo / (8 * Fraction(PI_W_HI, W))
    ref_m5_hi_f = v_m5_hi / (8 * Fraction(PI_W_LO, W))
    ref_m5_lo = (ref_m5_lo_f.numerator * U) // ref_m5_lo_f.denominator
    ref_m5_hi = ceil_div(ref_m5_hi_f.numerator * U, ref_m5_hi_f.denominator)
    print(
        f"  [CTRL 2A.2] S3(-0.5,-0.25,+0.5) all 6 perms = {p_2a} | indep exact=[{ref_m5_lo},{ref_m5_hi}] (bound_u=3125000)",
        flush=True,
    )
    assert max(p_2a) - min(p_2a) == 0 and ref_m5_lo <= p_2a[0] <= ref_m5_hi and ref_m5_hi - ref_m5_lo <= 1, (
        f"S3(-0.5,-0.25,+0.5) mismatch: {p_2a} vs indep exact [{ref_m5_lo},{ref_m5_hi}]"
    )
    assert p_2a[0] > 3125000 + 1000000
    perms_2 = (
        (U // 5, U // 2, 4 * U // 5),
        (U // 5, 4 * U // 5, U // 2),
        (U // 2, U // 5, 4 * U // 5),
        (U // 2, 4 * U // 5, U // 5),
        (4 * U // 5, U // 5, U // 2),
        (4 * U // 5, U // 2, U // 5),
    )
    p_2a_b = [k3d_triangle_w_bounds(a, b, c) for a, b, c in perms_2]

    def _atan_rat_w(num: int, den: int, pairs: int = 12) -> tuple:
        u = Fraction(num, den)
        u2 = u * u
        u4 = u2 * u2
        s = Fraction(0)
        up = u
        for j in range(pairs):
            s += up / (4 * j + 1)
            s -= (up * u2) / (4 * j + 3)
            up *= u4
        lo_f = s
        hi_f = s + up / (4 * pairs + 1)
        return (lo_f.numerator * W) // lo_f.denominator, ceil_div(hi_f.numerator * W, hi_f.denominator)

    def _atan_shifted_w(num: int, den: int) -> tuple:
        a_lo, a_hi = _atan_rat_w(den - num, den + num, 12)
        return PI_W_LO // 4 - a_hi, ceil_div(PI_W_HI, 4) - a_lo

    k575_lo = math.isqrt(575 * W2)
    k575_hi = k575_lo + 1
    k23_lo = math.isqrt(23 * W2)
    k23_hi = k23_lo + 1
    assert k575_lo * k575_lo <= 575 * W2 < k575_hi * k575_hi
    assert k23_lo * k23_lo <= 23 * W2 < k23_hi * k23_hi
    th_s1_lo, th_s1_hi = _atan_shifted_w(17 * W, k575_hi)
    th_s2_lo, th_s2_hi = _atan_shifted_w(17 * W, k575_lo)
    th_atan_lo, th_atan_hi = min(th_s1_lo, th_s2_lo), max(th_s1_hi, th_s2_hi)
    th_ex_lo, th_ex_hi = PI_W_LO // 2 + th_atan_lo, ceil_div(PI_W_HI, 2) + th_atan_hi
    ph_s1_lo, ph_s1_hi = _atan_shifted_w(k575_lo, 37 * W)
    ph_s2_lo, ph_s2_hi = _atan_shifted_w(k575_hi, 37 * W)
    ph_atan_lo, ph_atan_hi = min(ph_s1_lo, ph_s2_lo), max(ph_s1_hi, ph_s2_hi)
    ph_ex_lo, ph_ex_hi = PI_W_LO - ph_atan_hi, PI_W_HI - ph_atan_lo
    ps_atan_lo, ps_atan_hi = _atan_rat_w(W, k23_hi, 12)[0], _atan_rat_w(W, k23_lo, 12)[1]
    ps_ex_lo, ps_ex_hi = PI_W_LO // 2 - ps_atan_hi, ceil_div(PI_W_HI, 2) - ps_atan_lo
    th_w, ph_w, ps_w = th_ex_hi - th_ex_lo, ph_ex_hi - ph_ex_lo, ps_ex_hi - ps_ex_lo
    print(
        f"  [CTRL 2A.2] angle widths: pi_w={PI_W_HI - PI_W_LO}, th_w={th_w}, ph_w={ph_w}, ps_w={ps_w} | "
        f"th_ex=[{th_ex_lo},{th_ex_hi}] ph_ex=[{ph_ex_lo},{ph_ex_hi}] ps_ex=[{ps_ex_lo},{ps_ex_hi}]",
        flush=True,
    )
    assert th_w <= 8 and ph_w <= 8 and ps_w <= 8, f"Angle widths exceed 8: th={th_w}, ph={ph_w}, ps={ps_w}"
    v_ex_lo = (
        Fraction(2 * k23_lo, 10 * W)
        + Fraction(33, 25) * Fraction(th_ex_lo, W)
        - Fraction(3, 2) * Fraction(ph_ex_hi, W)
        + Fraction(3, 10) * Fraction(ps_ex_lo, W)
    )
    v_ex_hi = (
        Fraction(2 * k23_hi, 10 * W)
        + Fraction(33, 25) * Fraction(th_ex_hi, W)
        - Fraction(3, 2) * Fraction(ph_ex_lo, W)
        + Fraction(3, 10) * Fraction(ps_ex_hi, W)
    )
    assert v_ex_lo > 0
    pi_lo_f = Fraction(PI_W_LO, W)
    pi_hi_f = Fraction(PI_W_HI, W)
    exact_02_05_08_lo_f = (Fraction(3, 2) + v_ex_lo / (2 * pi_hi_f)) / 4
    exact_02_05_08_hi_f = (Fraction(3, 2) + v_ex_hi / (2 * pi_lo_f)) / 4
    ref_02_05_08_lo = (exact_02_05_08_lo_f.numerator * U) // exact_02_05_08_lo_f.denominator
    ref_02_05_08_hi = ceil_div(exact_02_05_08_hi_f.numerator * U, exact_02_05_08_hi_f.denominator)
    k6_lo = math.isqrt(6 * W2)
    k6_hi = k6_lo + 1
    assert k6_lo * k6_lo <= 6 * W2 < k6_hi * k6_hi

    def _atan_pos_any_w(x_lo: Fraction, x_hi: Fraction) -> tuple:
        def _one(x: Fraction) -> tuple:
            if x > 1:
                lo_r, hi_r = _one(1 / x)
                return PI_W_LO // 2 - hi_r, ceil_div(PI_W_HI, 2) - lo_r
            if x > Fraction(1, 2):
                lo_r, hi_r = _atan_rat_w((1 - x).numerator * x.denominator, (1 - x).denominator * (1 + x).numerator, 16)
                return PI_W_LO // 4 - hi_r, ceil_div(PI_W_HI, 4) - lo_r
            return _atan_rat_w(x.numerator, x.denominator, 18)

        l1, _ = _one(x_lo)
        _, h1 = _one(x_hi)
        return l1, h1

    r_lo_f, r_hi_f = Fraction(6 * k6_lo, 25 * W), Fraction(6 * k6_hi, 25 * W)
    y_lo_f = (r_lo_f + Fraction(17, 50)) / Fraction(k23_lo, 10 * W)
    y_hi_f = (r_hi_f + Fraction(17, 50)) / Fraction(k23_hi, 10 * W)
    ha_th_half_lo, ha_th_half_hi = _atan_pos_any_w(y_lo_f, y_hi_f)
    ha_th_lo, ha_th_hi = 2 * ha_th_half_lo, 2 * ha_th_half_hi
    yphi_lo_f = y_lo_f * (Fraction(29, 25) + r_lo_f)
    yphi_hi_f = y_hi_f * (Fraction(29, 25) + r_hi_f)
    ha_ph_half_lo, ha_ph_half_hi = _atan_pos_any_w(yphi_lo_f, yphi_hi_f)
    ha_ph_lo, ha_ph_hi = 2 * ha_ph_half_lo, 2 * ha_ph_half_hi
    ypsi_lo_f = y_lo_f * Fraction(3, 5) / (Fraction(21, 25) + r_hi_f)
    ypsi_hi_f = y_hi_f * Fraction(3, 5) / (Fraction(21, 25) + r_lo_f)
    ha_ps_half_lo, ha_ps_half_hi = _atan_pos_any_w(ypsi_lo_f, ypsi_hi_f)
    ha_ps_lo, ha_ps_hi = 2 * ha_ps_half_lo, 2 * ha_ps_half_hi
    v_ha_lo = (
        Fraction(2 * k23_lo, 10 * W)
        + Fraction(33, 25) * Fraction(ha_th_lo, W)
        - Fraction(3, 2) * Fraction(ha_ph_hi, W)
        + Fraction(3, 10) * Fraction(ha_ps_lo, W)
    )
    v_ha_hi = (
        Fraction(2 * k23_hi, 10 * W)
        + Fraction(33, 25) * Fraction(ha_th_hi, W)
        - Fraction(3, 2) * Fraction(ha_ph_lo, W)
        + Fraction(3, 10) * Fraction(ha_ps_hi, W)
    )
    ha_lo_f = (Fraction(3, 2) + v_ha_lo / (2 * pi_hi_f)) / 4
    ha_hi_f = (Fraction(3, 2) + v_ha_hi / (2 * pi_lo_f)) / 4
    ha_lo = (ha_lo_f.numerator * U) // ha_lo_f.denominator
    ha_hi = ceil_div(ha_hi_f.numerator * U, ha_hi_f.denominator)
    assert max(ref_02_05_08_lo, ha_lo) <= min(ref_02_05_08_hi, ha_hi), (
        f"acos-ref [{ref_02_05_08_lo},{ref_02_05_08_hi}] vs half-angle-ref [{ha_lo},{ha_hi}] DISAGREE!"
    )
    assert ref_02_05_08_hi - ref_02_05_08_lo <= 1 and ha_hi - ha_lo <= 1
    th_bad = Fraction(PI_W_HI // 2 - th_atan_hi, W)
    v_bad = Fraction(2 * k23_hi, 10 * W) + Fraction(33, 25) * th_bad - Fraction(3, 2) * Fraction(ph_ex_lo, W) + Fraction(3, 10) * Fraction(ps_ex_hi, W)
    assert v_bad < 0 and ((Fraction(3, 2) * U).numerator // (Fraction(3, 2) * U).denominator) // 4 == 37500000
    assert ref_02_05_08_lo > 37500000 + 1500000
    _sw, _Cw, _Dw = (U // 5) * W_OVER_U, -(U // 2) * W_OVER_U, -(4 * U // 5) * W_OVER_U
    _q = _sw * _Dw
    _r2 = (W2 - _sw * _sw) * (W2 - _Dw * _Dw)
    _p = _Cw * W - _q
    _t2a_lo, _t2a_hi = _acos_w_over_sqrt(_p, _r2)
    _p2a_lo, _p2a_hi = _acos_w_over_sqrt((W2 - _q) * _p - _r2, W2 * ((W - _Cw) ** 2) * _r2)
    _s2a_lo, _s2a_hi = _acos_w_over_sqrt((W2 + _q) * _p + _r2, W2 * ((W + _Cw) ** 2) * _r2)
    _z2a = math.isqrt(_r2 - _p * _p)
    _cq = _Cw * W + _q
    _t_th = -2 * (_cq * (_t2a_hi if _cq >= 0 else _t2a_lo))
    _t_ph = -(W - _Cw) * abs(_sw - _Dw) * _p2a_hi
    _t_ps = (W + _Cw) * abs(_sw + _Dw) * _s2a_lo
    _v2a = 2 * _z2a * W + _t_th + _t_ph + _t_ps
    _u2a = ((_sw - _Dw) * (W - _Cw) + (_v2a // (2 * PI_W_HI) if _v2a > 0 else 0)) * U // (4 * W2)
    print(
        f"  [CTRL 2A.2] S3(+0.2,+0.5,+0.8)  all 6 perms = {p_2a_b} | recomputed_u={_u2a} | "
        f"acos-ref=[{ref_02_05_08_lo},{ref_02_05_08_hi}] | half-ang-ref=[{ha_lo},{ha_hi}] | "
        f"2A_angles: th=[{_t2a_lo},{_t2a_hi}] ph=[{_p2a_lo},{_p2a_hi}] ps=[{_s2a_lo},{_s2a_hi}] | "
        f"v_terms_at_W=({(2 * _z2a * W) // W2},{_t_th // W2},{_t_ph // W2},{_t_ps // W2})",
        flush=True,
    )
    assert max(p_2a_b) - min(p_2a_b) == 0
    assert ref_02_05_08_lo <= p_2a_b[0] <= ref_02_05_08_hi and ref_02_05_08_hi - ref_02_05_08_lo <= 1, (
        f"S3(+0.2,+0.5,+0.8) mismatch: got {p_2a_b[0]} vs indep exact [{ref_02_05_08_lo},{ref_02_05_08_hi}] (half-ang [{ha_lo},{ha_hi}])"
    )
    assert k3d_triangle_w_bounds(0, 0, 0) < 7957747 + 10
    print(
        f"  [PASS ROUTE 2A] W=10^16 spherical-triangle K_3D OK (K(0,0,0)={k_00}, K(-0.5,0.5,0.5)={k_m5}==1/8, "
        f"K(0,0.6,0.8)={k_pyt}==7/20, K(-0.5,0,0.5)={k_m5_0_p5} in [{ref_s3_lo},{ref_s3_hi}], "
        f"S3={p_2a}, domain/inflated neg-ctrls REJECTED)",
        flush=True,
    )
    return p_2a[0], ref_02_05_08_lo, ref_02_05_08_hi


def _ctrl_2b_reflect() -> str:
    """Control Group 2B-reflect: 13-pt indep ref, narrow-iv, pi/4, pi/2 below/past-half, 1-ULP refl, pi-nbhd, trig_pts."""
    half_lo_w, half_hi_w = PI_W_LO // 2, PI_W_HI // 2
    c0_lo, c0_hi, s0_lo, s0_hi = _cos_sin_w(0, 0, 16)
    assert c0_lo == W == c0_hi and s0_lo == 0 == s0_hi
    ck0_lo, ck0_hi = _cos_k(0, 0, 16)
    assert ck0_lo == G == ck0_hi

    pi6_lo_w = PI_W_LO // 6
    pi3_lo_w = PI_W_LO // 3
    pi4_lo_w, pi4_hi_w = PI_W_LO // 4, ceil_div(PI_W_HI, 4)
    k_half_lo = math.isqrt(W2 // 2)
    k_half_hi = k_half_lo if 2 * k_half_lo * k_half_lo == W2 else k_half_lo + 1
    assert 2 * k_half_lo * k_half_lo <= W2 <= 2 * k_half_hi * k_half_hi
    k3_lo = math.isqrt((3 * W2) // 4)
    k3_hi = k3_lo if 4 * k3_lo * k3_lo == 3 * W2 else k3_lo + 1
    assert 4 * k3_lo * k3_lo <= 3 * W2 <= 4 * k3_hi * k3_hi
    c6_r_lo, c6_r_hi, s6_r_lo, s6_r_hi = _indep_cos_sin_ref_w(pi6_lo_w)
    c3_r_lo, c3_r_hi, s3_r_lo, s3_r_hi = _indep_cos_sin_ref_w(pi3_lo_w)
    c4_r_lo, c4_r_hi, s4_r_lo, s4_r_hi = _indep_cos_sin_ref_w(pi4_lo_w)
    assert c6_r_lo <= k3_lo <= k3_hi <= c6_r_hi and s6_r_lo <= W // 2 <= s6_r_hi
    assert c3_r_lo <= W // 2 <= c3_r_hi and s3_r_lo <= k3_lo <= k3_hi <= s3_r_hi
    assert c4_r_lo <= k_half_lo <= k_half_hi <= c4_r_hi and s4_r_lo <= k_half_lo <= k_half_hi <= s4_r_hi

    for th_w_t in (0, 1, 2, 10, 1000, 10 ** 6, 10 ** 8, 10 ** 12, pi6_lo_w, pi4_lo_w, pi3_lo_w, half_lo_w, half_hi_w):
        ct_lo, ct_hi, st_lo, st_hi = _cos_sin_w(0, th_w_t, 16)
        ct_pt_lo, ct_pt_hi, st_pt_lo, st_pt_hi = _cos_sin_w(th_w_t, th_w_t, 16)
        c_ref_lo, c_ref_hi, s_ref_lo, s_ref_hi = _indep_cos_sin_ref_w(th_w_t)
        assert ct_pt_lo <= c_ref_lo <= c_ref_hi <= ct_pt_hi and 0 <= ct_pt_hi - ct_pt_lo <= 1, (
            f"point cos failed at t={th_w_t}/W: pt=[{ct_pt_lo},{ct_pt_hi}] ref=[{c_ref_lo},{c_ref_hi}]"
        )
        assert st_pt_lo <= s_ref_lo <= s_ref_hi <= st_pt_hi and 0 <= st_pt_hi - st_pt_lo <= 1, (
            f"point sin failed at t={th_w_t}/W: pt=[{st_pt_lo},{st_pt_hi}] ref=[{s_ref_lo},{s_ref_hi}]"
        )
        osc_cos_ub = ceil_div(th_w_t * th_w_t, 2 * W)
        s_cap_t = min(W, th_w_t)
        assert ct_hi == W and ct_lo >= W - osc_cos_ub - 1 and 0 <= ct_hi - ct_lo <= osc_cos_ub + 2, (
            f"interval cos failed on [0,{th_w_t}/W]: [{ct_lo},{ct_hi}] osc_ub={osc_cos_ub}"
        )
        assert 0 <= st_lo <= st_hi <= s_cap_t and 0 <= st_hi - st_lo <= s_cap_t + 2, (
            f"interval sin failed on [0,{th_w_t}/W]: [{st_lo},{st_hi}] cap={s_cap_t}"
        )
        assert ct_lo <= ct_pt_lo <= ct_pt_hi <= ct_hi and st_lo <= st_pt_lo <= st_pt_hi <= st_hi, (
            f"interval does not contain point t={th_w_t}/W: cos [{ct_lo},{ct_hi}] vs [{ct_pt_lo},{ct_pt_hi}], "
            f"sin [{st_lo},{st_hi}] vs [{st_pt_lo},{st_pt_hi}]"
        )
    c01_lo, c01_hi, s01_lo, s01_hi = _cos_sin_w(0, 1, 16)
    assert c01_lo == W - 1 and c01_hi == W and s01_lo == 0 and s01_hi == 1
    ct_p4_lo, ct_p4_hi, st_p4_lo, st_p4_hi = _cos_sin_w(pi4_lo_w, pi4_lo_w, 16)
    assert not (ct_p4_lo <= c4_r_lo + 2 <= c4_r_hi + 2 <= ct_p4_hi)
    assert not (st_p4_lo <= s4_r_lo - 2 <= s4_r_hi - 2 <= st_p4_hi)
    ct_h_lo, ct_h_hi, st_h_lo, st_h_hi = _cos_sin_w(half_lo_w, half_lo_w, 16)
    ch_r_lo, ch_r_hi, sh_r_lo, sh_r_hi = _indep_cos_sin_ref_w(half_lo_w)
    assert ct_h_lo == 0 and ct_h_hi == 1 and st_h_lo == W - 1 and st_h_hi == W
    assert not (st_h_lo <= sh_r_lo + 2 <= sh_r_hi + 2 <= st_h_hi)

    a_n, b_n = pi4_lo_w + 10, pi4_lo_w + 14
    ca_n_lo, ca_n_hi, sa_n_lo, sa_n_hi = _cos_sin_w(a_n, a_n, 16)
    cb_n_lo, cb_n_hi, sb_n_lo, sb_n_hi = _cos_sin_w(b_n, b_n, 16)
    civ_lo, civ_hi, siv_lo, siv_hi = _cos_sin_w(a_n, b_n, 16)
    assert civ_lo <= cb_n_lo <= cb_n_hi <= ca_n_lo <= ca_n_hi <= civ_hi, (
        f"narrow-iv cos failed on [{a_n},{b_n}]: iv=[{civ_lo},{civ_hi}] a=[{ca_n_lo},{ca_n_hi}] b=[{cb_n_lo},{cb_n_hi}]"
    )
    assert siv_lo <= sa_n_lo <= sa_n_hi <= sb_n_lo <= sb_n_hi <= siv_hi, (
        f"narrow-iv sin failed on [{a_n},{b_n}]: iv=[{siv_lo},{siv_hi}] a=[{sa_n_lo},{sa_n_hi}] b=[{sb_n_lo},{sb_n_hi}]"
    )
    assert cb_n_hi < ca_n_lo and sa_n_hi < sb_n_lo, (
        f"narrow-iv separation failed: cb_hi={cb_n_hi} ca_lo={ca_n_lo} sa_hi={sa_n_hi} sb_lo={sb_n_lo}"
    )
    for gw4 in (pi4_lo_w - 1, pi4_lo_w, pi4_hi_w, pi4_hi_w + 1):
        c4_lo, c4_hi, s4_lo, s4_hi = _cos_sin_w(gw4, gw4, 16)
        cg4_lo, cg4_hi = _cos_gamma_bounds_w(gw4)
        sg4_lo, sg4_hi = _sin_gamma_bounds_w(gw4)
        c_ref4_lo, c_ref4_hi, s_ref4_lo, s_ref4_hi = _indep_cos_sin_ref_w(gw4)
        assert c4_lo <= c_ref4_lo <= c_ref4_hi <= c4_hi and c4_hi - c4_lo <= 1, (
            f"pi/4 cos containment failed at {gw4}/W: got=[{c4_lo},{c4_hi}] ref=[{c_ref4_lo},{c_ref4_hi}]"
        )
        assert s4_lo <= s_ref4_lo <= s_ref4_hi <= s4_hi and s4_hi - s4_lo <= 1, (
            f"pi/4 sin containment failed at {gw4}/W: got=[{s4_lo},{s4_hi}] ref=[{s_ref4_lo},{s_ref4_hi}]"
        )
        assert cg4_lo <= c_ref4_lo <= c_ref4_hi <= cg4_hi and cg4_hi - cg4_lo <= 1, (
            f"pi/4 _cos_gamma containment failed at {gw4}/W: got=[{cg4_lo},{cg4_hi}] ref=[{c_ref4_lo},{c_ref4_hi}]"
        )
        assert sg4_lo <= s_ref4_lo <= s_ref4_hi <= sg4_hi and sg4_hi - sg4_lo <= 1, (
            f"pi/4 _sin_gamma containment failed at {gw4}/W: got=[{sg4_lo},{sg4_hi}] ref=[{s_ref4_lo},{s_ref4_hi}]"
        )
    assert _cos_gamma_bounds_w(pi4_lo_w - 10)[0] > k_half_hi and _sin_gamma_bounds_w(pi4_lo_w - 10)[1] < k_half_lo
    assert _cos_gamma_bounds_w(pi4_hi_w + 10)[1] < k_half_lo and _sin_gamma_bounds_w(pi4_hi_w + 10)[0] > k_half_hi
    assert PI_W_LO == 31415926535897932 and PI_W_HI == 31415926535897933
    assert half_lo_w == half_hi_w == 15707963267948966
    assert 2 * half_hi_w == PI_W_LO < PI_W_HI < 2 * (half_hi_w + 1) and PI_W_LO * SH_G < PI_G_LO

    for gw_h in (half_hi_w - 2, half_hi_w - 1, half_hi_w):
        cg_h_lo, cg_h_hi = _cos_gamma_bounds_w(gw_h)
        sg_h_lo, sg_h_hi = _sin_gamma_bounds_w(gw_h)
        cr_lo_h, cr_hi_h, _, _ = _indep_cos_sin_ref_w(gw_h)
        assert cg_h_lo == cr_lo_h and cg_h_hi == cr_hi_h and 0 <= cg_h_lo <= cg_h_hi <= 3, (
            f"pi/2 below-half cos mismatch at {gw_h}/W: got=[{cg_h_lo},{cg_h_hi}] ref=[{cr_lo_h},{cr_hi_h}]"
        )
        assert W - 1 <= sg_h_lo <= W - 1 and sg_h_hi == W, (
            f"pi/2 below-half sin failed at {gw_h}/W: got=[{sg_h_lo},{sg_h_hi}] expected [{W-1},{W}]"
        )
    for gw_h in (half_hi_w + 1, half_hi_w + 2, half_hi_w + 3):
        cg_h_lo, cg_h_hi = _cos_gamma_bounds_w(gw_h)
        sg_h_lo, sg_h_hi = _sin_gamma_bounds_w(gw_h)
        d_lo_h = Fraction(gw_h, W) - Fraction(PI_W_HI, 2 * W)
        d_hi_h = Fraction(gw_h, W) - Fraction(PI_W_LO, 2 * W)
        d_max_h = max(abs(d_lo_h), abs(d_hi_h))
        c_ref_h_lo_f = -d_hi_h
        c_ref_h_hi_f = -d_lo_h + (d_max_h ** 3) / 6
        c_ref_h_lo = (c_ref_h_lo_f.numerator * W) // c_ref_h_lo_f.denominator
        c_ref_h_hi = ceil_div(c_ref_h_hi_f.numerator * W, c_ref_h_hi_f.denominator)
        assert cg_h_lo <= c_ref_h_lo <= c_ref_h_hi <= cg_h_hi and cg_h_hi - cg_h_lo <= 4, (
            f"pi/2 past-half cos containment failed at {gw_h}/W: got=[{cg_h_lo},{cg_h_hi}] ref=[{c_ref_h_lo},{c_ref_h_hi}]"
        )
        assert cg_h_lo < 0 and cg_h_hi <= 0, f"pi/2 past-half cos must be strictly negative at {gw_h}/W: [{cg_h_lo},{cg_h_hi}]"
        assert W - 1 <= sg_h_lo <= W - 1 and sg_h_hi == W, (
            f"pi/2 past-half sin containment failed at {gw_h}/W: got=[{sg_h_lo},{sg_h_hi}] expected [{W-1},{W}]"
        )
    cg_p1_lo, cg_p1_hi = _cos_gamma_bounds_w(half_hi_w + 1)
    cl_tlo_only_p1, _, _, _ = _cos_sin_w(PI_W_LO - (half_hi_w + 1), PI_W_LO - (half_hi_w + 1), 16)
    assert cg_p1_lo < 0 and cg_p1_hi == 0, f"past-half-pi first point sign failed: [{cg_p1_lo},{cg_p1_hi}]"
    assert -cl_tlo_only_p1 < 0, f"past-half-pi 1-ULP upper-refl neg-ctrl failed: -cl(t_lo)={-cl_tlo_only_p1}"
    for gw_p in (PI_W_LO - 2, PI_W_LO - 1, PI_W_LO, PI_W_HI):
        cg_p_lo, cg_p_hi = _cos_gamma_bounds_w(gw_p)
        e_lo_p = max(0, PI_W_LO - gw_p)
        e_hi_p = max(0, PI_W_HI - gw_p)
        c_ref_p_lo = -W
        c_ref_p_hi = min(-W + 1, -W + ceil_div(e_hi_p * e_hi_p, 2 * W) + 1) if e_hi_p > 0 else -W
        assert cg_p_lo <= c_ref_p_lo <= c_ref_p_hi <= cg_p_hi, (
            f"pi cos reflection containment failed at {gw_p}/W: got=[{cg_p_lo},{cg_p_hi}] ref=[{c_ref_p_lo},{c_ref_p_hi}]"
        )
        if gw_p <= PI_W_LO:
            sg_p_lo, sg_p_hi = _sin_gamma_bounds_w(gw_p)
            s_ref_p_lo = max(0, e_lo_p - ceil_div(e_hi_p ** 3, 6 * W2))
            s_ref_p_hi = min(W, e_hi_p)
            assert sg_p_lo <= s_ref_p_lo <= s_ref_p_hi <= sg_p_hi, (
                f"pi sin reflection containment failed at {gw_p}/W: got=[{sg_p_lo},{sg_p_hi}] ref=[{s_ref_p_lo},{s_ref_p_hi}]"
            )
    assert _cos_gamma_bounds_w(half_lo_w - 100)[0] > 50, f"pi/2 -100 neg-ctrl failed: {_cos_gamma_bounds_w(half_lo_w - 100)}"
    assert _cos_gamma_bounds_w(half_hi_w + 100)[1] < -50, f"pi/2 +100 neg-ctrl failed: {_cos_gamma_bounds_w(half_hi_w + 100)}"
    gw_ref1 = half_hi_w + 3
    cr1_lo, cr1_hi = _cos_gamma_bounds_w(gw_ref1)
    assert cr1_lo <= -3 and cr1_hi >= -2, f"refl cos at {gw_ref1}/W: got=[{cr1_lo},{cr1_hi}] expected <=-3 and >=-2"
    cl_tlo_only, _, _, _ = _cos_sin_w(PI_W_LO - gw_ref1, PI_W_LO - gw_ref1, 16)
    assert -cl_tlo_only < -2, f"refl 1-ULP cos neg-ctrl failed: -cl_tlo_only={-cl_tlo_only}"
    sr_pi_lo, sr_pi_hi = _sin_gamma_bounds_w(PI_W_LO - 1)
    _, _, _, sh_tlo_only = _cos_sin_w(1, 1, 16)
    assert sr_pi_lo <= 1 and sr_pi_hi >= 2 and sh_tlo_only == 1, (
        f"refl 1-ULP sin neg-ctrl failed: got=[{sr_pi_lo},{sr_pi_hi}] sh_tlo_only={sh_tlo_only}"
    )
    for bad_fn, bad_arg in (
        (_cos_sin_w, (0, half_hi_w + 1, 16)),
        (_cos_k, (0, (half_hi_w + 1) * SH_G, 16)),
        (_sin_gamma_bounds_w, (PI_W_HI,)),
        (_cos_sin_w, (0, 1, 15)),
        (_cos_k, (0, SH_G, 15)),
    ):
        rejected = False
        try:
            bad_fn(*bad_arg)
        except AssertionError:
            rejected = True
        assert rejected, f"CTRL 2B neg-ctrl {bad_fn.__name__}{bad_arg} NOT rejected!"
    trig_pts = (0, PI_W_LO // 4, half_lo_w - 1, half_hi_w, half_hi_w + 1, PI_W_LO - 1, PI_W_LO, PI_W_HI)
    assert all(trig_pts[i] < trig_pts[i + 1] for i in range(len(trig_pts) - 1)), f"trig_pts not strictly ascending: {trig_pts}"
    prev_c_lo, prev_c_hi = W, W
    for gw_t in trig_pts:
        cl_t, ch_t = _cos_gamma_bounds_w(gw_t)
        assert -W <= cl_t <= ch_t <= W and ch_t - cl_t <= 2, f"_cos_gamma_bounds_w({gw_t}) out of range: [{cl_t},{ch_t}]"
        assert cl_t <= prev_c_hi and cl_t <= prev_c_lo, (
            f"_cos_gamma_bounds_w monotonicity failed at {gw_t}: [{cl_t},{ch_t}] vs prev [{prev_c_lo},{prev_c_hi}]"
        )
        if gw_t <= PI_W_LO:
            sl_t, sh_t = _sin_gamma_bounds_w(gw_t)
            assert 0 <= sl_t <= sh_t <= W and sh_t - sl_t <= 2, f"_sin_gamma_bounds_w({gw_t}) out of range: [{sl_t},{sh_t}]"
        prev_c_lo, prev_c_hi = cl_t, ch_t
    assert _cos_gamma_bounds_w(PI_W_LO)[0] == -W and _cos_gamma_bounds_w(PI_W_HI)[0] == -W, "pi endpoint cos != -W"
    return "13-pt ref, narrow-iv, pi/4, pi/2 past-half [W-1,W], 1-ULP refl pos/neg, pi-nbhd, trig_pts monotone OK"


def _ctrl_2b_quads() -> str:
    """Control Group 2B-quads: exact _lens3_prob_from_cos_w irrational/boundary checks + 4-quadrant lower_only."""
    pi_f_lo, pi_f_hi = Fraction(PI_W_LO, W), Fraction(PI_W_HI, W)
    ac13_lo_w, ac13_hi_w = acos_w_exact(1, 3)
    ac13_f_lo, ac13_f_hi = Fraction(ac13_lo_w, W), Fraction(ac13_hi_w, W)
    for t_q, u_q in ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))):
        for g_q in (Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1)):
            pl_, ph_ = _lens3_prob_from_cos_w(int(t_q * W), int(u_q * W), int(g_q * W), lower_only=False)
            ex_lo_, ex_hi_ = W // 2, ceil_div(W, 2)
            assert pl_ <= ex_hi_ and ph_ >= ex_lo_ and ph_ - pl_ <= 2, (
                f"CTRL 2B boundary (1,0) scale/range failed at ({t_q},{u_q},{g_q}): [{pl_},{ph_}] vs [{ex_lo_},{ex_hi_}]"
            )
    for t_q, u_q, g_q in (
        (Fraction(-1), Fraction(1, 2), Fraction(0)),
        (Fraction(1, 2), Fraction(-1), Fraction(1, 2)),
        (Fraction(-1, 2), Fraction(1, 2), Fraction(-1)),
        (Fraction(-1, 2), Fraction(-1, 2), Fraction(-1)),
    ):
        pl_, ph_ = _lens3_prob_from_cos_w(int(t_q * W), int(u_q * W), int(g_q * W), lower_only=False)
        assert pl_ == 0 and ph_ == 0, f"CTRL 2B exact-0 boundary failed at ({t_q},{u_q},{g_q}): [{pl_},{ph_}]"
    for lbl_p, t_q, u_q, g_q, ex_lo_f, ex_hi_f in (
        ("orth_0_half", Fraction(0), Fraction(1, 2), Fraction(0), Fraction(3, 8), Fraction(3, 8)),
        ("asym_ac_ob", Fraction(0), Fraction(-1, 2), Fraction(1, 2), ac13_f_lo / (2 * pi_f_hi), ac13_f_hi / (2 * pi_f_lo)),
        ("asym_ac_ac", Fraction(0), Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2) - ac13_f_hi / (2 * pi_f_lo), Fraction(1, 2) - ac13_f_lo / (2 * pi_f_hi)),
        ("asym_ob_ob_90", Fraction(-1, 2), Fraction(-1, 2), Fraction(0), (3 * ac13_f_lo - pi_f_hi) / (4 * pi_f_hi), (3 * ac13_f_hi - pi_f_lo) / (4 * pi_f_lo)),
        ("anti_m25_p5", Fraction(-1, 4), Fraction(1, 2), Fraction(-1), Fraction(1, 8), Fraction(1, 8)),
        ("coinc_m25_p5", Fraction(-1, 4), Fraction(1, 2), Fraction(1), Fraction(3, 8), Fraction(3, 8)),
        ("bdry_t_pos1_ob", Fraction(1), Fraction(-1, 4), Fraction(0), Fraction(3, 8), Fraction(3, 8)),
        ("bdry_u_pos1_ob", Fraction(-1, 4), Fraction(1), Fraction(0), Fraction(3, 8), Fraction(3, 8)),
    ):
        tw_, uw_, gw_ = int(t_q * W), int(u_q * W), int(g_q * W)
        pl_, ph_ = _lens3_prob_from_cos_w(tw_, uw_, gw_, lower_only=False)
        ex_lo_ = (ex_lo_f.numerator * W) // ex_lo_f.denominator
        ex_hi_ = ceil_div(ex_hi_f.numerator * W, ex_hi_f.denominator)
        assert 0 <= pl_ <= ex_hi_ and ph_ >= ex_lo_ and ph_ - pl_ <= 4, (
            f"CTRL 2B _lens3_prob_from_cos_w {lbl_p} failed: [{pl_},{ph_}] vs exact [{ex_lo_},{ex_hi_}]"
        )
    for t_q, u_q in ((Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(1, 2)), (Fraction(-1, 4), Fraction(1, 2)), (Fraction(-1, 2), Fraction(-1, 4))):
        tw_, uw_ = int(t_q * W), int(u_q * W)
        q_m1 = _lens3_prob_from_cos_w(tw_, uw_, -W, lower_only=False)
        q_m1p = _lens3_prob_from_cos_w(tw_, uw_, -W + 1, lower_only=False)
        q_0 = _lens3_prob_from_cos_w(tw_, uw_, 0, lower_only=False)
        q_p1m = _lens3_prob_from_cos_w(tw_, uw_, W - 1, lower_only=False)
        q_p1 = _lens3_prob_from_cos_w(tw_, uw_, W, lower_only=False)
        assert 0 <= q_m1[0] <= q_m1[1] <= W and 0 <= q_m1p[0] <= q_m1p[1] <= W
        assert 0 <= q_0[0] <= q_0[1] <= W and 0 <= q_p1m[0] <= q_p1m[1] <= W and 0 <= q_p1[0] <= q_p1[1] <= W
        assert q_m1[0] <= q_0[1] and q_0[0] <= q_p1[1]
    for t_q, u_q, g_q in (
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(0)),
        (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)),
        (Fraction(-1, 4), Fraction(1, 2), Fraction(-1, 2)),
        (Fraction(-1, 2), Fraction(1, 2), Fraction(0)),
        (Fraction(-1, 10), Fraction(1, 5), Fraction(3, 10)),
        (Fraction(-1, W), Fraction(1, 2), Fraction(-1, 2)),
        (Fraction(-3, 10), Fraction(3, 10), Fraction(0)),
        (Fraction(1, 2), Fraction(-1, 4), Fraction(-1, 2)),
        (Fraction(0), Fraction(-1, 2), Fraction(1, 2)),
        (Fraction(1, 5), Fraction(-1, 10), Fraction(3, 10)),
        (Fraction(1, 2), Fraction(-1, W), Fraction(-1, 2)),
        (Fraction(-1, 2), Fraction(-1, 2), Fraction(0)),
        (Fraction(-1, 4), Fraction(-1, 2), Fraction(1, 2)),
    ):
        tw_, uw_, gw_ = int(t_q * W), int(u_q * W), int(g_q * W)
        pl_only_, _ = _lens3_prob_from_cos_w(tw_, uw_, gw_, lower_only=True)
        pl_full_, ph_full_ = _lens3_prob_from_cos_w(tw_, uw_, gw_, lower_only=False)
        assert pl_only_ == pl_full_ and 0 <= pl_full_ <= ph_full_ <= W, (
            f"CTRL 2B lower_only mismatch at ({t_q},{u_q},{g_q}): only={pl_only_} vs full=[{pl_full_},{ph_full_}]"
        )
    ov_lo_neg, ov_hi_neg = _ov_acute_bounds_w(W // 4, W // 2, W // 2, lower_only=False)
    assert ov_lo_neg < ov_hi_neg, f"CTRL 2B ov_acute_bounds neg-ctrl failed: [{ov_lo_neg},{ov_hi_neg}]"
    bad_sub_lo = (W - W // 4) // 2 - ov_lo_neg
    good_sub_lo, good_sub_hi = _lens3_prob_from_cos_w(-(W // 4), W // 2, -(W // 2), lower_only=False)
    assert bad_sub_lo == good_sub_hi and bad_sub_lo > good_sub_lo, (
        f"CTRL 2B sub neg-ctrl failed: bad={bad_sub_lo} good=[{good_sub_lo},{good_sub_hi}]"
    )
    return "exact _lens3_prob irrational/boundary checks + all 4 quadrants lower_only==full + subtraction neg-ctrl OK"


def _ctrl_2b_odd() -> str:
    """Control Group 2B-odd: all 6 true odd-div-2 branches + preserved even q2_gp1_even + odd 1D lens + OOB neg-ctrl."""
    odd_cases = (
        ("ov_coinc_odd", _ov_acute_bounds_w, (W - 3, W // 2, W), 3),
        ("ov_cont_odd", _ov_acute_bounds_w, (W // 4, W - 3, W // 2), 3),
        ("q2_t1_odd", _lens3_prob_from_cos_w, (W, 1, 0), W + 1),
        ("q2_u1_odd", _lens3_prob_from_cos_w, (1, W, 0), W + 1),
        ("q2_gm1_odd", _lens3_prob_from_cos_w, (1, 2, -W), 3),
        # True odd g_w >= W case (L668-669: W + min(t, u) = W + 3 is ODD => [W//2 + 1, W//2 + 2]):
        ("q2_gp1_odd", _lens3_prob_from_cos_w, (W - 3, 3, W), W + 3),
    )
    for lbl_o, fn_o, args_o, n_ex_o in odd_cases:
        lo_o, hi_o = fn_o(*args_o, lower_only=False)
        lo_only_o, _ = fn_o(*args_o, lower_only=True)
        assert (n_ex_o & 1) == 1 and 2 * lo_o <= n_ex_o <= 2 * hi_o and hi_o == lo_o + 1 and lo_only_o == lo_o, (
            f"CTRL 2B odd-div-2 {lbl_o} failed: [{lo_o},{hi_o}] vs n_ex={n_ex_o}"
        )
        bad_odd_lo = ceil_div(n_ex_o, 2)
        assert 2 * bad_odd_lo > n_ex_o, f"CTRL 2B odd-div-2 neg-ctrl {lbl_o} failed: bad={bad_odd_lo} n_ex={n_ex_o}"
    # Even coincident-cap control (W + min(W-3, W//2) = 3*W//2, exact [3*W//8, 3*W//8]).
    ev_lo, ev_hi = _lens3_prob_from_cos_w(W - 3, W // 2, W, lower_only=False)
    ev_only_lo, _ = _lens3_prob_from_cos_w(W - 3, W // 2, W, lower_only=True)
    n_ex_ev = W + W // 2
    assert (n_ex_ev & 1) == 0 and ev_lo == 7500000000000000 == ev_hi == ev_only_lo and 2 * ev_lo == n_ex_ev, (
        f"CTRL 2B preserved even q2_gp1_even failed: [{ev_lo},{ev_hi}] only={ev_only_lo} vs n_ex={n_ex_ev}"
    )
    kodd_lo, kodd_hi = k3d_lens_1d_bounds(0, 1, U)
    assert kodd_lo == U // 4 and kodd_hi == U // 4 + 1 and 4 * U * kodd_lo <= U * (U + 1) <= 4 * U * kodd_hi, (
        f"CTRL 2B odd k3d_lens_1d_bounds(0,1,U) failed: [{kodd_lo},{kodd_hi}]"
    )
    oob_rejected = False
    try:
        _ov_acute_bounds_w(W + 1, 0, 0)
    except AssertionError:
        oob_rejected = True
    assert oob_rejected, "CTRL 2B neg-ctrl out-of-domain ua_w > W NOT rejected!"
    return "all 6 odd-div-2 + preserved q2_gp1_even=[7500000000000000,7500000000000000] + odd 1D + OOB OK"


def _ctrl_2b_lens1d(p_2a_s3: int, ref_02_lo: int, ref_02_hi: int) -> str:
    """Control Group 2B-lens1D: direct 1D Gauss-Bonnet spherical-lens benchmarks with per-panel timing."""
    if p_2a_s3 <= 0:
        p_2a_s3 = k3d_triangle_w_bounds(-U // 2, -U // 4, U // 2)
    if ref_02_lo <= 0:
        r02_lo_s = k3d_triangle_w_bounds(U // 5, U // 2, 4 * U // 5)
        ref_02_lo, ref_02_hi = r02_lo_s, r02_lo_s + 1

    def _run_bench(lbl_b: str, a_b: int, u_b: int, v_b: int, n_s: int, mp: int) -> tuple:
        p0 = _LENS_STATS["lens_panels"]
        ac0 = _LENS_STATS["acos_calls"]
        it0 = _LENS_STATS["reg3_iters"]
        tb_ns = time.perf_counter_ns()
        lo_b, hi_b = k3d_lens_1d_bounds(a_b, u_b, v_b, n_steps=n_s, max_panels=mp)
        dt_us = (time.perf_counter_ns() - tb_ns) // 1000
        dp = _LENS_STATS["lens_panels"] - p0
        dac = _LENS_STATS["acos_calls"] - ac0
        dit = _LENS_STATS["reg3_iters"] - it0
        us_per_p = (dt_us // dp) if dp > 0 else 0
        print(
            f"    [2B-lens1D {lbl_b}] bracket=[{lo_b},{hi_b}] gap={hi_b - lo_b} | "
            f"panels={dp} acos={dac} reg3_it={dit} | {dt_us // 1000} ms ({us_per_p} us/panel)",
            flush=True,
        )
        return lo_b, hi_b

    lm1_r2a = k3d_triangle_w_bounds(-1, 0, 0)
    lm1_lo, lm1_hi = _run_bench("(-1,0,0)", -1, 0, 0, 32, 256)
    assert lm1_lo <= lm1_r2a <= lm1_hi, f"CTRL 2B near-pi (-1,0,0) failed: [{lm1_lo},{lm1_hi}] vs 2A={lm1_r2a}"
    l00_lo, l00_hi = _run_bench("(0,0,0)", 0, 0, 0, 32, 1024)
    assert l00_lo <= 7957747 <= l00_hi and l00_hi - l00_lo < 60000, f"CTRL 2B (0,0,0) failed: [{l00_lo},{l00_hi}]"
    lm5_lo, lm5_hi = _run_bench("(-0.5,0.5,0.5)", -U // 2, U // 2, U // 2, 32, 2048)
    assert lm5_lo <= U // 8 <= lm5_hi and lm5_hi - lm5_lo <= 15000, (
        f"Route 2B (-0.5,0.5,0.5) exact 1/8 bracket failed: [{lm5_lo},{lm5_hi}] vs {U // 8}"
    )
    lpyt_lo, lpyt_hi = _run_bench("(0,3/5,4/5)", 0, 3 * U // 5, 4 * U // 5, 32, 1024)
    assert lpyt_lo <= (7 * U) // 20 <= lpyt_hi and lpyt_hi - lpyt_lo <= 2000, (
        f"Route 2B tangent (0,3/5,4/5) exact 7/20 failed: [{lpyt_lo},{lpyt_hi}] vs {7 * U // 20}"
    )
    p_2b = [
        _run_bench(lbl_s3, a, b, c, 32, 256)
        for lbl_s3, (a, b, c) in (
            ("S3_m5_m25_p5", (-U // 2, -U // 4, U // 2)),
            ("S3_m5_p5_m25", (-U // 2, U // 2, -U // 4)),
            ("S3_p5_m5_m25", (U // 2, -U // 2, -U // 4)),
        )
    ]
    assert all(lo <= hi for lo, hi in p_2b) and max(lo for lo, _ in p_2b) <= min(hi for _, hi in p_2b), (
        f"Route 2B S3 overlap failed: {p_2b}"
    )
    assert all(lo <= p_2a_s3 <= hi for lo, hi in p_2b), f"Route 2B vs 2A S3 mismatch: 2B={p_2b} vs 2A={p_2a_s3}"
    l2b_2, h2b_2 = _run_bench("S3(+0.2,+0.5,+0.8)", U // 5, U // 2, 4 * U // 5, 32, 1024)
    assert l2b_2 <= ref_02_hi and ref_02_lo <= h2b_2 and h2b_2 - l2b_2 <= 10000, (
        f"Route 2B vs exact S3(+0.2,+0.5,+0.8) mismatch: [{l2b_2},{h2b_2}] vs [{ref_02_lo},{ref_02_hi}]"
    )
    return f"K(0,0,0)=[{l00_lo},{l00_hi}], K(-0.5,0.5,0.5)=[{lm5_lo},{lm5_hi}]==1/8, K(0,0.6,0.8)=[{lpyt_lo},{lpyt_hi}]==7/20, S3={p_2b}"


def _ctrl_2c_bnb() -> str:
    """Control Group 2C-bnb: exact-R homogeneity + monotone interval B&B + B_q^2 <= A_q * C_q (+1-ULP neg-ctrls)."""
    # Completely independent pure-Fraction reference (ZERO shared code with _eval_R_num_int or verify_cos_min_bnb_int):
    def _exact_R_frac(D_f: Fraction, v_i: int, e_i: int, C_i: int, B_i: int) -> Fraction:
        m_f = Fraction(v_i, 200 * U)
        b_f = Fraction(e_i, 100 * U)
        C_f = Fraction(C_i, U)
        B_f = Fraction(B_i, U)
        p_f = min(B_f, max(C_f, min(m_f + Fraction(33, 50) * D_f, b_f + Fraction(3, 4) * D_f)))
        return p_f if p_f >= D_f else D_f

    def _cmp_irrat_sqrt_rat(P_r: int, Q_r: int, T_f: Fraction) -> int:
        """
        Exact sign of (sqrt(P_r / Q_r) - T_f) for P_r > 0, Q_r > 0 and any rational T_f:
        returns +1 if sqrt(P_r/Q_r) > T_f, -1 if sqrt(P_r/Q_r) < T_f, 0 if equal.
        (When P_r/Q_r is provably irrational, callers assert != 0.)
        """
        assert P_r > 0 and Q_r > 0
        if T_f <= 0:
            return 1
        lhs = P_r * (T_f.denominator ** 2)
        rhs = Q_r * (T_f.numerator ** 2)
        if lhs == rhs:
            return 0
        return 1 if lhs > rhs else -1

    def _irr_lt_irr(P1: int, Q1: int, s1: Fraction, L1: Fraction, P2: int, Q2: int, s2: Fraction, L2: Fraction) -> bool:
        """
        Exact comparison (sqrt(P1/Q1) - s1)/L1 < (sqrt(P2/Q2) - s2)/L2 for L1, L2 > 0.
        Equivalent to A*sqrt(r1) - B*sqrt(r2) < C with A = L2 > 0, B = L1 > 0, r1 = P1/Q1, r2 = P2/Q2,
        C = L1*L2*(s1/L1 - s2/L2).
        """
        assert P1 > 0 and Q1 > 0 and L1 > 0 and P2 > 0 and Q2 > 0 and L2 > 0
        r1 = Fraction(P1, Q1)
        r2 = Fraction(P2, Q2)
        A, B = L2, L1
        X2, Y2 = A * A * r1, B * B * r2
        C = L1 * L2 * (s1 / L1 - s2 / L2)
        if C == 0:
            return X2 < Y2
        if C > 0:
            # X - Y < C <=> not (X >= C + Y > 0) <=> not (D >= 0 and D^2 >= 4*C^2*Y^2)
            D = X2 - (C * C + Y2)
            return not (D >= 0 and D * D >= 4 * C * C * Y2)
        # C < 0: X - Y < -(-C) <=> Y - X > -C > 0 <=> Y^2 > X^2 and D > 0 and D^2 > 4*C^2*X^2
        if Y2 <= X2:
            return False
        D = Y2 - (C * C + X2)
        return D > 0 and D * D > 4 * C * C * X2

    # Self-check _cmp_irrat_sqrt_rat and _irr_lt_irr (forward, reverse, exact equality, all 3 signs of C):
    assert _cmp_irrat_sqrt_rat(25, 9, Fraction(5, 3)) == 0
    assert _cmp_irrat_sqrt_rat(2, 1, Fraction(7, 5)) == 1 and _cmp_irrat_sqrt_rat(2, 1, Fraction(0)) == 1
    assert _cmp_irrat_sqrt_rat(2, 1, Fraction(3, 2)) == -1
    assert _irr_lt_irr(25, 1, Fraction(0), Fraction(1), 9, 1, Fraction(0), Fraction(1)) is False     # 5 < 3 False
    assert _irr_lt_irr(9, 1, Fraction(0), Fraction(1), 25, 1, Fraction(0), Fraction(1)) is True      # 3 < 5 True (reverse)
    assert _irr_lt_irr(25, 1, Fraction(0), Fraction(1), 9, 1, Fraction(-2), Fraction(1)) is False    # 5 < 5 False (C=+2 eq)
    assert _irr_lt_irr(9, 1, Fraction(-2), Fraction(1), 25, 1, Fraction(0), Fraction(1)) is False    # 5 < 5 False (C=-2 eq)
    assert _irr_lt_irr(25, 1, Fraction(0), Fraction(1), 9, 1, Fraction(-3), Fraction(1)) is True     # 5 < 6 True  (C=+3)
    assert _irr_lt_irr(9, 1, Fraction(-3), Fraction(1), 25, 1, Fraction(0), Fraction(1)) is False    # 6 < 5 False (reverse)
    assert _irr_lt_irr(49, 1, Fraction(0), Fraction(1), 9, 1, Fraction(-3), Fraction(1)) is False    # 7 < 6 False (C=+3)
    assert _irr_lt_irr(9, 1, Fraction(-3), Fraction(1), 49, 1, Fraction(0), Fraction(1)) is True     # 6 < 7 True  (reverse)
    assert _irr_lt_irr(2, 1, Fraction(1), Fraction(1), 1, 1, Fraction(1, 2), Fraction(1)) is True    # sqrt(2)-1=0.414 < 1-1/2=0.5 True
    assert _irr_lt_irr(1, 1, Fraction(1, 2), Fraction(1), 2, 1, Fraction(1), Fraction(1)) is False   # 0.5 < sqrt(2)-1 False (reverse)
    assert _irr_lt_irr(2, 1, Fraction(1), Fraction(1), 1, 1, Fraction(3, 4), Fraction(1)) is False   # sqrt(2)-1=0.414 < 1-3/4=0.25 False
    assert _irr_lt_irr(1, 1, Fraction(3, 4), Fraction(1), 2, 1, Fraction(1), Fraction(1)) is True    # 0.25 < sqrt(2)-1 True (reverse)
    assert _irr_lt_irr(2, 1, Fraction(1), Fraction(1), 2, 1, Fraction(1), Fraction(1)) is False      # sqrt(2)-1 < sqrt(2)-1 False (eq)
    assert _irr_lt_irr(19, 1, Fraction(0), Fraction(1), 26, 1, Fraction(1, 2), Fraction(1)) is True     # sqrt(19) < sqrt(26) - 1/2 (diff=-0.740 < -0.5, C=-1/2) True
    assert _irr_lt_irr(26, 1, Fraction(1, 2), Fraction(1), 19, 1, Fraction(0), Fraction(1)) is False    # sqrt(26) - 1/2 < sqrt(19) (reverse) False
    assert _irr_lt_irr(9, 4, Fraction(0), Fraction(1), 4, 1, Fraction(1, 2), Fraction(1)) is False      # 3/2 < 2 - 1/2 = 3/2 (C=-1/2 eq) False
    assert _irr_lt_irr(4, 1, Fraction(1, 2), Fraction(1), 9, 4, Fraction(0), Fraction(1)) is False      # 2 - 1/2 < 3/2 (C=+1/2 eq) False
    assert _irr_lt_irr(22, 1, Fraction(0), Fraction(1), 26, 1, Fraction(1, 2), Fraction(1)) is False    # sqrt(22) < sqrt(26) - 1/2 (diff=-0.409 < -0.5, C=-1/2) False
    assert _irr_lt_irr(26, 1, Fraction(1, 2), Fraction(1), 22, 1, Fraction(0), Fraction(1)) is True     # sqrt(26) - 1/2 (4.599) < sqrt(22) (4.690) (reverse) True
    assert _irr_lt_irr(22, 1, Fraction(1, 2), Fraction(1), 26, 1, Fraction(0), Fraction(1)) is True     # sqrt(22) - 1/2 < sqrt(26) (4.190 < 5.099, C=+1/2) True
    assert _irr_lt_irr(26, 1, Fraction(0), Fraction(1), 22, 1, Fraction(1, 2), Fraction(1)) is False    # sqrt(26) < sqrt(22) - 1/2 (reverse) False

    def _exact_min_info(l_i: int, h_i: int, rho_den_i: int, v_i: int, e_i: int, C_i: int, B_i: int) -> tuple:
        """
        Returns (floor_u, exact_rational_or_None, best_ep_f) for min_{D in [l_i/U, h_i/U]} f(D).
        - Evaluates ALL outer endpoints and ALL interior kinks as exact rational candidates.
        - For each interior stationary point d0* = sqrt((L^2 - al^2) / (1 - be^2)):
          * Exact perfect-square test on reduced P/Q = (L^2 - al^2)*(1 - be^2) separates rational vs irrational roots.
          * For irrational roots, certifies floor_u = m (of either sign) via TWO independent exact integer square
            comparisons: sqrt(P/Q) > sh + L*(m/U) AND sqrt(P/Q) < sh + L*((m+1)/U) (strict open interval!).
        - Compares any rational vs irrational candidates in the same 1/U grid cell via exact _cmp_irrat_sqrt_rat.
        """
        L_f = Fraction(rho_den_i, U)
        L2 = L_f * L_f
        l_f, h_f = Fraction(l_i, U), Fraction(h_i, U)
        m_f, b_f = Fraction(v_i, 200 * U), Fraction(e_i, 100 * U)
        C_f, B_f = Fraction(C_i, U), Fraction(B_i, U)
        c_f, a_f = Fraction(33, 50), Fraction(3, 4)

        def _f_val(D_f: Fraction) -> Fraction:
            r_f = _exact_R_frac(D_f, v_i, e_i, C_i, B_i)
            return (L2 + D_f * D_f - r_f * r_f) / (2 * L_f * D_f)

        def _cand_lt(c1: tuple, c2: tuple) -> bool:
            """Exact strict less-than between two candidates ('rat', fl, val, None) or ('irr', fl, None, (P, Q, sh, L))."""
            if c1[1] != c2[1]:
                return c1[1] < c2[1]
            k1, _, v1, m1 = c1
            k2, _, v2, m2 = c2
            if k1 == "rat" and k2 == "rat":
                return v1 < v2
            if k1 == "rat" and k2 == "irr":
                P2, Q2, s2, L2_ = m2
                return _cmp_irrat_sqrt_rat(P2, Q2, s2 + L2_ * v1) > 0
            if k1 == "irr" and k2 == "rat":
                P1, Q1, s1, L1_ = m1
                return _cmp_irrat_sqrt_rat(P1, Q1, s1 + L1_ * v2) < 0
            P1, Q1, s1, L1_ = m1
            P2, Q2, s2, L2_ = m2
            return _irr_lt_irr(P1, Q1, s1, L1_, P2, Q2, s2, L2_)

        ep_l, ep_h = _f_val(l_f), _f_val(h_f)
        best_ep = ep_l if ep_l <= ep_h else ep_h
        if l_i == h_i:
            return (ep_l.numerator * U) // ep_l.denominator, ep_l, best_ep

        lines = [(C_f, Fraction(0)), (B_f, Fraction(0)), (m_f, c_f), (b_f, a_f), (Fraction(0), Fraction(1))]
        kinks = {l_f, h_f}
        for i in range(len(lines)):
            a1, b1 = lines[i]
            for j in range(i + 1, len(lines)):
                a2, b2 = lines[j]
                if b1 != b2:
                    d = (a2 - a1) / (b1 - b2)
                    if l_f < d < h_f:
                        kinks.add(d)
        pts = sorted(kinks)
        # Evaluate ALL outer endpoints and ALL interior kinks as exact rational candidates:
        best_val = _f_val(pts[0])
        best_cand = ("rat", (best_val.numerator * U) // best_val.denominator, best_val, None)
        for kp in pts[1:]:
            vk = _f_val(kp)
            cand_k = ("rat", (vk.numerator * U) // vk.denominator, vk, None)
            if _cand_lt(cand_k, best_cand):
                best_cand = cand_k

        for idx in range(len(pts) - 1):
            x0, x1 = pts[idx], pts[idx + 1]
            r0, r1 = _exact_R_frac(x0, v_i, e_i, C_i, B_i), _exact_R_frac(x1, v_i, e_i, C_i, B_i)
            be = (r1 - r0) / (x1 - x0)
            al = r0 - be * x0
            assert _exact_R_frac((x0 + x1) / 2, v_i, e_i, C_i, B_i) == al + be * ((x0 + x1) / 2)
            diff_L = L2 - al * al
            if diff_L > 0 and be < 1:
                om = Fraction(1) - be * be
                d_sq = diff_L / om
                if x0 * x0 < d_sq < x1 * x1:
                    # Exact stationary minimum f(d0*) = (sqrt(rad_f) - al * be) / L_f:
                    rad_f = diff_L * om
                    sh_f = al * be
                    P_r, Q_r = rad_f.numerator, rad_f.denominator
                    p_root = math.isqrt(P_r)
                    q_root = math.isqrt(Q_r)
                    if p_root * p_root == P_r and q_root * q_root == Q_r:
                        # Exact rational square root (e.g. K3b: 1225/4096 = (35/64)^2 => exact 1/8, zero +1 slack!):
                        sqrt_f = Fraction(p_root, q_root)
                        assert sqrt_f * sqrt_f == rad_f
                        ex_v = (sqrt_f - sh_f) / L_f
                        ex_fl = (ex_v.numerator * U) // ex_v.denominator
                        cand_i = ("rat", ex_fl, ex_v, None)
                    else:
                        # Provably irrational square root (reduced P_r/Q_r not a rational square):
                        # Use K_s=10^24 ONLY to pick candidate integer m; soundness is certified independently
                        # by TWO exact integer square comparisons on BOTH sides of m/U and (m+1)/U!
                        K_s = 10 ** 24
                        s_lo = math.isqrt((P_r * (K_s * K_s)) // Q_r)
                        s_hi = s_lo + 1
                        assert s_lo * s_lo * Q_r < P_r * (K_s * K_s) < s_hi * s_hi * Q_r
                        lo_u = ((Fraction(s_lo, K_s) - sh_f) * U) / L_f
                        hi_u = ((Fraction(s_hi, K_s) - sh_f) * U) / L_f
                        m_i = lo_u.numerator // lo_u.denominator
                        # Open-interval right-endpoint check (lo_u < U*f(d0*) < hi_u => need hi_u <= m_i + 1)
                        # followed by TWO independent exact integer square comparisons for m_i / U and (m_i + 1) / U:
                        assert hi_u <= m_i + 1, f"Open interval straddles integer boundary: lo_u={lo_u}, hi_u={hi_u}, m={m_i}"
                        assert _cmp_irrat_sqrt_rat(P_r, Q_r, sh_f + L_f * Fraction(m_i, U)) > 0, (
                            f"Exact lower square comparison failed at m={m_i} for sqrt({P_r}/{Q_r})"
                        )
                        assert _cmp_irrat_sqrt_rat(P_r, Q_r, sh_f + L_f * Fraction(m_i + 1, U)) < 0, (
                            f"Exact upper square comparison failed at m+1={m_i + 1} for sqrt({P_r}/{Q_r})"
                        )
                        cand_i = ("irr", m_i, None, (P_r, Q_r, sh_f, L_f))
                    if _cand_lt(cand_i, best_cand):
                        best_cand = cand_i
        best_kind, best_floor, best_rat, _ = best_cand
        if best_kind == "rat":
            assert best_floor == (best_rat.numerator * U) // best_rat.denominator
        return best_floor, best_rat, best_ep

    # 1) Representation invariance & homogeneity checks for _eval_R_num_int(p, q, ...) across ALL 5 pieces:
    #    Same rational D = p/q with distinct (p, q) pairs (and arbitrary scaling k) MUST satisfy:
    #      _eval_R_num_int(k*p, k*q, ...) == k * _eval_R_num_int(p, q, ...)
    #      Fraction(_eval_R_num_int(p, q, ...), 200 * U * q) == _exact_R_frac(Fraction(p, q), ...)
    rep_test_specs = (
        ("D_piece",      0,       0,        U // 2, 2 * U),
        ("C_piece",      0,       0,        8 * U // 5, 9 * U // 5),
        ("B_piece",      200 * U, 100 * U,  U,      3 * U // 2),
        ("m+cD_piece",   250 * U, 250 * U,  U,      3 * U),
        ("b+aD_piece",   200 * U, 225 * U // 4, U,  2 * U),
    )
    for lbl_p, v_i, e_i, C_i, B_i in rep_test_specs:
        for D_f, pq_list in (
            (Fraction(5, 4), ((5, 4), (25, 20), (5 * U, 4 * U), (15 * U, 12 * U), (35 * U, 28 * U))),
            (Fraction(1, 1), ((1, 1), (7, 7), (U, U), (3 * U, 3 * U))),
            (Fraction(3, 2), ((3, 2), (9, 6), (3 * U, 2 * U), (15 * U, 10 * U))),
            (Fraction(13, 10), ((13, 10), (26, 20), (13 * U, 10 * U))),
        ):
            r_ref = _exact_R_frac(D_f, v_i, e_i, C_i, B_i)
            for p_t, q_t in pq_list:
                assert Fraction(p_t, q_t) == D_f
                r_got = _eval_R_num_int(p_t, q_t, v_i, e_i, C_i, B_i)
                assert Fraction(r_got, 200 * U * q_t) == r_ref, (
                    f"CTRL 2C _eval_R_num_int {lbl_p} D={D_f} ({p_t},{q_t}) mismatch: "
                    f"{Fraction(r_got, 200 * U * q_t)} != {r_ref}"
                )
                # Also verify degree-1 homogeneity under scaling k:
                for k_sc in (2, 3, 7, U):
                    r_sc = _eval_R_num_int(k_sc * p_t, k_sc * q_t, v_i, e_i, C_i, B_i)
                    assert r_sc == k_sc * r_got, (
                        f"CTRL 2C homogeneity failed on {lbl_p} D={D_f} k={k_sc}: {r_sc} != {k_sc * r_got}"
                    )

    # 2) Full B&B suite: all 11 K1-K5f + multi-kink collision + interior 5-line collision + exact 0-target + neg endpoint:
    #    First prints unified per-case diagnostics (exact rational params, all endpoint/kink/interior values,
    #    expected vs computed, bnb(fl) & bnb(fl+1)) for ALL 15 cases, then enforces EVERY strict assertion!
    #    Exact rational expectations derived independently piece-by-piece from R(D) & f(D):
    #      K5a: C=8/5 on [1,8/5] (inc, f(1)=-7/25), D on [8/5,17/10] (f>=5/17)        => min = -7/25
    #      K5b: b+aD on [1,11/10] (dec, f(1)=71/800 -> f(11/10)=287/3520), B on [11/10,6/5] (inc) => min = 287/3520
    #      K5c: b+aD on [1,7500001/7500000] (dec -> kink f=159749997000007/1800000240000000), B on [kink,6/5] (inc)
    #      K5d: b+aD on [1,11/10] (dec -> 287/3520), B on [11/10,57/40] (inc), D on [57/40,3/2] (f>=1/3) => min = 287/3520
    #      K5e: C=B=3/2 on [1,3/2] (inc, f(1)=-1/8), D on [3/2,8/5] (f>=5/16)         => min = -1/8
    #      K5f: D on [13/10,3/2] (dec, f(3/2)=1/3)                                    => min = 1/3
    bnb_suite = (
        ("K1_zero_excess",   U,          3 * U // 2,  U,          0,       0,            U // 2,     2 * U,       Fraction(1, 3)),
        ("K2_single_point",  U,          U,           U,          200 * U, 100 * U,      U,          3 * U // 2,  Fraction(-1, 8)),
        ("K3a_d0_below_l",   U,          3 * U // 2,  U,          200 * U, 150 * U,      U,          17 * U // 10, Fraction(-1889, 5000)),
        ("K3b_interior_pos", U,          3 * U // 2,  U,          200 * U, 225 * U // 4, U,          2 * U,       Fraction(1, 8)),
        ("K4_neg_radical",   4 * U // 5, U,           87500000,   200 * U, 125 * U // 2, U,          2 * U,       None),
        ("K5a_C_clamped",    U,          17 * U // 10, U,         0,       0,            8 * U // 5, 9 * U // 5,  Fraction(-7, 25)),
        ("K5b_kink_B_clamp", U,          6 * U // 5,  U,          200 * U, 60 * U,       U,          142500000,   Fraction(287, 3520)),
        ("K5c_10ulp_near_B", U,          6 * U // 5,  U,          200 * U, 60 * U,       U,          135000010,   Fraction(159749997000007, 1800000240000000)),
        ("K5d_B_lt_h",       U,          3 * U // 2,  U,          200 * U, 60 * U,       U,          142500000,   Fraction(287, 3520)),
        ("K5e_tie_C_eq_B",   U,          8 * U // 5,  U,          0,       0,            3 * U // 2, 3 * U // 2,  Fraction(-1, 8)),
        ("K5f_D_via_x_ge_B", 13 * U // 10, 3 * U // 2, U,         200 * U, 100 * U,      U,          6 * U // 5,  Fraction(1, 3)),
        ("Kcol_ep_5line",    U,          3 * U // 2,  U,          102 * U, 75 * U // 2,  3 * U // 2, 3 * U // 2,  Fraction(-1, 8)),
        ("Kcol_int_5line",   5 * U // 4, 7 * U // 4,  U,          102 * U, 75 * U // 2,  3 * U // 2, 3 * U // 2,  Fraction(1, 8)),
        ("Kneg_pyt_neg",     3 * U // 4, U,             3 * U // 5,   200 * U, 100 * U,      U,          U,           Fraction(-31, 360)),
        ("K0_zero_tgt_pyt",  U // 2,     U,             4 * U // 5,   200 * U, 55 * U,       U // 2,     U,           Fraction(0)),
        ("Kneg_mcD_int",     11 * U // 10, 17 * U // 10, 19 * U // 10, 320 * U, 350 * U,      U,          4 * U,       None),
    )
    k4_tgt = None
    kneg_mcd_tgt = None
    bnb_errs = []
    print(f"  [CTRL 2C-bnb DIAGNOSTICS] checking all {len(bnb_suite)} B&B cases...", flush=True)
    for lbl, li, hi, ri, vi, ei, Ci, Bi, exp_exact in bnb_suite:
        L_d = Fraction(ri, U)
        l_d, h_d = Fraction(li, U), Fraction(hi, U)
        m_d, b_d = Fraction(vi, 200 * U), Fraction(ei, 100 * U)
        C_d, B_d = Fraction(Ci, U), Fraction(Bi, U)
        # Collect exact endpoint/kink values & interior stationary info independently for full visibility:
        ep_info = []
        for kp in sorted({l_d, h_d, C_d, B_d, m_d / Fraction(17, 50), b_d / Fraction(1, 4),
                          (C_d - m_d) / Fraction(33, 50), (B_d - m_d) / Fraction(33, 50),
                          (C_d - b_d) / Fraction(3, 4), (B_d - b_d) / Fraction(3, 4),
                          (m_d - b_d) / Fraction(9, 100)}):
            if l_d <= kp <= h_d:
                rk = _exact_R_frac(kp, vi, ei, Ci, Bi)
                fk = (L_d * L_d + kp * kp - rk * rk) / (2 * L_d * kp)
                ep_info.append(f"D={kp}:R={rk},f={fk}")
        fl_i, ex_f, best_ep_f = _exact_min_info(li, hi, ri, vi, ei, Ci, Bi)
        ok_exact = verify_cos_min_bnb_int(li, hi, ri, vi, ei, Ci, Bi, fl_i)
        ok_plus1 = verify_cos_min_bnb_int(li, hi, ri, vi, ei, Ci, Bi, fl_i + 1)
        exp_ok = True if exp_exact is None else (ex_f == exp_exact and fl_i == (exp_exact.numerator * U) // exp_exact.denominator)
        status = "OK" if (exp_ok and ok_exact is True and ok_plus1 is False) else "FAIL"
        print(
            f"    [{status:4s} {lbl:16s}] [l,h]=[{l_d},{h_d}] L={L_d} m={m_d} b={b_d} C={C_d} B={B_d} | "
            f"pts=({'; '.join(ep_info)}) | got=({fl_i}, {ex_f}) exp={exp_exact} | bnb(fl)={ok_exact} bnb(fl+1)={ok_plus1}",
            flush=True,
        )
        if not exp_ok:
            bnb_errs.append(f"{lbl}: got ({fl_i}, {ex_f}) != expected {exp_exact}")
        if lbl == "K3b_interior_pos":
            # Explicitly verify K3b R(1)=21/16, R(3/2)=27/16, R(5/4)=3/2 and STRICT INTERIOR minimum:
            #   f(5/4) = 1/8 = 0.125 < f(3/2) = 103/768 (~0.134115) < f(1) = 71/512 (~0.138672).
            if not (
                _exact_R_frac(Fraction(1), vi, ei, Ci, Bi) == Fraction(21, 16)
                and _exact_R_frac(Fraction(3, 2), vi, ei, Ci, Bi) == Fraction(27, 16)
                and _exact_R_frac(Fraction(5, 4), vi, ei, Ci, Bi) == Fraction(3, 2)
                and (Fraction(1) + Fraction(1) - Fraction(21, 16) ** 2) / 2 == Fraction(71, 512) > Fraction(1, 8)
                and (Fraction(1) + Fraction(9, 4) - Fraction(27, 16) ** 2) / 3 == Fraction(103, 768) > Fraction(1, 8)
                and best_ep_f == Fraction(103, 768) > Fraction(1, 8)
                and ex_f == Fraction(1, 8) and fl_i == U // 8
            ):
                bnb_errs.append(f"K3b_interior_pos strict interior checks failed (fl={fl_i}, ex={ex_f}, ep={best_ep_f})")
        if lbl == "K4_neg_radical":
            ep_fl = (best_ep_f.numerator * U) // best_ep_f.denominator
            if not (fl_i < 0 and ex_f is None and fl_i < ep_fl):
                bnb_errs.append(f"K4_neg_radical strict interior neg checks failed (fl={fl_i}, ep_fl={ep_fl})")
            k4_tgt = fl_i
        if lbl == "Kneg_mcD_int":
            ep_fl = (best_ep_f.numerator * U) // best_ep_f.denominator
            if not (fl_i < 0 and ex_f is None and fl_i < ep_fl):
                bnb_errs.append(f"Kneg_mcD_int strict interior neg checks failed (fl={fl_i}, ep_fl={ep_fl})")
            kneg_mcd_tgt = fl_i
        if lbl == "Kneg_pyt_neg":
            # Original [3/4, 1] input has f(3/4)=-31/360 < 0 < f(4/5)=0 < f(1)=3/10 => target=0 MUST be rejected!
            if verify_cos_min_bnb_int(li, hi, ri, vi, ei, Ci, Bi, 0) is not False:
                bnb_errs.append("Kneg_pyt_neg false target=0 NOT rejected!")
        if lbl == "K0_zero_tgt_pyt":
            # Exact 3-4-5 Pythagorean interior-kink zero min: f(1/2)=11/256 > 0, f(3/5)=0, f(1)=2/5 > 0!
            if not (
                _exact_R_frac(Fraction(1, 2), vi, ei, Ci, Bi) == Fraction(37, 40)
                and _exact_R_frac(Fraction(3, 5), vi, ei, Ci, Bi) == Fraction(1)
                and best_ep_f == Fraction(11, 256) > 0
                and ex_f == Fraction(0) and fl_i == 0
            ):
                bnb_errs.append(f"K0_zero_tgt_pyt exact interior-kink zero checks failed (fl={fl_i}, ex={ex_f}, ep={best_ep_f})")
        if ok_exact is not True:
            bnb_errs.append(f"{lbl}: exact min target={fl_i} NOT accepted!")
        if ok_plus1 is not False:
            bnb_errs.append(f"{lbl}: +1-ULP neg-ctrl target={fl_i + 1} NOT rejected!")
    assert not bnb_errs, "CTRL 2C bnb_suite failures: " + " | ".join(bnb_errs)
    assert k4_tgt is not None and kneg_mcd_tgt is not None

    # 3) Independent subcell-partition control (count, exact endpoints, zero gap/overlap/omission)
    #    matching verify_matching_lower.py:fp_radius_cells(B_xl, C_xl, j_sub) verbatim on BOTH
    #    C_xl == U (shell-only) and C_xl > U (core + shell) real boxes for j_sub in (1, 4, 12, 24):
    part_checked = [0, 0]  # [count with C_xl == U, count with C_xl > U]
    for ri_p in range(1, 24):
        r_p = ri_p * U // 24
        R_p = (ri_p + 1) * U // 24
        for ti_p in range(24):
            t_p = 2 * U * (ti_p * ti_p) // (24 * 24)
            T_p = 2 * U * ((ti_p + 1) * (ti_p + 1)) // (24 * 24)
            su_probe = _fp_box_setup(r_p, R_p, t_p, T_p, 18, 12)
            if su_probe is None:
                continue
            C_xl_p, B_xl_p = su_probe[5], su_probe[6]
            kind_idx = 1 if C_xl_p > U else 0
            if part_checked[kind_idx] >= 2:
                continue
            part_checked[kind_idx] += 1
            for j_sub_t in (1, 4, 12, 24):
                su_j = _fp_box_setup(r_p, R_p, t_p, T_p, 18, j_sub_t)
                assert su_j is not None
                C_xl_j, B_xl_j = su_j[5], su_j[6]
                sub_j = su_j[-1]
                assert C_xl_j == C_xl_p and B_xl_j == B_xl_p
                core_j = [x for x in sub_j if x[2] is True]
                shell_j = [x for x in sub_j if x[2] is False]
                exp_mc = max(1, j_sub_t // 4) if C_xl_j > U else 0
                assert len(core_j) == exp_mc and len(shell_j) == j_sub_t and len(sub_j) == exp_mc + j_sub_t, (
                    f"Subcell count mismatch at ({ri_p},{ti_p}) j_sub={j_sub_t}: core={len(core_j)}/{exp_mc}, shell={len(shell_j)}/{j_sub_t}"
                )
                assert all(lc < hc for lc, hc, _ in sub_j), f"Non-positive subcell width at ({ri_p},{ti_p}) j_sub={j_sub_t}"
                assert all(sub_j[k][1] == sub_j[k + 1][0] for k in range(len(sub_j) - 1)), (
                    f"Subcell gap/overlap at ({ri_p},{ti_p}) j_sub={j_sub_t}"
                )
                assert sub_j[0][0] == U and sub_j[-1][1] == B_xl_j, (
                    f"Subcell outer endpoints mismatch at ({ri_p},{ti_p}) j_sub={j_sub_t}: [{sub_j[0][0]},{sub_j[-1][1]}] vs [U,{B_xl_j}]"
                )
                if C_xl_j > U:
                    assert core_j[-1][1] == C_xl_j and shell_j[0][0] == C_xl_j
                assert sum(hc - lc for lc, hc, _ in sub_j) == B_xl_j - U
                assert sum(hc ** 3 - lc ** 3 for lc, hc, _ in sub_j) == B_xl_j ** 3 - U ** 3
            if part_checked[0] >= 2 and part_checked[1] >= 2:
                break
        if part_checked[0] >= 2 and part_checked[1] >= 2:
            break
    assert part_checked[0] >= 1 and part_checked[1] >= 1, f"Subcell partition check missed C_xl==U or C_xl>U: {part_checked}"

    # 4) End-to-end real non-empty box traversal check (EXACT same code path as crosscheck_grid!):
    #    Exercises _fp_box_setup (all 17 unpacked fields incl. C_zh & explicit j_sub), core & shell q_i,
    #    u_g/v_g/A_i, u_ex/v_ex, Route 2C (both u_ex & v_ex), Route 2A, w_i/dvol_i/term0/term2, and Route 2B.
    def _find_and_run_real_box(want_core: bool) -> tuple:
        n_t, m_t, j_t = 24, 18, 12
        for ri_t in range(1, n_t):
            r_t = ri_t * U // n_t
            R_t = (ri_t + 1) * U // n_t
            for ti_t in range(n_t):
                t_t = 2 * U * (ti_t * ti_t) // (n_t * n_t)
                T_t = 2 * U * ((ti_t + 1) * (ti_t + 1)) // (n_t * n_t)
                su_t = _fp_box_setup(r_t, R_t, t_t, T_t, m_t, j_t)
                if su_t is None:
                    continue
                has_kind = any((l_t < h_t) and (ic_t is want_core) for l_t, h_t, ic_t in su_t[-1])
                if not has_kind:
                    continue
                st_t = _new_crosscheck_state()
                stats_t = _process_crosscheck_box(ri_t, ti_t, r_t, R_t, t_t, T_t, m_t, j_t, st_t, collect_diag=True)
                kind_key = "pos_in_core" if want_core else "pos_in_shell"
                if stats_t[kind_key] > 0:
                    assert stats_t["subcells"] == stats_t["bnb_proved"] > 0
                    assert stats_t["r2a_proved"] == stats_t["step0_cells"] + stats_t["rescued_cells"] > 0
                    assert st_t["tot_fp"][0] == st_t["tot0"][0] + st_t["delta_nr"][0] + st_t["mass_fpv"][0]
                    assert st_t["tot_fp"][1] == st_t["tot0"][1] + st_t["delta_nr"][1] + st_t["mass_fpv"][1]
                    return (ri_t, ti_t), stats_t
        raise AssertionError(f"CTRL 2C real-box traversal failed to find non-empty box (want_core={want_core})")

    box_core_id, box_core_st = _find_and_run_real_box(True)
    box_shell_id, box_shell_st = _find_and_run_real_box(False)
    # 5) Also test a real box with Y(r) > Y(R) strictly (e.g. ri=15, ti=22 on 24x18x12 => r=0.625 > 43/75):
    #    verifies z_i = Y(R) + 200*t < Z_i = Y(r) + 200*T and full Route 2C+2A+2B traversal on that box!
    r_y, R_y = 15 * U // 24, 16 * U // 24
    t_y, T_y = 2 * U * (22 * 22) // (24 * 24), 2 * U * (23 * 23) // (24 * 24)
    Y_lo_y = min(132 * U, 175 * U - 75 * r_y)
    Y_hi_y = min(132 * U, 175 * U - 75 * R_y)
    assert Y_lo_y > Y_hi_y
    su_y = _fp_box_setup(r_y, R_y, t_y, T_y, 18, 12)
    assert su_y is not None and su_y[4] == Y_lo_y + 200 * T_y  # su_y[4] is Z_i = Y(r) + 200*T
    st_y = _new_crosscheck_state()
    stats_y = _process_crosscheck_box(15, 22, r_y, R_y, t_y, T_y, 18, 12, st_y, collect_diag=True)
    assert stats_y["subcells"] == stats_y["bnb_proved"] > 0
    assert st_y["tot_fp"][0] == st_y["tot0"][0] + st_y["delta_nr"][0] + st_y["mass_fpv"][0]
    assert st_y["tot_fp"][1] == st_y["tot0"][1] + st_y["delta_nr"][1] + st_y["mass_fpv"][1]
    return (
        f"homogeneity(5 pieces) + {len(bnb_suite)}/{len(bnb_suite)} B&B cases PASS "
        f"(K3b=U//8 int, K4={k4_tgt}, K0=0, Kneg_mcD={kneg_mcd_tgt}, ALL +1-ULP REJECTED) + "
        f"subcell-partition PASS ({part_checked[0]} C==U + {part_checked[1]} C>U x 4 j_sub) + "
        f"real-box E2E PASS (core@{box_core_id}: {box_core_st['bnb_proved']}sub/{box_core_st['r2a_proved']}pos, "
        f"shell@{box_shell_id}: {box_shell_st['bnb_proved']}sub/{box_shell_st['r2a_proved']}pos, "
        f"Y(r)>Y(R)@(15,22): {stats_y['bnb_proved']}sub/{stats_y['r2a_proved']}pos)"
    )


def run_crosscheck_controls(selected_group: str = "all") -> None:
    """
    Runs ALL 6 independent control groups ('all', default — NEVER skips any test) or a single
    named group ('2A', '2B-reflect', '2B-quads', '2B-odd', '2B-lens1D', '2C-bnb') for isolated
    profiling/verification. Prints timing & status per group immediately; any failure records all
    failing checks and raises AssertionError (non-zero exit, NEVER reports PASS on failure).
    """
    ALL_GROUPS = ("2A", "2B-reflect", "2B-quads", "2B-odd", "2B-lens1D", "2C-bnb")
    assert selected_group == "all" or selected_group in ALL_GROUPS, f"Unknown control group: {selected_group}"
    run_set = set(ALL_GROUPS) if selected_group == "all" else {selected_group}
    t0_ns = time.perf_counter_ns()
    print("=" * 78)
    if selected_group == "all":
        print("CROSS-CHECKER CONTROLS (ROUTES 2A, 2B, 2C — ALL 6 GROUPS, ZERO FLOATS)")
    else:
        print(f"CROSS-CHECKER CONTROLS [PARTIAL CONTROL GROUP: {selected_group}] (ZERO FLOATS)")
    print("=" * 78, flush=True)

    ctrl_failures = []
    group_fail_counts = {g: 0 for g in ALL_GROUPS}
    group_ms = {}

    def _record_fail(group: str, msg: str) -> None:
        entry = f"[{group}] {msg}"
        ctrl_failures.append(entry)
        group_fail_counts[group] += 1
        print(f"  [FAIL CTRL] {entry}", flush=True)

    def _run_group(group: str, desc: str, fn) -> object:
        if group not in run_set:
            return None
        t_g_ns = time.perf_counter_ns()
        print(f"  [START CTRL {group}] {desc}", flush=True)
        res = None
        try:
            res = fn()
        except AssertionError as exc:
            msg = str(exc)
            if not msg:
                tb_frames = traceback.extract_tb(exc.__traceback__)
                if tb_frames:
                    last = tb_frames[-1]
                    msg = f"AssertionError at {last.filename}:{last.lineno} ({last.line})"
                else:
                    msg = "AssertionError (no message)"
            _record_fail(group, msg)
        dt = (time.perf_counter_ns() - t_g_ns) // 1000000
        group_ms[group] = dt
        nf = group_fail_counts[group]
        if nf == 0:
            print(f"  [PASS CTRL {group}] ({dt} ms) {res}", flush=True)
        else:
            print(f"  [FAIL CTRL {group}] ({nf} failure(s), {dt} ms)", flush=True)
        return res

    ref_s3 = _run_group("2A", "acos_w_exact 13 regimes + S_3 spherical-triangle K_3D + neg-ctrls", _ctrl_2a)
    p_2a_s3, ref_02_lo, ref_02_hi = ref_s3 if isinstance(ref_s3, tuple) else (0, 0, 0)

    _run_group("2B-reflect", "13-pt ref, narrow-iv, pi/4, pi/2 past-half, 1-ULP refl, pi-nbhd, trig_pts", _ctrl_2b_reflect)
    _run_group("2B-quads", "exact _lens3_prob irrational/boundary + all 4 quadrants lower_only==full", _ctrl_2b_quads)
    _run_group("2B-odd", "all 6 odd-div-2 branches + preserved q2_gp1_even + odd 1D lens + OOB neg-ctrl", _ctrl_2b_odd)
    _run_group("2B-lens1D", "1D Gauss-Bonnet spherical-lens benchmarks (with per-panel timing)", lambda: _ctrl_2b_lens1d(p_2a_s3, ref_02_lo, ref_02_hi))
    _run_group("2C-bnb", "monotone interval B&B + B_q^2<=A_q*C_q (K3b & K4 + +1-ULP neg-ctrls)", _ctrl_2c_bnb)

    if ctrl_failures:
        print(f"  [CONTROL SUMMARY: FAILED ({len(ctrl_failures)} failure(s))] groups_ms={group_ms}", flush=True)
        for e_f in ctrl_failures:
            print(f"    - {e_f}", flush=True)
        raise AssertionError(
            f"Cross-checker controls FAILED ({len(ctrl_failures)} failure(s)): " + " | ".join(ctrl_failures)
        )
    tag_all = "ALL 6 GROUPS" if selected_group == "all" else f"GROUP {selected_group}"
    print(f"  [PASS CTRL SUMMARY ({tag_all})] total={(time.perf_counter_ns() - t0_ns) // 1000000} ms | groups_ms={group_ms}", flush=True)


def _new_crosscheck_state() -> dict:
    """Fresh mutable accumulator state shared by real-box E2E control and full crosscheck_grid."""
    return {
        "tot0": [0, 0],
        "tot_fp": [0, 0],
        "delta_nr": [0, 0],
        "mass_fpv": [0, 0],
        "mass_fpu": [0, 0],
        "step0_cells": 0,
        "step2_fp_cells": 0,
        "rescued_cells": 0,
        "dip_cells": 0,
        "bnb_total_subcells": 0,
        "bnb_proved_subcells": 0,
        "r2a_proved_cells": 0,
        "r2b_proved_rescued": 0,
        "max_r2a_slack": 0,
        "min_r2b_margin": None,
        "excluded_24_diag": [],
        "dip_diag": [],
    }


def _process_crosscheck_box(
    ri: int, ti: int, r_i: int, R_i: int, t_i: int, T_i: int, m: int, j: int, state: dict, collect_diag: bool = True
) -> dict:
    """
    Processes one (ri, ti) grid box through _fp_box_setup -> Step 0 -> Route 2C (all subcells)
    -> Route 2A (all positive cells) -> Route 2B (all dip & rescued cells).
    Shared verbatim by crosscheck_grid and the real-box end-to-end traversal control in _ctrl_2c_bnb.
    """
    setup = _fp_box_setup(r_i, R_i, t_i, T_i, m, j)
    if setup is None:
        return {"valid": False, "subcells": 0, "bnb_proved": 0, "pos_in_core": 0, "pos_in_shell": 0,
                "step0_cells": 0, "rescued_cells": 0, "r2a_proved": 0}
    a_i, c_i, x_i, X_i, Z_i, C_xl, B_xl, C_xh, B_xh, C_zh, B_zh, e_xh, e_zh, A_xh, A_zh, rates, subcells = setup
    r_vol = (R_i ** 3) - (r_i ** 3)
    rt_mass = r_vol * (T_i - t_i)
    assert rt_mass > 0 and B_xh >= B_xl and B_zh >= B_xl

    box_sub = 0
    box_bnb = 0
    box_pos = [0, 0]
    s0_before = state["step0_cells"]
    resc_before = state["rescued_cells"]
    r2a_before = state["r2a_proved_cells"]

    for idx, (l_i, h_i, is_core) in enumerate(subcells):
        if l_i >= h_i:
            continue
        box_sub += 1
        state["bnb_total_subcells"] += 1
        cell_id = (ri, ti, is_core, idx)

        q_i = 0
        if not is_core:
            k_i = min(h_i, max(0, ceil_div(200 * h_i - x_i, 2 * c_i), ceil_div(100 * h_i - x_i + a_i * r_i, a_i)))
            q_i = ceil_div((k_i ** 3) * 11, 16 * U2)

        ey_i = max(0, A_xh(l_i) - l_i)
        ez_i = max(0, A_zh(l_i) - l_i)
        u_g = (r_i * U) // (2 * h_i) - ceil_div(ey_i * (2 * l_i + ey_i) * U, 2 * l_i * r_i)
        v_g = U2 // (2 * h_i) - ceil_div(ez_i * (2 * l_i + ez_i), 2 * l_i)
        req_i = U + max(0, ceil_div(X_i - max((200 - 2 * c_i) * l_i, (100 - a_i) * l_i + a_i * r_i), 200))
        A_i = (r_i * r_i + U2 - req_i * req_i) // (2 * r_i)
        f_pub = _fp_angular_3d(A_i, u_g, v_g)

        u_ex = _compute_exact_cos_indep(l_i, h_i, r_i, X_i, e_xh, C_xh, B_xh)
        v_ex = _compute_exact_cos_indep(l_i, h_i, U, Z_i, e_zh, C_zh, B_zh)
        assert u_g <= u_ex <= U and v_g <= v_ex <= U

        # Route 2C: INDEPENDENTLY PROVE min_D f(D) >= u_ex/U and g(D) >= v_ex/U on EVERY subcell!
        assert verify_cos_min_bnb_int(l_i, h_i, r_i, X_i, e_xh, C_xh, B_xh, u_ex), f"Route 2C u failed at {cell_id}"
        assert verify_cos_min_bnb_int(l_i, h_i, U, Z_i, e_zh, C_zh, B_zh, v_ex), f"Route 2C v failed at {cell_id}"
        state["bnb_proved_subcells"] += 1
        box_bnb += 1

        f_new = _fp_angular_3d(A_i, u_ex, v_ex)
        f_s2 = f_pub if f_pub >= f_new else f_new

        if f_s2 == 0:
            continue

        # Route 2A: 128-bit W=10^16 spherical-triangle K_3D on EVERY positive cell!
        k2a_lo = k3d_triangle_w_bounds(A_i, u_ex, v_ex)
        assert k2a_lo >= f_s2, (
            f"Route 2A FAILED at {cell_id}: A={A_i} u_ex={u_ex} v_ex={v_ex} f_s2={f_s2} > k2a_lo={k2a_lo}"
        )
        state["r2a_proved_cells"] += 1
        b = int(not is_core)
        box_pos[b] += 1
        if k2a_lo - f_s2 > state["max_r2a_slack"]:
            state["max_r2a_slack"] = k2a_lo - f_s2

        w_i = max(pre * _expdown_pub(b_e - ceil_div(3 * S * q_i, hh)) // S for hh, pre, b_e in rates)
        assert w_i > 0
        dvol_i = (h_i ** 3) - (l_i ** 3)
        term0 = UNIT_3D * rt_mass * dvol_i * f_pub * w_i if f_pub > 0 else 0
        term2 = UNIT_3D * rt_mass * dvol_i * f_s2 * w_i
        if f_pub > 0:
            state["tot0"][b] += term0
            state["step0_cells"] += 1
            if f_new < f_pub:
                state["dip_cells"] += 1
                k2b_dip_lo, k2b_dip_hi = k3d_lens_1d_bounds(A_i, u_g, v_g, n_steps=32, max_panels=512)
                assert k2b_dip_lo <= k2b_dip_hi and f_pub <= k2b_dip_hi, (
                    f"Dip cell {cell_id} f_pub={f_pub} > k2b_dip_hi={k2b_dip_hi}"
                )
                if collect_diag:
                    state["dip_diag"].append((cell_id, A_i, u_g, u_ex, v_g, v_ex, f_pub, f_new, k2b_dip_lo, k2b_dip_hi))
            state["tot_fp"][b] += term2
            state["delta_nr"][b] += (term2 - term0)
            state["step2_fp_cells"] += 1
        else:
            # Rescued cell: cross-check with Route 2B (adaptive 1D Gauss-Bonnet lens integral on gamma)!
            state["rescued_cells"] += 1
            k2b_lo, k2b_hi = k3d_lens_1d_bounds(
                A_i, u_ex, v_ex, n_steps=32, max_panels=2048, stop_below_lo=f_s2
            )
            assert k2b_lo <= k2b_hi
            margin = k2b_lo - f_s2
            if state["min_r2b_margin"] is None or margin < state["min_r2b_margin"]:
                state["min_r2b_margin"] = margin
            if k2b_lo >= f_s2:
                state["r2b_proved_rescued"] += 1
                state["tot_fp"][b] += term2
                state["mass_fpv"][b] += term2
                state["step2_fp_cells"] += 1
            else:
                # Strictly excluded from conservative FP_ONLY (0 credit); refine panels for diagnostic bracket!
                k2b_lo2, k2b_hi2 = k3d_lens_1d_bounds(A_i, u_ex, v_ex, n_steps=64, max_panels=2048)
                state["mass_fpu"][b] += term2
                if collect_diag:
                    state["excluded_24_diag"].append((
                        cell_id, A_i, u_g, u_ex, v_g, v_ex, f_s2, k2a_lo, k2b_lo2, k2b_hi2, term2 * DEN17 // DEN_RAW
                    ))

    return {
        "valid": True,
        "subcells": box_sub,
        "bnb_proved": box_bnb,
        "pos_in_core": box_pos[0],
        "pos_in_shell": box_pos[1],
        "step0_cells": state["step0_cells"] - s0_before,
        "rescued_cells": state["rescued_cells"] - resc_before,
        "r2a_proved": state["r2a_proved_cells"] - r2a_before,
    }


def crosscheck_grid(n: int, m: int, j: int, ri_start: int = 1, ri_end: int = None, primary_json: str = "") -> dict:
    """
    Independent full-grid cross-verification using Routes 2A, 2B, and 2C:
      - Verifies EVERY subcell's (u_ex, v_ex) via Route 2C (monotone interval B&B + rational discriminant);
      - Verifies EVERY positive cell's f_step2 via Route 2A (128-bit W=10^16 spherical-triangle K_3D);
      - Cross-verifies EVERY rescued cell, EVERY step-dip cell, and EVERY excluded 24x18x12 cell via
        Route 2B (direct 1D Gauss-Bonnet spherical-lens integral on gamma);
      - Optionally reconciles bit-for-bit against a primary verifier JSON output file.
    """
    if ri_end is None:
        ri_end = n
    assert 1 <= ri_start < ri_end <= n
    ri_range = (ri_start, ri_end)
    t0_ns = time.perf_counter_ns()
    print("=" * 78)
    print(f"CROSS-CHECK GRID {n}x{m}x{j} ri=[{ri_start},{ri_end}) (ROUTES 2A + 2B + 2C)")
    print("=" * 78, flush=True)
    lens_calls_0 = _LENS_STATS["lens_calls"]
    lens_panels_0 = _LENS_STATS["lens_panels"]

    state = _new_crosscheck_state()

    for ri in range(ri_start, ri_end):
        r_i = ri * U // n
        R_i = (ri + 1) * U // n
        for ti in range(n):
            t_i = 2 * U * (ti * ti) // (n * n)
            T_i = 2 * U * ((ti + 1) * (ti + 1)) // (n * n)
            _process_crosscheck_box(ri, ti, r_i, R_i, t_i, T_i, m, j, state, collect_diag=True)

        if (ri - ri_start + 1) % 8 == 0 or ri == ri_end - 1:
            _el_ms = (time.perf_counter_ns() - t0_ns) // 1000000
            print(
                f"  [PROGRESS {n}x{m}x{j} ri={ri + 1}/{ri_end}] elapsed={_el_ms} ms | "
                f"2C={state['bnb_proved_subcells']}/{state['bnb_total_subcells']} 2A={state['r2a_proved_cells']} "
                f"2B_resc={state['r2b_proved_rescued']}/{state['rescued_cells']} dips={state['dip_cells']} "
                f"2B_calls={_LENS_STATS['lens_calls'] - lens_calls_0} "
                f"2B_panels={_LENS_STATS['lens_panels'] - lens_panels_0}",
                flush=True,
            )

    tot0 = state["tot0"]
    tot_fp = state["tot_fp"]
    delta_nr = state["delta_nr"]
    mass_fpv = state["mass_fpv"]
    mass_fpu = state["mass_fpu"]
    step0_cells = state["step0_cells"]
    step2_fp_cells = state["step2_fp_cells"]
    rescued_cells = state["rescued_cells"]
    dip_cells = state["dip_cells"]
    bnb_total_subcells = state["bnb_total_subcells"]
    bnb_proved_subcells = state["bnb_proved_subcells"]
    r2a_proved_cells = state["r2a_proved_cells"]
    r2b_proved_rescued = state["r2b_proved_rescued"]
    max_r2a_slack = state["max_r2a_slack"]
    min_r2b_margin = state["min_r2b_margin"]
    excluded_24_diag = state["excluded_24_diag"]
    s0_core = tot0[0] * DEN17 // DEN_RAW
    s0_shell = tot0[1] * DEN17 // DEN_RAW
    s0_inc = (tot0[0] + tot0[1]) * DEN17 // DEN_RAW
    fp_core = tot_fp[0] * DEN17 // DEN_RAW
    fp_shell = tot_fp[1] * DEN17 // DEN_RAW
    fp_inc = (tot_fp[0] + tot_fp[1]) * DEN17 // DEN_RAW
    assert bnb_proved_subcells == bnb_total_subcells and r2a_proved_cells == step0_cells + rescued_cells
    r2b_calls_slice = _LENS_STATS["lens_calls"] - lens_calls_0
    r2b_panels_slice = _LENS_STATS["lens_panels"] - lens_panels_0

    if (n, m, j) == (72, 44, 24) and ri_range == (1, n):
        assert step0_cells == PUB_GAIN3_72["cells"]
        assert s0_core == PUB_GAIN3_72["core_floor"] and s0_shell == PUB_GAIN3_72["shell_floor"] and s0_inc == PUB_GAIN3_72["increment_floor"]
        assert rescued_cells == r2b_proved_rescued, f"Not all 72x44x24 rescued cells verified by Route 2B: {r2b_proved_rescued}/{rescued_cells}"

    print(f"  [ROUTE 2C PASS] ALL {bnb_proved_subcells}/{bnb_total_subcells} subcells (both u_ex & v_ex) certified via monotone B&B + B_q^2<=A_q*C_q (ZERO kinks/sqrt)!", flush=True)
    print(f"  [ROUTE 2A PASS] ALL {r2a_proved_cells}/{r2a_proved_cells} positive cells (non-rescued + rescued) verified vs W=10^16 spherical-triangle K_3D!", flush=True)
    print(f"  [ROUTE 2B PASS] Rescued cells verified via direct 1D Gauss-Bonnet lens integral: {r2b_proved_rescued}/{rescued_cells} (min_margin={min_r2b_margin}) | dips={dip_cells} | calls={r2b_calls_slice} panels={r2b_panels_slice}", flush=True)
    if state["dip_diag"]:
        print(f"  [ROUTE 2B DIP-CELL DIAGNOSTIC ({len(state['dip_diag'])} cell(s))]")
        for rec in state["dip_diag"]:
            cid, A0, ug, ue, vg, ve, fpub, fnew, klo, khi = rec
            print(
                f"    DIP cell={cid} | A={A0} u:{ug}->{ue} v:{vg}->{ve} | f_pub={fpub} f_new={fnew} | "
                f"Route2B_1D_lens=[{klo}, {khi}] (f_pub <= hi: {fpub <= khi})"
            )
    if excluded_24_diag:
        print(f"  [ROUTE 2B DIAGNOSTIC ON EXCLUDED CELL(S) (0 CREDIT IN FP_ONLY)]")
        for rec in excluded_24_diag:
            cid, A0, ug, ue, vg, ve, fs2, k2a, klo, khi, m17 = rec
            print(
                f"    EXCLUDED cell={cid} | A={A0} u:{ug}->{ue} v:{vg}->{ve} | f_s2={fs2} | "
                f"Route2A_128bit_lo={k2a} | Route2B_1D_lens=[{klo}, {khi}] (N=2048) | excluded_mass@1e17={m17}"
            )

    if primary_json:
        with open(primary_json, "r", encoding="utf-8") as fh:
            pj = json.load(fh)
        print(f"  [RECONCILIATION TABLE {n}x{m}x{j} ri={ri_range} (PRIMARY vs CROSS-CHECKER)]", flush=True)
        print(
            f"    subcells      : primary={pj.get('subcells_checked')} | xcheck={bnb_total_subcells} (diff={bnb_total_subcells - pj.get('subcells_checked', 0):+d})\n"
            f"    Step0 cells   : primary={pj['step0_cells']} | xcheck={step0_cells} (diff={step0_cells - pj['step0_cells']:+d})\n"
            f"    Step0 core    : primary={pj['step0_core']} | xcheck={s0_core} (diff={s0_core - pj['step0_core']:+d})\n"
            f"    Step0 shell   : primary={pj['step0_shell']} | xcheck={s0_shell} (diff={s0_shell - pj['step0_shell']:+d})\n"
            f"    Step0 inc     : primary={pj['step0_inc']} | xcheck={s0_inc} (diff={s0_inc - pj['step0_inc']:+d})\n"
            f"    Step-dip cells: primary={pj['step_dip_cells']} | xcheck={dip_cells} (diff={dip_cells - pj['step_dip_cells']:+d})\n"
            f"    Rescued cells : primary={pj.get('step2_rescued')} | xcheck={rescued_cells} (r2b_proved={r2b_proved_rescued})\n"
            f"    Step2 FP cells: primary={pj['step2_fp_only_cells']} (full={pj['step2_full_cells']}) | xcheck={step2_fp_cells}\n"
            f"    Step2 FP core : primary={pj['step2_fp_only_core']} (full={pj['step2_full_core']}) | xcheck={fp_core}\n"
            f"    Step2 FP shell: primary={pj['step2_fp_only_shell']} (full={pj['step2_full_shell']}) | xcheck={fp_shell}\n"
            f"    Step2 FP inc  : primary={pj['step2_fp_only_inc']} (full={pj['step2_full_inc']}) | xcheck={fp_inc}",
            flush=True,
        )
        assert tuple(pj["grid"]) == (n, m, j) and tuple(pj["ri_range"]) == ri_range
        assert pj["step0_cells"] == step0_cells and pj["step0_core"] == s0_core and pj["step0_shell"] == s0_shell and pj["step0_inc"] == s0_inc, (
            f"Step0 mismatch on {n}x{m}x{j}: primary=({pj['step0_cells']},{pj['step0_core']},{pj['step0_shell']},{pj['step0_inc']}) "
            f"!= xcheck=({step0_cells},{s0_core},{s0_shell},{s0_inc})"
        )
        assert pj["step_dip_cells"] == dip_cells, f"Step-dip mismatch: primary={pj['step_dip_cells']} != xcheck={dip_cells}"
        if pj["fp_status_counts"]["FP_UNPROVED"] == 0:
            assert pj["step2_fp_only_cells"] == step2_fp_cells
            assert pj["step2_fp_only_core"] == fp_core and pj["step2_fp_only_shell"] == fp_shell and pj["step2_fp_only_inc"] == fp_inc
            print(f"  [BIT-FOR-BIT RECONCILIATION vs PRIMARY JSON PASS] exact zero diff on Step0, FP_ONLY (core/shell/inc), cells, and dips!")
        else:
            assert pj["step2_fp_only_cells"] <= step2_fp_cells <= pj["step2_full_cells"]
            assert pj["step2_fp_only_core"] <= fp_core <= pj["step2_full_core"]
            assert pj["step2_fp_only_shell"] <= fp_shell <= pj["step2_full_shell"]
            assert pj["step2_fp_only_inc"] <= fp_inc <= pj["step2_full_inc"]
            print(
                f"  [SANDWICH RECONCILIATION vs PRIMARY JSON PASS] Step0, dips & rescued count EXACT ZERO-DIFF; "
                f"Step2 FP within primary [FP_ONLY, full]: primary_FP_ONLY={pj['step2_fp_only_inc']} <= R2B={fp_inc} <= primary_full={pj['step2_full_inc']} "
                f"(excluded={len(excluded_24_diag)})"
            )

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1000000
    return {
        "grid": [n, m, j],
        "ri_range": list(ri_range),
        "raw_tot0": [int(tot0[0]), int(tot0[1])],
        "raw_tot_fp": [int(tot_fp[0]), int(tot_fp[1])],
        "raw_delta_nr": [int(delta_nr[0]), int(delta_nr[1])],
        "raw_mass_fpv": [int(mass_fpv[0]), int(mass_fpv[1])],
        "raw_mass_fpu": [int(mass_fpu[0]), int(mass_fpu[1])],
        "step0_cells": step0_cells, "step0_core": s0_core, "step0_shell": s0_shell, "step0_inc": s0_inc,
        "step2_fp_only_cells": step2_fp_cells, "step2_fp_only_core": fp_core, "step2_fp_only_shell": fp_shell, "step2_fp_only_inc": fp_inc,
        "rescued_cells": rescued_cells, "r2b_proved_rescued": r2b_proved_rescued,
        "r2a_proved_cells": r2a_proved_cells, "step_dip_cells": dip_cells,
        "bnb_proved_subcells": bnb_proved_subcells, "bnb_total_subcells": bnb_total_subcells,
        "r2b_calls": r2b_calls_slice, "r2b_panels": r2b_panels_slice,
        "min_r2b_margin": min_r2b_margin, "max_r2a_slack": max_r2a_slack,
        "excluded_diag": [list(x) for x in excluded_24_diag],
        "elapsed_ms": elapsed_ms,
    }


def combine_xcheck_slices(paths: list, primary_json: str = "", out_path: str = "") -> dict:
    """Verifiably combines non-overlapping [ri_start, ri_end) cross-check slice JSONs covering [1, n)."""
    recs = []
    for p in paths:
        with open(p, "r", encoding="utf-8") as fh:
            recs.append(json.load(fh))
    assert recs
    grid0 = tuple(recs[0]["grid"])
    assert all(tuple(r["grid"]) == grid0 for r in recs)
    n, m, j = grid0
    recs.sort(key=lambda r: (r["ri_range"][0], r["ri_range"][1]))

    cursor = 1
    tot0 = [0, 0]
    tot_fp = [0, 0]
    raw_delta_nr = [0, 0]
    raw_mass_fpv = [0, 0]
    raw_mass_fpu = [0, 0]
    step0_cells = step2_fp_cells = rescued_cells = dip_cells = 0
    bnb_proved = bnb_total = r2a_proved = r2b_proved = 0
    r2b_calls_tot = r2b_panels_tot = 0
    min_r2b_margin = None
    max_r2a_slack = 0
    slice_summary = []
    excluded_diag = []
    for r in recs:
        a, b = r["ri_range"]
        assert a == cursor and a < b <= n, f"Slice gap/overlap: expected start {cursor}, got [{a}, {b})"
        cursor = b
        tot0[0] += int(r["raw_tot0"][0])
        tot0[1] += int(r["raw_tot0"][1])
        tot_fp[0] += int(r["raw_tot_fp"][0])
        tot_fp[1] += int(r["raw_tot_fp"][1])
        if "raw_delta_nr" in r:
            raw_delta_nr[0] += int(r["raw_delta_nr"][0])
            raw_delta_nr[1] += int(r["raw_delta_nr"][1])
        if "raw_mass_fpv" in r:
            raw_mass_fpv[0] += int(r["raw_mass_fpv"][0])
            raw_mass_fpv[1] += int(r["raw_mass_fpv"][1])
        if "raw_mass_fpu" in r:
            raw_mass_fpu[0] += int(r["raw_mass_fpu"][0])
            raw_mass_fpu[1] += int(r["raw_mass_fpu"][1])
        step0_cells += int(r["step0_cells"])
        step2_fp_cells += int(r["step2_fp_only_cells"])
        rescued_cells += int(r["rescued_cells"])
        dip_cells += int(r["step_dip_cells"])
        bnb_proved += int(r["bnb_proved_subcells"])
        bnb_total += int(r["bnb_total_subcells"])
        r2a_proved += int(r["r2a_proved_cells"])
        r2b_proved += int(r["r2b_proved_rescued"])
        r2b_calls_tot += int(r.get("r2b_calls", 0))
        r2b_panels_tot += int(r.get("r2b_panels", 0))
        if r.get("min_r2b_margin") is not None:
            mm = int(r["min_r2b_margin"])
            min_r2b_margin = mm if min_r2b_margin is None or mm < min_r2b_margin else min_r2b_margin
        max_r2a_slack = max(max_r2a_slack, int(r.get("max_r2a_slack", 0)))
        slice_summary.append({
            "ri_range": [a, b], "step0_cells": int(r["step0_cells"]),
            "step2_fp_only_cells": int(r["step2_fp_only_cells"]), "step2_fp_only_inc": int(r["step2_fp_only_inc"]),
            "bnb_proved_subcells": int(r["bnb_proved_subcells"]), "bnb_total_subcells": int(r["bnb_total_subcells"]),
            "r2a_proved_cells": int(r["r2a_proved_cells"]), "rescued_cells": int(r["rescued_cells"]),
            "r2b_proved_rescued": int(r["r2b_proved_rescued"]), "step_dip_cells": int(r["step_dip_cells"]),
            "r2b_panels": int(r.get("r2b_panels", 0)), "elapsed_ms": int(r.get("elapsed_ms", 0)),
        })
        excluded_diag.extend(r.get("excluded_diag", []))
    assert cursor == n and bnb_proved == bnb_total and bnb_total > 0
    assert r2a_proved == step0_cells + rescued_cells
    if any("raw_delta_nr" in r for r in recs):
        assert tot_fp[0] == tot0[0] + raw_delta_nr[0] + raw_mass_fpv[0]
        assert tot_fp[1] == tot0[1] + raw_delta_nr[1] + raw_mass_fpv[1]

    s0_core = tot0[0] * DEN17 // DEN_RAW
    s0_shell = tot0[1] * DEN17 // DEN_RAW
    s0_inc = (tot0[0] + tot0[1]) * DEN17 // DEN_RAW
    fp_core = tot_fp[0] * DEN17 // DEN_RAW
    fp_shell = tot_fp[1] * DEN17 // DEN_RAW
    fp_inc = (tot_fp[0] + tot_fp[1]) * DEN17 // DEN_RAW

    if (n, m, j) == (72, 44, 24):
        assert step0_cells == PUB_GAIN3_72["cells"]
        assert s0_core == PUB_GAIN3_72["core_floor"] and s0_shell == PUB_GAIN3_72["shell_floor"] and s0_inc == PUB_GAIN3_72["increment_floor"]
        assert rescued_cells == r2b_proved

    if primary_json:
        with open(primary_json, "r", encoding="utf-8") as fh:
            pj = json.load(fh)
        print(f"  [COMBINE RECONCILIATION TABLE {n}x{m}x{j} (PRIMARY vs CROSS-CHECKER)]", flush=True)
        print(
            f"    subcells      : primary={pj.get('subcells_checked')} | xcheck={bnb_total} (diff={bnb_total - pj.get('subcells_checked', 0):+d})\n"
            f"    Step0 cells   : primary={pj['step0_cells']} | xcheck={step0_cells} (diff={step0_cells - pj['step0_cells']:+d})\n"
            f"    Step0 core    : primary={pj['step0_core']} | xcheck={s0_core} (diff={s0_core - pj['step0_core']:+d})\n"
            f"    Step0 shell   : primary={pj['step0_shell']} | xcheck={s0_shell} (diff={s0_shell - pj['step0_shell']:+d})\n"
            f"    Step0 inc     : primary={pj['step0_inc']} | xcheck={s0_inc} (diff={s0_inc - pj['step0_inc']:+d})\n"
            f"    Step-dip cells: primary={pj['step_dip_cells']} | xcheck={dip_cells} (diff={dip_cells - pj['step_dip_cells']:+d})\n"
            f"    Rescued cells : primary={pj.get('step2_rescued')} | xcheck={rescued_cells} (r2b_proved={r2b_proved})\n"
            f"    Step2 FP cells: primary={pj['step2_fp_only_cells']} (full={pj['step2_full_cells']}) | xcheck={step2_fp_cells}\n"
            f"    Step2 FP core : primary={pj['step2_fp_only_core']} (full={pj['step2_full_core']}) | xcheck={fp_core}\n"
            f"    Step2 FP shell: primary={pj['step2_fp_only_shell']} (full={pj['step2_full_shell']}) | xcheck={fp_shell}\n"
            f"    Step2 FP inc  : primary={pj['step2_fp_only_inc']} (full={pj['step2_full_inc']}) | xcheck={fp_inc}",
            flush=True,
        )
        assert tuple(pj["grid"]) == (n, m, j) and tuple(pj["ri_range"]) == (1, n)
        assert pj["step0_cells"] == step0_cells and pj["step0_core"] == s0_core and pj["step0_shell"] == s0_shell and pj["step0_inc"] == s0_inc, (
            f"Combine Step0 mismatch on {n}x{m}x{j}: primary=({pj['step0_cells']},{pj['step0_core']},{pj['step0_shell']},{pj['step0_inc']}) "
            f"!= xcheck=({step0_cells},{s0_core},{s0_shell},{s0_inc})"
        )
        assert pj["step_dip_cells"] == dip_cells, f"Combine Step-dip mismatch: primary={pj['step_dip_cells']} != xcheck={dip_cells}"
        if pj["fp_status_counts"]["FP_UNPROVED"] == 0:
            assert pj["step2_fp_only_cells"] == step2_fp_cells
            assert pj["step2_fp_only_core"] == fp_core and pj["step2_fp_only_shell"] == fp_shell and pj["step2_fp_only_inc"] == fp_inc
            print(f"  [COMBINE BIT-FOR-BIT RECONCILIATION vs PRIMARY JSON PASS] exact zero diff on {n}x{m}x{j}!")
        else:
            assert pj["step2_fp_only_cells"] <= step2_fp_cells <= pj["step2_full_cells"]
            assert pj["step2_fp_only_core"] <= fp_core <= pj["step2_full_core"]
            assert pj["step2_fp_only_shell"] <= fp_shell <= pj["step2_full_shell"]
            assert pj["step2_fp_only_inc"] <= fp_inc <= pj["step2_full_inc"]
            print(
                f"  [COMBINE SANDWICH RECONCILIATION PASS] {n}x{m}x{j}: "
                f"primary_FP_ONLY={pj['step2_fp_only_inc']} <= R2B={fp_inc} <= full={pj['step2_full_inc']} (excluded={len(excluded_diag)})"
            )

    print(
        f"  XCHECK COMBINE {n}x{m}x{j} ({len(recs)} slices): "
        f"Step0={step0_cells} ({s0_inc}/10^17) | FP_ONLY={step2_fp_cells} core={fp_core} shell={fp_shell} inc={fp_inc}/10^17 | "
        f"R2C_subcells={bnb_proved}/{bnb_total} | R2A={r2a_proved} | R2B_resc={r2b_proved}/{rescued_cells} "
        f"(min_margin={min_r2b_margin}) | dips={dip_cells} | panels={r2b_panels_tot}",
        flush=True,
    )
    out_rec = {
        "grid": [n, m, j], "ri_range": [1, n],
        "raw_tot0": tot0, "raw_tot_fp": tot_fp,
        "raw_delta_nr": raw_delta_nr, "raw_mass_fpv": raw_mass_fpv, "raw_mass_fpu": raw_mass_fpu,
        "step0_cells": step0_cells, "step0_core": s0_core, "step0_shell": s0_shell, "step0_inc": s0_inc,
        "step2_fp_only_cells": step2_fp_cells, "step2_fp_only_core": fp_core, "step2_fp_only_shell": fp_shell, "step2_fp_only_inc": fp_inc,
        "rescued_cells": rescued_cells, "r2b_proved_rescued": r2b_proved, "r2a_proved_cells": r2a_proved,
        "bnb_proved_subcells": bnb_proved, "bnb_total_subcells": bnb_total,
        "r2b_calls": r2b_calls_tot, "r2b_panels": r2b_panels_tot,
        "min_r2b_margin": min_r2b_margin, "max_r2a_slack": max_r2a_slack,
        "step_dip_cells": dip_cells, "excluded_diag": excluded_diag,
        "slices": slice_summary,
    }
    if out_path:
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(out_rec, fh, sort_keys=True)
    return out_rec


def main():
    parser = argparse.ArgumentParser(description="Independent second cross-verifier (Routes 2A + 2B + 2C, ZERO floats)")
    parser.add_argument("--controls-only", action="store_true", help="Run cross-checker controls and exit")
    parser.add_argument(
        "--control-group",
        type=str,
        default="all",
        help="Run all control groups (default 'all') or one independent group (2A, 2B-reflect, 2B-quads, 2B-odd, 2B-lens1D, 2C-bnb)",
    )
    parser.add_argument("--only", type=str, default="", help="Single grid e.g. 24,18,12 or 72,44,24")
    parser.add_argument("--ri-slice", nargs=2, type=int, metavar=("START", "END"), default=None)
    parser.add_argument("--primary-json", type=str, default="", help="Optional primary verifier JSON output to reconcile bit-for-bit")
    parser.add_argument("--combine", nargs="+", default=None, help="Combine non-overlapping cross-check slice JSONs")
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_args()

    t_all_ns = time.perf_counter_ns()
    if args.control_group != "all":
        assert args.controls_only or (not args.only and not args.combine), "--control-group is for isolated control-group runs only"
    run_crosscheck_controls(selected_group=args.control_group)
    if args.controls_only or args.control_group != "all":
        return

    if args.combine:
        combine_xcheck_slices(args.combine, primary_json=args.primary_json, out_path=args.out)
        return

    if args.only:
        parts = tuple(int(x) for x in args.only.split(","))
        assert len(parts) == 3 and all(x >= 2 for x in parts)
        grids = [parts]
    else:
        grids = [(24, 18, 12), (72, 44, 24)]

    if args.ri_slice is not None:
        assert len(grids) == 1 and args.out

    results = []
    for n, m, j in grids:
        ri_s, ri_e = (args.ri_slice[0], args.ri_slice[1]) if args.ri_slice is not None else (1, n)
        res = crosscheck_grid(n, m, j, ri_start=ri_s, ri_end=ri_e, primary_json=args.primary_json)
        if args.out:
            with open(args.out, "w", encoding="utf-8") as fh:
                json.dump(res, fh, sort_keys=True)
        results.append(res)

    print("=" * 78)
    print(f"INDEPENDENT CROSS-CHECKER PASS (ROUTES 2A+2B+2C, ZERO FLOATS, total={(time.perf_counter_ns() - t_all_ns) // 1000000} ms)")
    for res in results:
        print(
            f"  XCHECK {tuple(res['grid'])} ri={tuple(res['ri_range'])}: "
            f"Step0={res['step0_cells']} ({res['step0_inc']}/10^17) | "
            f"FP_ONLY={res['step2_fp_only_cells']} core={res['step2_fp_only_core']} shell={res['step2_fp_only_shell']} "
            f"inc={res['step2_fp_only_inc']}/10^17 | R2C={res['bnb_proved_subcells']}/{res['bnb_total_subcells']} "
            f"R2A={res['r2a_proved_cells']} R2B_resc={res['r2b_proved_rescued']}/{res['rescued_cells']} "
            f"2B_panels={res['r2b_panels']}",
            flush=True,
        )


if __name__ == "__main__":
    main()
