#!/usr/bin/env python3
"""
Primary Pure-Integer / Exact-Rational Verifier for the Step-2 Long-Edge Lower Bound (d=3).

Strict design guarantees:
  - Standalone Python 3.9+ standard library ONLY; ZERO floating-point arithmetic in any
    certified computation; ZERO external imports; ZERO execution of read-only public refs.
  - ZERO reliance on any high-precision acos_HP branch; uses ONLY the proved conservative
    degree-18 Taylor lookup table FP_TABLE (A_STEP = 10^-4 rad) plus exact zero-float
    pure-integer spherical-cap Riemann integration.
  - ZERO prefilled or experimental answers used as inputs; read-only public references
    (gain3.json, gain_arb.log) are used strictly for post-computation
    comparison after all assertions pass.
  - Scope: Step 2 ONLY (exact continuous piecewise-affine cosine lower bound + verbatim
    public fixed-point geometry, harmonic rates, M=2^16 expdown, and fp_angular_3d;
    same-cell, same-measure pointwise-max replacement of each cell's old contribution ONCE;
    G4 disabled; integer-only reporting at denominator 10^17).
  - Stage 1 (exact constants, piecewise-affine controls, acute/obtuse/boundary Q_2 & K_3D
    controls, real-grid witnesses, and all negative controls) gates Stage 2.
  - Stage 2 runs full 24x18x12 and 72x44x24 grids (with verifiable non-overlapping radial
    slicing via --ri-slice / --combine), strictly excludes any unproved rescued cell from
    the conservative FP_ONLY total, reports all step-dip cells, and runs a strictly
    non-credited diagnostic locating all 3-point (B-clamped envelope) difference cells.
"""

import argparse
from bisect import bisect_right
from fractions import Fraction
import json
import math
import time

# =============================================================================
# 1. Exact Fixed-Point Constants & Certified Rational Brackets (ZERO floats)
# =============================================================================

U = 10 ** 8
U2 = U * U
U3 = U2 * U
PL = 314159265      # Certified: PL / U < pi
PH = 314159266      # Certified: pi < PH / U
A_STEP = 10000      # FP_TABLE lookup step = 10^-4 rad
S = 10 ** 22        # expdown / prefix scale (distinct from U)
PSI3_9_PUB = 922784000  # Verbatim public 92278400 / 10^8 == 922784000 / 10^9

A_PCT = 75
C_PCT = 66
A_FRAC = Fraction(A_PCT, 100)   # 3/4 exact
C_FRAC = Fraction(C_PCT, 100)   # 33/50 exact
OMA_FRAC = 1 - A_FRAC           # 1/4 exact
OMC_FRAC = 1 - C_FRAC           # 17/50 exact

DEN17 = 10 ** 17
UNIT_3D = 0  # Initialized after icbrt definition
DEN_RAW = S * (U ** 9)

# Read-only external public reference targets (NEVER used in computation or proofs;
# used strictly for post-comparison reporting on full 72x44x24):
#   - gain3.json.txt: cells=52471, core=2116329999716, shell=9286582939989, inc=11402912939705
#   - gain_arb.log.txt: core=2.1164210491965180...e-5, shell=9.2867923059969420...e-5, inc=11403213355193
def _parse_arb_decimal_bracket(mid_str: str, rad_str: str) -> tuple:
    """
    Pure-string exact rational (lo_f, hi_f) parser for Arb interval "[mid +/- rad]"
    (ZERO floats, ZERO hand-copied multi-digit integers).
    """
    def _dec_to_frac(s: str) -> Fraction:
        s = s.strip()
        if "e" in s or "E" in s:
            mant, exp_s = s.lower().split("e")
            exp = int(exp_s)
        else:
            mant, exp = s, 0
        sign = -1 if mant.startswith("-") else 1
        mant = mant.lstrip("+-")
        if "." in mant:
            ip, fp = mant.split(".")
            digits = ip + fp
            exp -= len(fp)
        else:
            digits = mant
        assert digits.isdigit()
        val = Fraction(int(digits), 1)
        if exp >= 0:
            val *= (10 ** exp)
        else:
            val /= (10 ** (-exp))
        return sign * val

    mid_f = _dec_to_frac(mid_str)
    rad_f = _dec_to_frac(rad_str)
    assert rad_f > 0
    return mid_f - rad_f, mid_f + rad_f


PUB_GAIN3_72 = {
    "cells": 52471,
    "core_floor": 2116329999716,
    "shell_floor": 9286582939989,
    "increment_floor": 11402912939705,
}
# Exact rational intervals parsed verbatim from read-only public gain_arb.log.txt (d=3, 72x44x24):
PUB_ARB_72_CORE_LO_F, PUB_ARB_72_CORE_HI_F = _parse_arb_decimal_bracket(
    "2.11642104919651800336460302779239e-5", "2.32e-38"
)
PUB_ARB_72_SHELL_LO_F, PUB_ARB_72_SHELL_HI_F = _parse_arb_decimal_bracket(
    "9.28679230599694207493150901731381e-5", "6.48e-38"
)
PUB_ARB_72_INC_LO_F = PUB_ARB_72_CORE_LO_F + PUB_ARB_72_SHELL_LO_F
PUB_ARB_72_INC_HI_F = PUB_ARB_72_CORE_HI_F + PUB_ARB_72_SHELL_HI_F
PUB_ARB_72_INC = 11403213355193
assert (PUB_ARB_72_INC_LO_F.numerator * DEN17) // PUB_ARB_72_INC_LO_F.denominator == PUB_ARB_72_INC
assert (PUB_ARB_72_INC_HI_F.numerator * DEN17) // PUB_ARB_72_INC_HI_F.denominator == PUB_ARB_72_INC


def ceil_div(a: int, b: int) -> int:
    """Exact integer ceil(a / b) for any integer a and positive integer b."""
    assert b > 0
    return -((-a) // b)


def icbrt(n: int) -> int:
    """Exact pure-integer floor cube root: x**3 <= n < (x + 1)**3."""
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


def certify_constants_exact() -> tuple:
    """
    Pure exact-rational certification of pi and psi(3) = 3/2 - gamma via TWO independent
    series each, returning (pi_lo, pi_hi, psi3_lo, psi3_hi) as exact Fractions.
      - pi Method A: Machin 14 even pairs: 16*atan(1/5) - 4*atan(1/239), plus positive geometric tail.
      - pi Method B: Hutton 25 odd pairs:  8*atan(1/3) + 4*atan(1/7),   plus positive geometric tail.
      - psi(3) Method A: Euler-Maclaurin N=1024 + ln(2) = 2*atanh(1/3).
      - psi(3) Method B: Euler-Maclaurin N=2048 + ln(2) = 4*atanh(1/7) + 2*atanh(1/17).
    """
    def _atan_inv_bracket(k: int, pairs: int) -> tuple:
        s = Fraction(0)
        for j in range(pairs):
            s += Fraction(1, (4 * j + 1) * (k ** (4 * j + 1)))
            s -= Fraction(1, (4 * j + 3) * (k ** (4 * j + 3)))
        lo = s
        tail = Fraction(1, (4 * pairs + 1) * (k ** (4 * pairs + 1)))
        hi = lo + tail
        assert lo < hi
        return lo, hi

    # pi Method A (Machin)
    a5_lo, a5_hi = _atan_inv_bracket(5, 14)
    a239_lo, a239_hi = _atan_inv_bracket(239, 14)
    pi_lo_a = 16 * a5_lo - 4 * a239_hi
    pi_hi_a = 16 * a5_hi - 4 * a239_lo
    assert Fraction(PL, U) < pi_lo_a < pi_hi_a < Fraction(PH, U)

    # pi Method B (Hutton)
    a3_lo, a3_hi = _atan_inv_bracket(3, 25)
    a7_lo, a7_hi = _atan_inv_bracket(7, 25)
    pi_lo_b = 8 * a3_lo + 4 * a7_lo
    pi_hi_b = 8 * a3_hi + 4 * a7_hi
    assert Fraction(PL, U) < pi_lo_b < pi_hi_b < Fraction(PH, U)

    pi_lo = max(pi_lo_a, pi_lo_b)
    pi_hi = min(pi_hi_a, pi_hi_b)
    assert pi_lo < pi_hi and pi_hi - pi_lo < Fraction(1, 10 ** 24)

    # Negative controls on pi bracket: wrong-sign Machin and inverted parity MUST fail PL < pi < PH
    pi_bad_sign = 16 * a5_lo + 4 * a239_lo
    assert not (Fraction(PL, U) < pi_bad_sign < Fraction(PH, U)), "Wrong-sign pi neg-ctrl not rejected"
    pi_bad_pl = Fraction(PL + 1, U)
    assert not (pi_bad_pl < pi_lo), "PL+1 neg-ctrl not rejected"

    # ln(2) Method A: 2*atanh(1/3)
    ln2_lo_a = sum(Fraction(2, (2 * j + 1) * (3 ** (2 * j + 1))) for j in range(42))
    ln2_hi_a = ln2_lo_a + Fraction(9, 8) * Fraction(2, 85 * (3 ** 85))
    assert ln2_lo_a < ln2_hi_a

    # ln(2) Method B: exact identity (4/3)^2 * (9/8) = 2, where
    #   (1 + 1/7)/(1 - 1/7) = 4/3  and  (1 + 1/17)/(1 - 1/17) = 9/8,
    # so ln(2) = 4*atanh(1/7) + 2*atanh(1/17).
    def _atanh_inv_bracket(k: int, terms: int) -> tuple:
        s = sum(Fraction(1, (2 * j + 1) * (k ** (2 * j + 1))) for j in range(terms))
        # Tail bound: sum_{j>=terms} 1/((2j+1)*k^(2j+1)) < (1/(1 - 1/k^2)) * 1/((2*terms+1)*k^(2*terms+1))
        tail = Fraction(k * k, (k * k - 1) * (2 * terms + 1) * (k ** (2 * terms + 1)))
        return s, s + tail

    at7_lo, at7_hi = _atanh_inv_bracket(7, 22)
    at17_lo, at17_hi = _atanh_inv_bracket(17, 14)
    ln2_lo_b = 4 * at7_lo + 2 * at17_lo
    ln2_hi_b = 4 * at7_hi + 2 * at17_hi
    assert max(ln2_lo_a, ln2_lo_b) < min(ln2_hi_a, ln2_hi_b), "Independent ln(2) series disagree"
    ln2_lo = max(ln2_lo_a, ln2_lo_b)
    ln2_hi = min(ln2_hi_a, ln2_hi_b)
    assert ln2_hi - ln2_lo < Fraction(1, 10 ** 24)

    def _gamma_em_bracket(n_em: int, k_ln2: int, l2_lo: Fraction, l2_hi: Fraction) -> tuple:
        assert (1 << k_ln2) == n_em
        h_n = sum(Fraction(1, i) for i in range(1, n_em + 1))
        ln_n_lo = k_ln2 * l2_lo
        ln_n_hi = k_ln2 * l2_hi
        # Exact Bernoulli-polynomial integral identity:
        #   gamma = H_N - ln(N) - 1/(2N) - I_1(N),
        #   I_1(N) = int_N^inf B_1({x})/x^2 dx = -1/(12N^2) + 1/(120N^4) + I_3(N),
        #   I_3(N) = int_N^inf B_5({x})/x^6 dx = -1/(252N^6) + I_4(N),
        # where B_5(t) > 0 on (0,1/2) => I_3(N) < 0, and B_7(t) < 0 on (0,1/2) => I_4(N) > 0,
        # hence -1/(252*N^6) < I_3(N) < 0 unconditionally for all N >= 1.
        common = h_n - Fraction(1, 2 * n_em) + Fraction(1, 12 * n_em * n_em) - Fraction(1, 120 * (n_em ** 4))
        g_lo = common - ln_n_hi
        g_hi = common - ln_n_lo + Fraction(1, 252 * (n_em ** 6))
        assert g_lo < g_hi
        return Fraction(3, 2) - g_hi, Fraction(3, 2) - g_lo

    psi3_lo_a, psi3_hi_a = _gamma_em_bracket(1024, 10, ln2_lo_a, ln2_hi_a)
    psi3_lo_b, psi3_hi_b = _gamma_em_bracket(2048, 11, ln2_lo_b, ln2_hi_b)
    assert Fraction(PSI3_9_PUB, 10 ** 9) < Fraction(922784335, 10 ** 9) < psi3_lo_a < psi3_hi_a < Fraction(922784336, 10 ** 9)
    assert Fraction(PSI3_9_PUB, 10 ** 9) < Fraction(922784335, 10 ** 9) < psi3_lo_b < psi3_hi_b < Fraction(922784336, 10 ** 9)
    assert max(psi3_lo_a, psi3_lo_b) < min(psi3_hi_a, psi3_hi_b)

    psi3_lo = max(psi3_lo_a, psi3_lo_b)
    psi3_hi = min(psi3_hi_a, psi3_hi_b)
    assert psi3_lo < psi3_hi and psi3_hi - psi3_lo < Fraction(1, 10 ** 20)
    # Negative control: old bogus upper bound (PSI3_9_PUB + 1)/10^9 lies strictly BELOW true psi(3)
    assert Fraction(PSI3_9_PUB + 1, 10 ** 9) < psi3_lo, "Bogus PSI3_9_PUB+1e-9 neg-ctrl failed"
    return pi_lo, pi_hi, psi3_lo, psi3_hi


PI_LO_F, PI_HI_F, PSI3_LO_F, PSI3_HI_F = certify_constants_exact()


def build_fp_table() -> tuple:
    """
    Verbatim pure-integer degree-18 Taylor upper bound for -U * cos(a / U) on [0, PL], step A_STEP.
    Soundness proof:
      For x = a / U in [0, PL / U], cos(x) = T_18(x) - R_20(x) where T_18(x) <= cos(x) and
      0 < R_20(x) < x^20 / 20! <= (PL/U)^20 / 20! < 1/U (checked below by PL^20 < 20! * U^19).
      Therefore -U*cos(x) <= -U*T_18(x), so FP_TABLE[i] = -floor(U*T_18(x_i)) satisfies
      -U*cos(x_i) <= FP_TABLE[i] < -U*cos(x_i) + 2.
    """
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
    assert out == sorted(out), "FP_TABLE not monotone"
    assert (PL ** 20) < math.factorial(20) * (U ** 19), "Degree-18 Taylor remainder bound failed"
    return tuple(out)


FP_TABLE = build_fp_table()


def fp_acoslo(c: int) -> int:
    """Lower bound on U * arccos(c / U) via monotone table lookup (step A_STEP = 10^4)."""
    if c >= U:
        return 0
    idx = bisect_right(FP_TABLE, -c) - 1
    if idx < 0:
        raise ValueError(f"acoslo input out of range: c={c}")
    return idx * A_STEP


def fp_acos_hi(c: int) -> int:
    """Strict upper bound on U * arccos(c / U) via table lookup (using proved PL^20 < 20! * U^19)."""
    if c <= -U:
        return PH
    if c >= U:
        return 0
    idx = bisect_right(FP_TABLE, -c) - 1
    if idx < 0:
        raise ValueError(f"acos_hi input out of range: c={c}")
    return min(PH, (idx + 1) * A_STEP + 2)


def fp_overlap_3d(x: int, z: int, s: int) -> int:
    """Downward-rounded normalized 3D two-ball overlap at scale U."""
    if s >= x + z:
        return 0
    if s <= abs(x - z):
        mn = x if x < z else z
        return (mn ** 3) // U2
    return ((x + z - s) ** 2) * (s * s + 2 * s * (x + z) - 3 * ((x - z) ** 2)) // (16 * s * U2)


def fp_angular3(A: int, C: int, D: int) -> int:
    """
    Verbatim pure-integer reproduction of angular3(A, C, D):
    Returns 4 * U^2 times a conservative lower bound for K_3D(A/U, -C/U, -D/U).
    """
    base = max(0, A - D) * (U - C)
    if C >= U or D >= U or D <= -U:
        return base
    q = A * D
    r2 = (U2 - A * A) * (U2 - D * D)
    p = C * U - q
    if p * p >= r2:
        return base
    root = math.isqrt(r2)

    def lower(n: int, m: int) -> int:
        return n // ((root + (1 if n >= 0 else 0)) * m)

    if C * U + q >= 0:
        theta = PH - fp_acoslo(-lower(U * p, 1))
    else:
        theta = fp_acoslo(-lower(-U * p, 1))
    phi = PH - fp_acoslo(-lower((U2 - q) * p - r2, U - C))
    psi = fp_acoslo(-lower(-(U2 + q) * p - r2, U + C))
    z = math.isqrt(r2 - p * p)
    v = 2 * z * U - 2 * (C * U + q) * theta - (U - C) * abs(A - D) * phi + (U + C) * abs(A + D) * psi
    return base + max(0, v // (2 * PH))


def fp_angular_3d(A: int, u: int, v: int) -> int:
    """Verbatim pure-integer reproduction of public 3D angular lower bound at scale U."""
    A, u, v = sorted(max(-U, min(U, i)) for i in (A, u, v))
    if A <= -U:
        return 0
    bound = (U + A) * max(0, u + v) // (4 * U)
    C, D = -u, -v
    if C * U - A * D <= 0 and (C * U - A * D) ** 2 >= (U2 - A * A) * (U2 - D * D):
        return max(bound, ((U - D) * (U + A) - (U + C) * min(U - D, U + A)) // (4 * U))
    return max(bound, fp_angular3(A, C, D) // (4 * U))


def expdown_pub(e_num: int) -> int:
    """Verbatim public 16-squaring lower bound [S + floor(e / 2^16)]_+^{2^16} // S <= S * exp(e/S)."""
    v = S + (e_num // 65536)
    if v <= 0:
        return 0
    for _ in range(16):
        v = (v * v) // S
    return v


def fp_parameters(d: int, r: int, R: int, t: int, T: int) -> tuple:
    """Verbatim pure-integer reproduction of gain.py parameters(3, r, R, t, T)."""
    a, c = (85, 75) if d == 2 else (75, 66)

    def val(rr: int, tt: int) -> tuple:
        Y = min(2 * c * U, (100 + a) * U - a * rr)
        mx = 100 * rr + max(0, 200 * tt - (200 * U - 100 * rr - Y))
        mz = Y + 200 * tt
        return mx, mz

    def radii(v: int, h: int, upper: bool) -> tuple:
        div = ceil_div if upper else int.__floordiv__
        e = v - a * h
        C = max(U, div(v, 100))
        B = max(C, min(div(v, 200 - 2 * c), div(e, 100 - a)))

        def A_fn(k: int) -> int:
            return min(B, max(C, div(min(v + 2 * c * k, 2 * e + 2 * a * k), 200)))

        return C, B, A_fn

    xlo = val(r, t)[0]
    xhi = val(R, T)[0]
    zlo = val(R, t)[1]
    zhi = val(r, T)[1]
    return a, c, xlo, xhi, radii(xlo, r, False), radii(xhi, R, True), radii(zlo, U, False), radii(zhi, U, True)


def fp_radius_cells(B: int, C: int, n: int) -> list:
    """Verbatim pure-integer reproduction of gain.py radius_cells(B, C, n)."""
    out = []
    if C > U:
        m = max(1, n // 4)
        for i in range(m):
            out.append((U + (C - U) * i // m, U + (C - U) * (i + 1) // m, True))
    for i in range(n):
        out.append((C + (B - C) * i // n, C + (B - C) * (i + 1) // n, False))
    return out


def fp_shells(R: int, c: int, XL: tuple, XH: tuple, ZL: tuple, ZH: tuple, m: int) -> list:
    """Verbatim pure-integer reproduction of gain.py shells(R, c, XL, XH, ZL, ZH, m) for d=3."""
    assert 0 < c < 100
    b = ZH[1]
    k0 = 50 * U // c
    ret = []
    for i in range(m + 1):
        k = k0 + (b - k0) * i * (i + 2 * m) // (3 * m * m)
        x, z = XH[2](k), ZH[2](k)
        h = ceil_div(2 * (x ** 3) + (z ** 3), U2) - fp_overlap_3d(x, x, R) - fp_overlap_3d(x, z, U)
        lo, lz = XL[2](k), ZL[2](k)
        rot = ceil_div(R * U, 6 * lo) + ceil_div(U2, 6 * math.isqrt(lo * lz))
        lin = 3 * k * U // (16 * z)
        w = ((k ** 3) * ((U // 2) - rot + lin)) // U3
        assert w >= 0 and h > 0
        ret.append((h, w))
    for j in range(m - 1, -1, -1):
        ret[j] = (min(ret[j][0], ret[j + 1][0]), ret[j][1])
    return ret


def fp_shape(H: list) -> list:
    """
    Verbatim pure-integer reproduction of gain.py shape(H, L) for d=3.
    Explicit dimensional alignment: PSI3_9_PUB = 922784000 has denominator 10^9, so
    psi3_u8 = PSI3_9_PUB // 10 == 92278400 at scale U = 10^8, matching gain.py.txt:48 verbatim.
    """
    ell_set = (9, 13, 19, 28)
    h0 = H[0][0]
    L = [(h0 * ell) // 10 for ell in ell_set]
    root = icbrt
    out = []
    psi3_u8 = PSI3_9_PUB // 10
    assert psi3_u8 == 92278400
    for h in L:
        F = H[0][0] * U
        f = 0
        for i in range(len(H) - 2, -1, -1):
            v, w = H[i]
            f = max(f, ceil_div(U * (h ** 4), (h + w) ** 4))
            F += f * (H[i + 1][0] - v)
        prefix = 2 * root((S ** 3) * (U ** 10) // (h ** 10))
        expo = ((psi3_u8 * h + 9 * (h * U - F)) * S) // (3 * U * h)
        assert expo == ((92278400 * h + 9 * (h * U - F)) * S) // (3 * U * h)
        out.append((h, prefix, expo))
    return out


def fp_moment(rates: list, q: int) -> int:
    """Verbatim pure-integer reproduction of gain.py moment(rates, q)."""
    return max(pre * expdown_pub(b - ceil_div(3 * S * q, h)) // S for h, pre, b in rates)


# =============================================================================
# 2. Zero-Float Spherical Cap Overlap Q_2 & Riemann K_3D Bounds (FP_TABLE ONLY)
# =============================================================================

def _cos_u_bounds_pair_int(num_u: int, s1: int, s2: int, lower_only: bool = False) -> tuple:
    """
    Certified pure-integer interval (lo_c, hi_c) subset [-U, U] for U * (num_u / sqrt(s1 * s2)).
    Uses exact floor/ceil division with strict two-sided clamping to [-U, U].
    """
    assert s1 > 0 and s2 > 0
    prod = s1 * s2
    r_lo = math.isqrt(prod)
    r_hi = r_lo if r_lo * r_lo == prod else r_lo + 1
    n_scaled = U * num_u
    if n_scaled >= 0:
        lo = n_scaled // r_hi
        hi = lo if lower_only else ceil_div(n_scaled, r_lo)
    else:
        lo = n_scaled // r_lo
        hi = lo if lower_only else ceil_div(n_scaled, r_hi)
    lo_c = -U if lo < -U else (U if lo > U else lo)
    hi_c = lo_c if lower_only else (-U if hi < -U else (U if hi > U else hi))
    assert lo_c <= hi_c
    return lo_c, hi_c


def _ov_acute_bounds_int(ua: int, ta: int, za: int, lower_only: bool = False) -> tuple:
    """
    Pure-integer certified interval (ov_lo, ov_hi) for U * CapOverlap_acute(acos(ua/U), acos(ta/U); acos(za/U)),
    where 0 <= ua <= U, 0 <= ta <= U, -U <= za <= U, using ONLY FP_TABLE (A_STEP = 10^4).
    Exact spherical sector inclusion-exclusion:
      ov_acute = (pi - gamma - (ua/U)*beta1 - (ta/U)*beta2) / (2*pi),
    where all three angles enter with a MINUS sign and ua, ta >= 0, so:
      num_lo uses (g_hi, b1_hi, b2_hi), num_hi uses (g_lo, b1_lo, b2_lo).
    """
    if ua >= U or ta >= U or za <= -U:
        return 0, 0
    if za >= U:
        lo_v = min((U - ua) // 2, (U - ta) // 2)
        hi_v = lo_v if lower_only else min(ceil_div(U - ua, 2), ceil_div(U - ta, 2))
        return lo_v, hi_v
    su2, st2, sz2 = U2 - ua * ua, U2 - ta * ta, U2 - za * za
    cg_lo, cg_hi = _cos_u_bounds_pair_int(U * za - ua * ta, su2, st2, lower_only=lower_only)
    if cg_hi <= -U:
        return 0, 0
    cb1_lo, cb1_hi = _cos_u_bounds_pair_int(U * ta - ua * za, su2, sz2, lower_only=lower_only)
    cb2_lo, cb2_hi = _cos_u_bounds_pair_int(U * ua - ta * za, st2, sz2, lower_only=lower_only)

    g_lo, g_hi = fp_acoslo(cg_hi), fp_acos_hi(cg_lo)
    b1_lo, b1_hi = fp_acoslo(cb1_hi), fp_acos_hi(cb1_lo)
    b2_lo, b2_hi = fp_acoslo(cb2_hi), fp_acos_hi(cb2_lo)

    num_lo = PL - g_hi - ceil_div(ua * b1_hi + ta * b2_hi, U)
    ov_lo = (num_lo * U) // (2 * PH) if num_lo > 0 else 0
    if lower_only:
        return ov_lo, ov_lo
    num_hi = PH - g_lo - ((ua * b1_lo + ta * b2_lo) // U)
    ov_hi = ceil_div(num_hi * U, 2 * PL) if num_hi > 0 else 0
    return ov_lo, ov_hi


def q2_bounds_int(z: int, u: int, t: int, lower_only: bool = False, _opp_hits: list = None) -> tuple:
    """
    100% ZERO-FLOAT pure-integer certified interval (q2_lo, q2_hi) for U * Q_2(z/U; u/U, t/U),
    where Q_2(z; u, t) = P(c.a <= u, c.b <= t | a.b = z) for u, t, z in [-U, U].
    Uses exact 0-ULP algebraic containment (with odd half-grid ceil) and exact 4-regime
    positive-part-free reduction to strictly acute caps.
    """
    assert -U <= z <= U and -U <= u <= U and -U <= t <= U
    diff_zu = U * z - u * t
    if t <= u and diff_zu >= 0 and diff_zu * diff_zu >= (U2 - u * u) * (U2 - t * t):
        lo_v = (U + t) // 2
        return lo_v, (lo_v if lower_only else ceil_div(U + t, 2))
    if u <= t and diff_zu >= 0 and diff_zu * diff_zu >= (U2 - u * u) * (U2 - t * t):
        lo_v = (U + u) // 2
        return lo_v, (lo_v if lower_only else ceil_div(U + u, 2))
    # Exact 0-ULP algebraic disjointness / obtuse-covering:
    #   diff_zu <= 0 and diff_zu^2 >= (U^2 - u^2)(U^2 - t^2)
    #   <=> (alpha+beta <= pi and gamma >= alpha+beta, disjoint) or (alpha+beta > pi and gamma >= 2*pi-alpha-beta, covering)
    #   => Q_2(z; u, t) == max(0, u + t) / 2 identically (including exact external tangency!).
    if diff_zu <= 0 and diff_zu * diff_zu >= (U2 - u * u) * (U2 - t * t):
        s_ut = u + t
        if s_ut <= 0:
            return 0, 0
        lo_v = s_ut // 2
        return lo_v, (lo_v if lower_only else ceil_div(s_ut, 2))

    if u >= 0 and t >= 0:
        ov_lo, ov_hi = _ov_acute_bounds_int(u, t, z, lower_only=lower_only)
        base = (u + t) // 2
        lo = base + ov_lo
        hi = lo if lower_only else ceil_div(u + t, 2) + ov_hi
    elif u < 0 and t >= 0:
        if _opp_hits is not None:
            _opp_hits[0] += 1
        # Subtracts acute overlap: Q_2(z; u, t) = (1 + u)/2 - ov_acute(-u, t; -z),
        # so the lower bound MUST subtract the true upper bound ov_hi (lower_only=False).
        ov_lo, ov_hi = _ov_acute_bounds_int(-u, t, -z, lower_only=False)
        base_lo = (U + u) // 2
        lo = max(0, base_lo - ov_hi)
        hi = lo if lower_only else max(0, ceil_div(U + u, 2) - ov_lo)
    elif u >= 0 and t < 0:
        if _opp_hits is not None:
            _opp_hits[0] += 1
        # Subtracts acute overlap: Q_2(z; u, t) = (1 + t)/2 - ov_acute(u, -t; -z),
        # so the lower bound MUST subtract the true upper bound ov_hi (lower_only=False).
        ov_lo, ov_hi = _ov_acute_bounds_int(u, -t, -z, lower_only=False)
        base_lo = (U + t) // 2
        lo = max(0, base_lo - ov_hi)
        hi = lo if lower_only else max(0, ceil_div(U + t, 2) - ov_lo)
    else:
        lo, hi = _ov_acute_bounds_int(-u, -t, z, lower_only=lower_only)

    if lower_only:
        c_lo = 0 if lo < 0 else (U if lo > U else lo)
        return c_lo, c_lo
    return (0 if lo < 0 else (U if lo > U else lo)), (0 if hi < 0 else (U if hi > U else hi))


def q2_lower_bound_int(z: int, u: int, t: int, _opp_hits: list = None) -> int:
    return q2_bounds_int(z, u, t, lower_only=True, _opp_hits=_opp_hits)[0]


def _k3d_disjoint_split_params(s: int, t: int, u: int) -> tuple:
    """Conservative cutoffs (z_lo_int, z_hi_int, z_cut_hi) in [-U, s] for sorted s <= t <= u."""
    if t + u >= 0:
        st2 = U2 - t * t
        su2 = U2 - u * u
        if st2 > 0 and su2 > 0:
            dt = math.isqrt(st2)
            du = math.isqrt(su2)
            prod_hi = (dt + 1) * (du + 1)
            prod_lo = dt * du
            z_cut_lo = (t * u) // U - ceil_div(prod_hi, U) - 2
            z_cut_hi = ceil_div(t * u, U) - (prod_lo // U) + 2
            z_lo_int = -U if z_cut_lo < -U else (s if z_cut_lo > s else z_cut_lo)
            z_hi_int = -U if z_cut_hi < -U else (s if z_cut_hi > s else z_cut_hi)
            return z_lo_int, z_hi_int, z_cut_hi
    return -U, -U, -U


def independent_k3d_lower_bound_int(A_i: int, u_i: int, v_i: int, n_steps: int = 256, _opp_hits: list = None) -> int:
    """
    100% ZERO-FLOAT pure-integer certified LOWER bound for U * K_3D(A_i/U, u_i/U, v_i/U),
    using ONLY the proved conservative FP_TABLE route (hp completely absent).
    """
    s, t, u = sorted(max(-U, min(U, x)) for x in (A_i, u_i, v_i))
    if s <= -U:
        return 0
    if u >= U:
        return ((U + s) * (U + t)) // (4 * U)
    if t >= U:
        return ((U + s) * (U + u)) // (4 * U)

    z_lo_int, _, _ = _k3d_disjoint_split_params(s, t, u)
    disjoint_part = ((z_lo_int + U) * ((t + u) // 2)) // (2 * U) if (t + u) > 0 and z_lo_int > -U else 0
    span = s - z_lo_int
    if span <= 0:
        return disjoint_part
    q2_sum = 0
    for k in range(n_steps):
        z = z_lo_int + (k * span) // n_steps
        q2_sum += q2_lower_bound_int(z, t, u, _opp_hits=_opp_hits)
    return disjoint_part + (span * q2_sum) // (2 * n_steps * U)


def independent_k3d_upper_bound_int(A_i: int, u_i: int, v_i: int, n_steps: int = 256) -> int:
    """
    Self-check ONLY (Stage 1): 100% ZERO-FLOAT pure-integer certified UPPER bound for
    U * K_3D(A_i/U, u_i/U, v_i/U) using ONLY FP_TABLE, restricted to sorted t >= 0
    (where the disjoint-tail upper bound ceil((t+u)/2) + ov_hi_c is exact/conservative).
    """
    s, t, u = sorted(max(-U, min(U, x)) for x in (A_i, u_i, v_i))
    assert t >= 0, f"independent_k3d_upper_bound_int requires sorted t >= 0, got {(s, t, u)}"
    if s <= -U:
        return 0
    if u >= U:
        return ceil_div((U + s) * (U + t), 4 * U)
    if t >= U:
        return ceil_div((U + s) * (U + u), 4 * U)

    _, z_hi_int, z_cut_hi = _k3d_disjoint_split_params(s, t, u)
    if t + u > 0 and z_hi_int > -U:
        zc = -U if z_cut_hi < -U else (U if z_cut_hi > U else z_cut_hi)
        _, ov_hi_c = _ov_acute_bounds_int(t, u, zc, lower_only=False)
        q2_disj_hi = ceil_div(t + u, 2) + ov_hi_c
        disjoint_part = ceil_div((z_hi_int + U) * q2_disj_hi, 2 * U)
    else:
        disjoint_part = 0

    span = s - z_hi_int
    if span <= 0:
        return disjoint_part
    q2_sum = 0
    for k in range(1, n_steps + 1):
        z = s if k == n_steps else z_hi_int + ceil_div(k * span, n_steps)
        q2_sum += q2_bounds_int(z, t, u, lower_only=False)[1]
    return disjoint_part + ceil_div(span * q2_sum, 2 * n_steps * U)


def certified_k3d_audit_fp_int(A_i: int, u_i: int, v_i: int, f_i: int, _opp_hits: list = None) -> tuple:
    """
    Guaranteed conservative pure-integer Riemann soundness audit for a rescued cell (f_pub == 0 < f_i).
    Tests N = 256 -> 2048 -> 8192 -> 32768 with FP_TABLE.
    Returns ("FP_VERIFIED", fp_lo, steps) if fp_lo >= f_i, else ("FP_UNPROVED", fp_lo, 32768).
    """
    fp_lo = 0
    for steps in (256, 2048, 8192, 32768):
        fp_lo = independent_k3d_lower_bound_int(A_i, u_i, v_i, n_steps=steps, _opp_hits=_opp_hits)
        if fp_lo >= f_i:
            return "FP_VERIFIED", fp_lo, steps
    return "FP_UNPROVED", fp_lo, 32768


def _diag_legacy_f1_q2_lo_int(z: int, u: int, t: int) -> int:
    """
    Strictly NON-CREDITED diagnostic shadow of pre-fix q2_bounds_int(..., lower_only=True)[0]:
    executes the exact same containment and disjoint/tangency early returns first, then
    passes lower_only=True into _ov_acute_bounds_int on the two opposite-sign branches.
    Used ONLY for cell-level diagnostic comparison vs the fixed certified audit; NEVER credited.
    """
    assert -U <= z <= U and -U <= u <= U and -U <= t <= U
    diff_zu = U * z - u * t
    if t <= u and diff_zu >= 0 and diff_zu * diff_zu >= (U2 - u * u) * (U2 - t * t):
        return (U + t) // 2
    if u <= t and diff_zu >= 0 and diff_zu * diff_zu >= (U2 - u * u) * (U2 - t * t):
        return (U + u) // 2
    if diff_zu <= 0 and diff_zu * diff_zu >= (U2 - u * u) * (U2 - t * t):
        s_ut = u + t
        return 0 if s_ut <= 0 else s_ut // 2
    if u < 0 and t >= 0:
        ov_lo_bug, _ = _ov_acute_bounds_int(-u, t, -z, lower_only=True)
        lo = max(0, (U + u) // 2 - ov_lo_bug)
        return 0 if lo < 0 else (U if lo > U else lo)
    if u >= 0 and t < 0:
        ov_lo_bug, _ = _ov_acute_bounds_int(u, -t, -z, lower_only=True)
        lo = max(0, (U + t) // 2 - ov_lo_bug)
        return 0 if lo < 0 else (U if lo > U else lo)
    return q2_lower_bound_int(z, u, t)


def _diag_legacy_f1_k3d_audit_fp_int(A_i: int, u_i: int, v_i: int, f_i: int) -> tuple:
    """
    Strictly NON-CREDITED diagnostic shadow of pre-fix Riemann audit (tests N = 256 -> 32768)
    to detect and report any (status, fp_lo, steps) difference caused by the F1 fix.
    """
    s, t, u = sorted(max(-U, min(U, x)) for x in (A_i, u_i, v_i))
    if s <= -U:
        return "FP_VERIFIED" if 0 >= f_i else "FP_UNPROVED", 0, 256
    if u >= U:
        v_lo = ((U + s) * (U + t)) // (4 * U)
        return ("FP_VERIFIED", v_lo, 256) if v_lo >= f_i else ("FP_UNPROVED", v_lo, 32768)
    if t >= U:
        v_lo = ((U + s) * (U + u)) // (4 * U)
        return ("FP_VERIFIED", v_lo, 256) if v_lo >= f_i else ("FP_UNPROVED", v_lo, 32768)

    z_lo_int, _, _ = _k3d_disjoint_split_params(s, t, u)
    disjoint_part = ((z_lo_int + U) * ((t + u) // 2)) // (2 * U) if (t + u) > 0 and z_lo_int > -U else 0
    span = s - z_lo_int
    fp_lo = disjoint_part
    for steps in (256, 2048, 8192, 32768):
        if span > 0:
            q2_sum = 0
            for k in range(steps):
                z = z_lo_int + (k * span) // steps
                q2_sum += _diag_legacy_f1_q2_lo_int(z, t, u)
            fp_lo = disjoint_part + (span * q2_sum) // (2 * steps * U)
        if fp_lo >= f_i:
            return "FP_VERIFIED", fp_lo, steps
    return "FP_UNPROVED", fp_lo, 32768


def _check_lower_only_consistency_k3d(A_i: int, u_i: int, v_i: int, n_steps: int) -> int:
    """Verifies q2_bounds_int(z, t, u, lower_only=True)[0] == q2_bounds_int(z, t, u, lower_only=False)[0]."""
    s, t, u = sorted(max(-U, min(U, x)) for x in (A_i, u_i, v_i))
    if s <= -U or u >= U or t >= U:
        return 0
    z_lo_int, _, _ = _k3d_disjoint_split_params(s, t, u)
    span = s - z_lo_int
    if span <= 0:
        return 0
    stride = 1 if n_steps <= 2048 else max(1, n_steps // 256)
    mismatches = 0
    for k in range(0, n_steps, stride):
        z = z_lo_int + (k * span) // n_steps
        if q2_bounds_int(z, t, u, lower_only=True)[0] != q2_bounds_int(z, t, u, lower_only=False)[0]:
            mismatches += 1
    return mismatches


# =============================================================================
# 3. Core Exact Continuous Piecewise-Affine Cosine Lower Bound (Step 2)
# =============================================================================

def _bracket_sqrt_minus_rat(rad_f: Fraction, shift_f: Fraction, rho_den_i: int) -> tuple:
    """
    Certified two-sided rational bracket (lo_u, hi_u, lo_f, hi_f) for
      f* = (sqrt(rad_f) - shift_f) / L   where L = rho_den_i / U > 0.
    Guarantees:
      Fraction(lo_u, U) <= lo_f <= (sqrt(rad_f) - shift_f) / L <= hi_f <= Fraction(hi_u, U),
    with hi_f - lo_f <= 1 / (rho_den_i * U) and hi_u - lo_u <= 1 (exact singleton on rational squares).
    """
    assert rad_f > 0 and rho_den_i > 0
    rad_num = rad_f.numerator * (U2 * U2)
    rad_den = rad_f.denominator
    s_lo_u2 = math.isqrt(rad_num // rad_den)
    s_hi_u2 = s_lo_u2 if s_lo_u2 * s_lo_u2 * rad_den == rad_num else s_lo_u2 + 1
    assert Fraction(s_lo_u2, U2) ** 2 <= rad_f <= Fraction(s_hi_u2, U2) ** 2
    sh_lo_u2 = (shift_f.numerator * U2) // shift_f.denominator
    sh_hi_u2 = ceil_div(shift_f.numerator * U2, shift_f.denominator)
    assert sh_lo_u2 <= sh_hi_u2 and (sh_hi_u2 == sh_lo_u2 if shift_f * U2 == sh_lo_u2 else sh_hi_u2 == sh_lo_u2 + 1)
    lo_u = (s_lo_u2 - sh_hi_u2) // rho_den_i
    hi_num_u2 = s_hi_u2 * shift_f.denominator - shift_f.numerator * U2
    hi_u = ceil_div(hi_num_u2, shift_f.denominator * rho_den_i)
    assert lo_u * rho_den_i <= s_lo_u2 - sh_hi_u2 < (lo_u + 1) * rho_den_i
    L = Fraction(rho_den_i, U)
    lo_f = (Fraction(s_lo_u2, U2) - shift_f) / L
    hi_f = (Fraction(s_hi_u2, U2) - shift_f) / L
    assert Fraction(lo_u, U) <= lo_f <= hi_f <= Fraction(hi_u, U)
    assert hi_f - lo_f <= Fraction(1, rho_den_i * U)
    return lo_u, hi_u, lo_f, hi_f


def exact_min_cos_continuous_int(
    l_i: int,
    h_i: int,
    rho_den_i: int,
    v_i: int,
    e_i: int,
    C_i: int,
    B_i: int,
    A_fn_ref=None,
) -> tuple:
    """
    100% ZERO-FLOAT, ZERO-HEURISTIC pure-integer / exact-Fraction lower bound for
      f(D) = (L^2 + D^2 - R(D)^2) / (2 * L * D)   over D in [l_i/U, h_i/U],
    where R(D) = max(D, min(B, max(C, min(m + c*D, b + a*D)))) with
      L = rho_den_i/U, m = v_i/(200*U), b = e_i/(100*U), C = C_i/U, B = B_i/U, c = 33/50, a = 3/4.
    Returns (best_exact_i, gast_orig_i, hit_interior_3c) with proved zero-slack hierarchy
    best_exact_i >= gast_orig_i.
    """
    assert l_i > 0 and h_i >= l_i and rho_den_i > 0 and C_i > 0 and B_i >= C_i, (
        f"Invalid domain args: l={l_i}, h={h_i}, rho={rho_den_i}, C={C_i}, B={B_i}"
    )
    c_i, a_i = 66, 75

    def A_fn(k_i: int) -> int:
        return min(B_i, max(C_i, ceil_div(min(v_i + 2 * c_i * k_i, 2 * e_i + 2 * a_i * k_i), 200)))

    if A_fn_ref is not None:
        for probe in (l_i, h_i, (l_i + h_i) // 2, C_i, B_i):
            assert A_fn(probe) == A_fn_ref(probe)

    L = Fraction(rho_den_i, U)
    l = Fraction(l_i, U)
    h = Fraction(h_i, U)
    m = Fraction(v_i, 200 * U)
    b = Fraction(e_i, 100 * U)
    C = Fraction(C_i, U)
    B = Fraction(B_i, U)

    def P_fn(D: Fraction) -> Fraction:
        return min(B, max(C, min(m + C_FRAC * D, b + A_FRAC * D)))

    def R_fn(D: Fraction) -> Fraction:
        p = P_fn(D)
        return p if p >= D else D

    el_i = max(0, A_fn(l_i) - l_i)
    gast_orig_i = (rho_den_i * U) // (2 * h_i) - ceil_div(el_i * (2 * l_i + el_i) * U, 2 * l_i * rho_den_i)

    raw_kinks = (
        C,
        B,
        m / OMC_FRAC,
        b / OMA_FRAC,
        (C - m) / C_FRAC,
        (B - m) / C_FRAC,
        (C - b) / A_FRAC,
        (B - b) / A_FRAC,
        (m - b) / (A_FRAC - C_FRAC),
    )
    pts = [l] if l == h else [l, h]
    for kp in raw_kinks:
        if l < kp < h and kp not in pts:
            pts.append(kp)
    pts.sort()
    assert all(pts[i] < pts[i + 1] for i in range(len(pts) - 1))

    L2 = L * L
    best_exact_i = None
    hit_interior_3c = False

    # Always evaluate exact endpoints l and h first (handles single-point l == h cleanly with zero 0/0):
    for ep in (l, h):
        rep = R_fn(ep)
        vf = (L2 + ep * ep - rep * rep) / (2 * L * ep)
        cand_i = (vf.numerator * U) // vf.denominator
        if best_exact_i is None or cand_i < best_exact_i:
            best_exact_i = cand_i

    for idx in range(len(pts) - 1):
        x0, x1 = pts[idx], pts[idx + 1]
        assert x1 > x0, f"Non-increasing subinterval endpoints: {x0} >= {x1}"
        r0, r1 = R_fn(x0), R_fn(x1)
        beta = (r1 - r0) / (x1 - x0)
        alpha = r0 - beta * x0
        assert R_fn((x0 + x1) / 2) == alpha + beta * ((x0 + x1) / 2), "Missed kink on subinterval"
        assert Fraction(0) <= beta <= Fraction(1)

        # Endpoints (exact floor division for both signs):
        for ep, rep in ((x0, r0), (x1, r1)):
            vf = (L2 + ep * ep - rep * rep) / (2 * L * ep)
            cand_i = (vf.numerator * U) // vf.denominator
            if cand_i < best_exact_i:
                best_exact_i = cand_i

        # Interior stationary point classification:
        diff_L = L2 - alpha * alpha
        if diff_L <= 0:
            pass  # f'(D) > 0 on (x0, x1), min at x0
        elif beta == 1:
            pass  # f'(D) < 0 on (x0, x1), min at x1
        else:
            om_b2 = 1 - beta * beta
            assert om_b2 > 0
            if x0 * x0 * om_b2 >= diff_L:
                pass  # f'(D) >= 0 on [x0, x1], min at x0
            elif x1 * x1 * om_b2 <= diff_L:
                pass  # f'(D) <= 0 on [x0, x1], min at x1
            else:
                assert x0 * x0 * om_b2 < diff_L < x1 * x1 * om_b2
                hit_interior_3c = True
                prod_f = diff_L * om_b2
                ab_f = alpha * beta
                assert prod_f > 0 and ab_f >= 0
                rad_num = prod_f.numerator * (U2 * U2)
                rad_den = prod_f.denominator
                s_lo_u2 = math.isqrt(rad_num // rad_den)
                assert s_lo_u2 * s_lo_u2 * rad_den <= rad_num < (s_lo_u2 + 1) ** 2 * rad_den
                ab_hi_u2 = ceil_div(ab_f.numerator * U2, ab_f.denominator)
                assert (ab_hi_u2 - 1) * ab_f.denominator < ab_f.numerator * U2 <= ab_hi_u2 * ab_f.denominator
                diff_u2 = s_lo_u2 - ab_hi_u2
                cand_i = diff_u2 // rho_den_i
                assert cand_i * rho_den_i <= diff_u2 < (cand_i + 1) * rho_den_i
                if cand_i < best_exact_i:
                    best_exact_i = cand_i

    assert best_exact_i is not None
    assert best_exact_i >= gast_orig_i, f"Zero-slack hierarchy violated: ex={best_exact_i} < gast={gast_orig_i}"
    return best_exact_i, gast_orig_i, hit_interior_3c


def b_clamped_env_cos_int(
    l_i: int,
    h_i: int,
    rho_den_i: int,
    el_i: int,
    B_i: int,
) -> int:
    """
    Exact pure-integer / exact-Fraction lower bound for the intermediate B-clamped
    constant-excess envelope R_env(D) = min(B, D + el) on D in [l, h] (el = el_i / U >= 0):
      - On [l, min(h, B - el)]: R_env(D) = D + el, f(D) >= (L^2 - el^2) / (2 * L * h).
      - On [max(l, B - el), h]: R_env(D) = B, f(D) = (L^2 + D^2 - B^2) / (2 * L * D),
        whose exact minimum on [max(l, B - el), h] is at max(l, B - el) if B >= L, else at h.
    Proved hierarchy: gast_orig_i <= b_clamped_env_cos_int <= exact_min_cos_continuous_int.
    Used ONLY in the strictly non-credited 3-point difference diagnostic (NEVER credited
    into the primary conservative FP_ONLY lower bound!).
    """
    assert l_i > 0 and h_i >= l_i and rho_den_i > 0 and el_i >= 0 and B_i > 0
    L = Fraction(rho_den_i, U)
    L2 = L * L
    l = Fraction(l_i, U)
    h = Fraction(h_i, U)
    el = Fraction(el_i, U)
    B = Fraction(B_i, U)

    # Branch 1: R = D + el on [l, min(h, B - el)].
    # g(D) = (L^2 - el^2)/(2*L*D) - el/L is decreasing when L >= el (min at d1_hi)
    # and strictly increasing when L < el (min at l).
    d1_hi = min(h, B - el)
    if d1_hi >= l:
        d1_opt = d1_hi if L >= el else l
        f1 = (L2 - el * el) / (2 * L * d1_opt) - el / L
        v1 = (f1.numerator * U) // f1.denominator
    else:
        v1 = U

    # Branch 2: R = B on [max(l, B - el), h]
    d2_lo = max(l, B - el)
    if h >= d2_lo:
        # f_B(D) = (L^2 + D^2 - B^2)/(2*L*D) has derivative (D^2 - (L^2 - B^2))/(2*L*D^2)
        # If L^2 - B^2 <= 0 (i.e. B >= L), strictly increasing -> min at d2_lo
        # If L^2 - B^2 > 0 (i.e. B < L), check stationary point sqrt(L^2 - B^2) in (d2_lo, h)
        diff_b = L2 - B * B
        if diff_b <= 0:
            f2 = (L2 + d2_lo * d2_lo - B * B) / (2 * L * d2_lo)
            v2 = (f2.numerator * U) // f2.denominator
        else:
            cand2 = []
            for ep in (d2_lo, h):
                fe = (L2 + ep * ep - B * B) / (2 * L * ep)
                cand2.append((fe.numerator * U) // fe.denominator)
            if d2_lo * d2_lo < diff_b < h * h:
                # min at sqrt(L^2 - B^2) where f_B = sqrt(L^2 - B^2) / L
                rad_num = diff_b.numerator * (U2 * U2)
                rad_den = diff_b.denominator
                s_lo_u2 = math.isqrt(rad_num // rad_den)
                assert s_lo_u2 * s_lo_u2 * rad_den <= rad_num < (s_lo_u2 + 1) ** 2 * rad_den
                cand2.append(s_lo_u2 // rho_den_i)
            v2 = min(cand2)
    else:
        v2 = U
    return min(v1, v2)


def step2_cell_cos_lower_bound(rec_pub: dict, rec_ex: dict) -> tuple:
    """
    Same-cell, same-measure pointwise-max replacement combiner for Step 2:
      - Verifies identical cell_id and geometry/measure (l_i, h_i, r_i, R_i, t_i, T_i, A_i, dvol_i, rt_mass_i).
      - Verifies cosine hierarchy & upper bound: u_ex >= u_gast, v_ex >= v_gast, u_ex <= U, v_ex <= U.
      - Recomputes both f_pub = fp_angular_3d(A, u_gast, v_gast) and f_new = fp_angular_3d(A, u_ex, v_ex).
      - Returns (f_step2, f_pub, f_new, had_step_dip) where f_step2 = max(f_pub, f_new).
      - Because both f_pub and f_new are proved lower bounds on the SAME cell's true U * min_D K_3D
        under the SAME measure, f_step2 replaces the old contribution term0 ONCE (zero double-counting).
    """
    same_keys = ("cell_id", "l_i", "h_i", "r_i", "R_i", "t_i", "T_i", "A_i", "dvol_i", "rt_mass_i")
    for k in same_keys:
        assert k in rec_pub and k in rec_ex, f"Missing required key {k!r}"
        assert rec_pub[k] == rec_ex[k], f"Same-cell/same-measure violation on {k!r}: {rec_pub[k]} != {rec_ex[k]}"
    cell_id = rec_pub["cell_id"]
    assert isinstance(cell_id, tuple) and len(cell_id) == 4
    A_i = rec_pub["A_i"]
    u_g, v_g = rec_pub["u_gast_i"], rec_pub["v_gast_i"]
    u_e, v_e = rec_ex["u_ex_i"], rec_ex["v_ex_i"]
    assert u_e >= u_g and v_e >= v_g, f"Cosine hierarchy violated at {cell_id}: u=({u_g}->{u_e}), v=({v_g}->{v_e})"
    assert u_e <= U and v_e <= U, f"Cosine upper bound violated at {cell_id}: ({u_e}, {v_e})"
    f_pub = fp_angular_3d(A_i, u_g, v_g)
    f_new = fp_angular_3d(A_i, u_e, v_e)
    if "f_pub_i" in rec_pub:
        assert rec_pub["f_pub_i"] == f_pub
    if "f_new_i" in rec_ex:
        assert rec_ex["f_new_i"] == f_new
    f_step2 = f_pub if f_pub >= f_new else f_new
    assert 0 <= f_pub <= f_step2 <= U and f_new <= f_step2
    return f_step2, f_pub, f_new, (f_new < f_pub)


# =============================================================================
# 4. Independent Exact-Fraction Reference & Stage 1 Controls + Negative Controls
# =============================================================================

def _solve_nested_piece_intervals(l: Fraction, h: Fraction, m: Fraction, b: Fraction, C: Fraction, B: Fraction) -> dict:
    """
    Independent exact-rational linear-inequality solver for the 5 pieces of
      R(D) = max(D, min(B, max(C, min(m + c*D, b + a*D))))   on [l, h] (with C <= B).
    Uses exact OR-of-ANDs (union of linear-inequality intervals) for every piece,
    handling C == B, isolated touch points, and overlapping branches cleanly:
      - "C":    x <= C  AND (m + c*x <= C  OR  b + a*x <= C)
      - "B":    x <= B  AND (C >= B  OR  m + c*x >= B  OR  b + a*x >= B)
      - "m+cD": m + c*x >= C,  m + c*x <= b + a*x,  m + c*x <= B,  m + c*x >= x
      - "b+aD": b + a*x >= C,  b + a*x <= m + c*x,  b + a*x <= B,  b + a*x >= x
      - "D":    x >= B  OR (x <= B AND x >= C AND (m + c*x <= x OR b + a*x <= x))
    """
    assert l > 0 and h >= l and C <= B

    def _apply_le(iv, a_lin: Fraction, rhs: Fraction):
        if iv is None:
            return None
        lo, hi = iv
        if a_lin == 0:
            return iv if 0 <= rhs else None
        bd = rhs / a_lin
        if a_lin > 0:
            nhi = hi if hi < bd else bd
            return (lo, nhi) if lo <= nhi else None
        nlo = lo if lo > bd else bd
        return (nlo, hi) if nlo <= hi else None

    def _apply_ge(iv, a_lin: Fraction, rhs: Fraction):
        return _apply_le(iv, -a_lin, -rhs)

    def _solve_branch(constraints):
        cur = (l, h)
        for a_lin, op, rhs in constraints:
            cur = _apply_le(cur, a_lin, rhs) if op == "<=" else _apply_ge(cur, a_lin, rhs)
            if cur is None:
                return None
        return cur

    def _dedup(ivs):
        out = []
        for iv in sorted(x for x in ivs if x is not None):
            if out and iv[0] <= out[-1][1]:
                out[-1] = (out[-1][0], max(out[-1][1], iv[1]))
            else:
                out.append(iv)
        return out

    ONE = Fraction(1)
    M1 = -ONE
    C1, A1 = C_FRAC, A_FRAC

    # "B": P(x) = min(B, max(C, min(L1, L2))) == B with x <= B iff
    #   - when C == B: x <= B unconditionally;
    #   - when C < B:  x <= B AND BOTH L1(x) >= B AND L2(x) >= B simultaneously!
    if C == B:
        b_ivs = [_solve_branch([(ONE, "<=", B)])]
    else:
        b_ivs = [
            _solve_branch([(ONE, "<=", B), (C1, ">=", B - m), (A1, ">=", B - b)]),
        ]

    return {
        "C": _dedup([
            _solve_branch([(ONE, "<=", C), (C1, "<=", C - m)]),
            _solve_branch([(ONE, "<=", C), (A1, "<=", C - b)]),
        ]),
        "B": _dedup(b_ivs),
        "m+cD": _dedup([
            _solve_branch([
                (C1, ">=", C - m),
                (C1 - A1, "<=", b - m),
                (C1, "<=", B - m),
                (C1 - ONE, ">=", -m),
            ]),
        ]),
        "b+aD": _dedup([
            _solve_branch([
                (A1, ">=", C - b),
                (A1 - C1, "<=", m - b),
                (A1, "<=", B - b),
                (A1 - ONE, ">=", -b),
            ]),
        ]),
        "D": _dedup([
            _solve_branch([(ONE, ">=", B)]),
            _solve_branch([(ONE, "<=", B), (ONE, ">=", C), (C1 - ONE, "<=", -m)]),
            _solve_branch([(ONE, "<=", B), (ONE, ">=", C), (A1 - ONE, "<=", -b)]),
        ]),
    }


def independent_cos_min_bracket(
    l_i: int, h_i: int, rho_den_i: int, v_i: int, e_i: int, C_i: int, B_i: int
) -> tuple:
    """Independent exact-Fraction closed floor-ceiling bracket [lo_i, hi_i] with lo_i <= true_min*U <= hi_i."""
    assert l_i > 0 and h_i >= l_i and rho_den_i > 0 and C_i > 0 and B_i >= C_i
    l, h = Fraction(l_i, U), Fraction(h_i, U)
    L = Fraction(rho_den_i, U)
    L2 = L * L
    m, b = Fraction(v_i, 200 * U), Fraction(e_i, 100 * U)
    C, B = Fraction(C_i, U), Fraction(B_i, U)
    pieces = _solve_nested_piece_intervals(l, h, m, b, C, B)

    def eval_R(D: Fraction) -> Fraction:
        p = min(B, max(C, min(m + C_FRAC * D, b + A_FRAC * D)))
        return p if p >= D else D

    def _piece_val(nm: str, D: Fraction) -> Fraction:
        if nm == "C":
            return C
        if nm == "B":
            return B
        if nm == "m+cD":
            return m + C_FRAC * D
        if nm == "b+aD":
            return b + A_FRAC * D
        return D

    # Self-certify that pieces form a complete gap-free cover of [l, h] and match eval_R on every piece:
    all_ivs = sorted((x0, x1) for ivs in pieces.values() for x0, x1 in ivs)
    assert all_ivs, "Piece cover is empty!"
    cov_lo, cov_hi = all_ivs[0]
    assert cov_lo == l, f"Piece cover misses left endpoint: {cov_lo} != {l}"
    for x0, x1 in all_ivs[1:]:
        assert x0 <= cov_hi, f"Gap in piece cover between {cov_hi} and {x0}"
        if x1 > cov_hi:
            cov_hi = x1
    assert cov_hi == h, f"Piece cover misses right endpoint: {cov_hi} != {h}"

    best_lo_f = None
    best_hi_f = None
    hit_pieces = []
    end_pts_best_f = None
    tie_count = 0

    def _update_best(lo_c: Fraction, hi_c: Fraction) -> None:
        nonlocal best_lo_f, best_hi_f
        assert lo_c <= hi_c
        if best_lo_f is None or hi_c < best_lo_f:
            best_lo_f, best_hi_f = lo_c, hi_c
        elif lo_c < best_lo_f:
            # Overlapping with strictly smaller lower bound: true_min in [lo_c, min(hi_c, best_hi_f)]
            best_lo_f = lo_c
            best_hi_f = min(hi_c, best_hi_f)
        elif lo_c <= best_hi_f:
            # Overlapping with lo_c >= best_lo_f: keep tighter sound lower bound & min upper bound
            best_hi_f = min(best_hi_f, hi_c)

    for nm, ivs in pieces.items():
        for x0, x1 in ivs:
            if x0 == x1:
                assert eval_R(x0) == _piece_val(nm, x0), f"Piece mismatch at isolated pt {nm} {x0}"
                vf = (L2 + x0 * x0 - eval_R(x0) ** 2) / (2 * L * x0)
                _update_best(vf, vf)
                if end_pts_best_f is None or vf < end_pts_best_f:
                    end_pts_best_f = vf
                if nm not in hit_pieces:
                    hit_pieces.append(nm)
                continue
            mid = (x0 + x1) / 2
            al = C if nm == "C" else (B if nm == "B" else (m if nm == "m+cD" else (b if nm == "b+aD" else Fraction(0))))
            be = Fraction(0) if nm in ("C", "B") else (C_FRAC if nm == "m+cD" else (A_FRAC if nm == "b+aD" else Fraction(1)))
            assert eval_R(x0) == al + be * x0 and eval_R(mid) == al + be * mid and eval_R(x1) == al + be * x1
            if nm not in hit_pieces:
                hit_pieces.append(nm)
            for ep in (x0, x1):
                vf = (L2 + ep * ep - (al + be * ep) ** 2) / (2 * L * ep)
                if end_pts_best_f is None or vf < end_pts_best_f:
                    end_pts_best_f = vf
                _update_best(vf, vf)
            diff_L = L2 - al * al
            if diff_L > 0 and be < 1:
                om_b2 = 1 - be * be
                if x0 * x0 * om_b2 < diff_L < x1 * x1 * om_b2:
                    _, _, lo_f, hi_f = _bracket_sqrt_minus_rat(diff_L * om_b2, al * be, rho_den_i)
                    _update_best(lo_f, hi_f)
    assert end_pts_best_f is not None and best_lo_f is not None and best_hi_f is not None
    assert best_lo_f <= best_hi_f
    if best_lo_f <= end_pts_best_f <= best_hi_f:
        tie_pts = set()
        for ivs in pieces.values():
            for x0, x1 in ivs:
                if x0 == x1:
                    if (L2 + x0 * x0 - eval_R(x0) ** 2) / (2 * L * x0) == end_pts_best_f:
                        tie_pts.add(x0)
                else:
                    for ep in (x0, x1):
                        if (L2 + ep * ep - eval_R(ep) ** 2) / (2 * L * ep) == end_pts_best_f:
                            tie_pts.add(ep)
        tie_count = len(tie_pts)
    lo_i = (best_lo_f.numerator * U) // best_lo_f.denominator
    hi_i = ceil_div(best_hi_f.numerator * U, best_hi_f.denominator)
    assert lo_i <= hi_i
    return lo_i, hi_i, hit_pieces, (end_pts_best_f.numerator * U) // end_pts_best_f.denominator, tie_count


def buggy_max5_reference_violates(
    l_i: int, h_i: int, rho_den_i: int, v_i: int, e_i: int, C_i: int, B_i: int
) -> tuple:
    """Retained negative control (naive max-of-5-lines upper envelope without outer max(D, .))."""
    assert l_i > 0 and h_i >= l_i and rho_den_i > 0 and C_i > 0 and B_i >= C_i
    L = Fraction(rho_den_i, U)
    L2 = L * L
    l, h = Fraction(l_i, U), Fraction(h_i, U)
    m, b = Fraction(v_i, 200 * U), Fraction(e_i, 100 * U)
    C, B = Fraction(C_i, U), Fraction(B_i, U)
    lines = [
        (C, Fraction(0), "C"),
        (B, Fraction(0), "B"),
        (m, C_FRAC, "m+cD"),
        (b, A_FRAC, "b+aD"),
        (Fraction(0), Fraction(1), "D"),
    ]

    def eval_R_direct(D: Fraction) -> Fraction:
        p = min(B, max(C, min(m + C_FRAC * D, b + A_FRAC * D)))
        return p if p >= D else D

    cand = [l, h]
    for i in range(len(lines)):
        a1, b1, _ = lines[i]
        for j in range(i + 1, len(lines)):
            a2, b2, _ = lines[j]
            if b1 != b2:
                d = (a2 - a1) / (b1 - b2)
                if l < d < h:
                    cand.append(d)
    pts = sorted(set(cand))
    if len(pts) == 1:
        mv = max(a + bs * l for a, bs, _ in lines)
        vf = (L2 + l * l - mv * mv) / (2 * L * l)
        return (vf.numerator * U) // vf.denominator, (mv != eval_R_direct(l))
    bug_best = None
    violated = False
    for idx in range(len(pts) - 1):
        x0, x1 = pts[idx], pts[idx + 1]
        assert x1 > x0
        mid = (x0 + x1) / 2
        best_v = max(a + bs * mid for a, bs, _ in lines)
        winners = [(a, bs, nm) for a, bs, nm in lines if a + bs * mid == best_v]
        unique_aff = {(a, bs) for a, bs, _ in winners}
        assert len(unique_aff) == 1
        al, be = next(iter(unique_aff))
        if any(eval_R_direct(x0 + (x1 - x0) * Fraction(q, 4)) != al + be * (x0 + (x1 - x0) * Fraction(q, 4)) for q in (0, 1, 2, 3, 4)):
            violated = True
        for ep in (x0, x1):
            vf = (L2 + ep * ep - (al + be * ep) ** 2) / (2 * L * ep)
            fl = (vf.numerator * U) // vf.denominator
            if bug_best is None or fl < bug_best:
                bug_best = fl
        diff_L = L2 - al * al
        if diff_L > 0 and be < 1:
            om_b2 = 1 - be * be
            if x0 * x0 * om_b2 < diff_L < x1 * x1 * om_b2:
                rad_f = diff_L * om_b2
                shift_f = al * be
                K_b = 10 ** 16
                s_q = math.isqrt((rad_f.numerator * (K_b * K_b)) // rad_f.denominator)
                sh_q = (shift_f.numerator * K_b) // shift_f.denominator
                fl = ((s_q - sh_q - 1) * U2) // (K_b * rho_den_i)
                if bug_best is None or fl < bug_best:
                    bug_best = fl
    return bug_best, violated


def run_stage1_controls() -> None:
    """
    Stage 1: Self-contained pure-integer / exact-Fraction core, spherical-cap, K_3D,
    real-grid predicate witnesses, and negative controls. Must pass 100% before Stage 2.
    """
    t0 = time.time()
    print("=" * 78)
    print("STAGE 1: PURE-INTEGER / EXACT-FRACTION CORE, K_3D & NEGATIVE CONTROLS")
    print("=" * 78)

    pi_w = PI_HI_F - PI_LO_F
    psi_w = PSI3_HI_F - PSI3_LO_F
    # Self-test exact decimal Arb parser & conservative floor-vs-ceil rounding on fractional boundary:
    _test_lo, _test_hi = _parse_arb_decimal_bracket("1.234567890123456789e-4", "1.5e-20")
    assert _test_lo < _test_hi and _test_hi - _test_lo == Fraction(3, 10 ** 20)
    _frac_diff = Fraction(170656518516539921703887954893791, 10 ** 38)
    assert (_frac_diff.numerator * DEN17) // _frac_diff.denominator == 170656518516
    assert _frac_diff < Fraction(170656518517, DEN17)
    print(
        f"  [1. CONSTANTS PASS] PL/U < pi < PH/U (Machin14 & Hutton25 intersected, width < 10^-24) | "
        f"PSI3_9_PUB/1e9=0.922784 < 922784335/1e9 < psi(3) < 922784336/1e9 (EM1024 & EM2048 intersected, width < 10^-20) | "
        f"FP_TABLE len={len(FP_TABLE)} monotone",
        flush=True,
    )

    # 1b. Buggy reduced-denominator negative control (50*k, 4*k instead of 66*k, 75*k)
    def A_fn_buggy_reduced(k_i: int, v_i: int, e_i: int, C_i: int, B_i: int) -> int:
        return min(B_i, max(C_i, ceil_div(min(v_i + 2 * C_FRAC.denominator * k_i, 2 * e_i + 2 * A_FRAC.denominator * k_i), 200)))

    def gast_from_A_fn(l_i: int, h_i: int, L_i: int, A_callable) -> int:
        el_i = max(0, A_callable(l_i) - l_i)
        return (L_i * U) // (2 * h_i) - ceil_div(el_i * (2 * l_i + el_i) * U, 2 * l_i * L_i)

    gast_bug = gast_from_A_fn(U, 3 * U // 2, U, lambda k: A_fn_buggy_reduced(k, 200 * U, 100 * U, U, 3 * U // 2))
    gast_true = gast_from_A_fn(U, 3 * U // 2, U, lambda k: min(3 * U // 2, max(U, ceil_div(min(200 * U + 132 * k, 200 * U + 150 * k), 200))))
    assert gast_bug == 29253333 and gast_true == -29166667 and gast_bug > -12500000 > gast_true

    # 1c. 11 continuous piecewise-affine cosine controls (K1-K5f) + independent ref + max5 neg-ctrl
    #   All inputs expressed as exact integer multiples of U (zero reversed endpoints; exact piece coverage):
    #   K1_zero_excess:   l=1, h=3/2, L=1, m=0, b=0, C=1/2, B=2             => R(D)=D, pieces=["D"]
    #   K2_single_point:  l=1, h=1,   L=1, m=1, b=1, C=1,   B=3/2           => degenerate point ["point"]
    #   K3a_d0_below_l:   l=1, h=3/2, L=1, m=1, b=3/2, C=1, B=17/10         => R=m+cD then B at 35/33, d0<=l
    #   K3b_interior_pos: l=1, h=3/2, L=1, m=1, b=9/16, C=1, B=2            => R=b+aD, exact interior min D=5/4, f=1/8
    #   K4_neg_radical:   l=4/5, h=1, L=7/8, m=1, b=5/8, C=1, B=2           => R=b+aD, interior min D=sqrt(6/7), f<0
    #   K5a_C_clamped:    l=1, h=17/10, L=1, m=0, b=0, C=8/5, B=9/5         => C on [1,8/5], D on [8/5,17/10]
    #   K5b_kink_B_clamp: l=1, h=6/5, L=1, m=1, b=3/5, C=1, B=142500000/U   => b+aD on [1,11/10], B on [11/10,6/5]
    #   K5c_10ulp_near_B: l=1, h=6/5, L=1, m=1, b=3/5, C=1, B=135000010/U   => 10-ULP b+aD slice then B
    #   K5d_B_lt_h:       l=1, h=3/2, L=1, m=1, b=3/5, C=1, B=142500000/U   => b+aD, B, then D (B < h)
    #   K5e_tie_C_eq_B:   l=1, h=8/5, L=1, m=0, b=0, C=3/2, B=3/2           => C=B on [1,3/2], D on [3/2,8/5], tie=2
    #   K5f_D_via_x_ge_B: l=13/10, h=3/2, L=1, m=1, b=1, C=1, B=6/5         => D via D >= B
    cos_controls = [
        ("K1_zero_excess",   1 * U,     3 * U // 2,  1 * U,     0,       0,        1 * U // 2, 2 * U,        False, 0, ["D"]),
        ("K2_single_point",  1 * U,     1 * U,       1 * U,     200 * U, 100 * U,  1 * U,      3 * U // 2,   False, 1, ["B"]),
        ("K3a_d0_below_l",   1 * U,     3 * U // 2,  1 * U,     200 * U, 150 * U,  1 * U,      17 * U // 10, False, 0, ["B", "m+cD"]),
        ("K3b_interior_pos", 1 * U,     3 * U // 2,  1 * U,     200 * U, 225 * U // 4, 1 * U,  2 * U,        True,  0, ["b+aD"]),
        ("K4_neg_radical",   4 * U // 5, 1 * U,      87500000,  200 * U, 125 * U // 2, 1 * U,  2 * U,        True,  0, ["b+aD"]),
        ("K5a_C_clamped",    1 * U,     17 * U // 10, 1 * U,    0,       0,        8 * U // 5, 9 * U // 5,   False, 0, ["C", "D"]),
        ("K5b_kink_B_clamp", 1 * U,     6 * U // 5,  1 * U,     200 * U, 60 * U,   1 * U,      142500000,    False, 0, ["B", "b+aD"]),
        ("K5c_10ulp_near_B", 1 * U,     6 * U // 5,  1 * U,     200 * U, 60 * U,   1 * U,      135000010,    False, 0, ["B", "b+aD"]),
        ("K5d_B_lt_h",       1 * U,     3 * U // 2,  1 * U,     200 * U, 60 * U,   1 * U,      142500000,    False, 0, ["B", "b+aD", "D"]),
        ("K5e_tie_C_eq_B",   1 * U,     8 * U // 5,  1 * U,     0,       0,        3 * U // 2, 3 * U // 2,   False, 1, ["C", "B", "D"]),
        ("K5f_D_via_x_ge_B", 13 * U // 10, 3 * U // 2, 1 * U,   200 * U, 100 * U,  1 * U,      6 * U // 5,   False, 0, ["D"]),
    ]
    for name, li, hi, ri, vi, ei, Ci, Bi, exp_int, exp_ties, exp_pieces in cos_controls:
        ex_i, gast_i, hit_int = exact_min_cos_continuous_int(li, hi, ri, vi, ei, Ci, Bi)
        ref_lo, ref_hi, hit_p, end_i, ties = independent_cos_min_bracket(li, hi, ri, vi, ei, Ci, Bi)
        bug_lo, bug_viol = buggy_max5_reference_violates(li, hi, ri, vi, ei, Ci, Bi)
        assert ref_lo <= ex_i <= ref_hi and (ref_hi - ref_lo) in (0, 1), f"{name}: ex={ex_i} vs ref=[{ref_lo},{ref_hi}]"
        if name == "K2_single_point":
            assert ex_i == ref_lo == ref_hi == -(U // 8), f"K2 exact singleton failed: ex={ex_i}, ref=[{ref_lo},{ref_hi}]"
        assert hit_int is exp_int and ties >= exp_ties and hit_p == exp_pieces, f"{name}: mismatch int={hit_int} ties={ties} pieces={hit_p}"
        assert ex_i >= gast_i
        if name == "K3b_interior_pos":
            assert ex_i == U // 8 and end_i > U // 8
        if name == "K4_neg_radical":
            assert ex_i < 0 and end_i > ex_i
        if name in ("K1_zero_excess", "K2_single_point", "K3a_d0_below_l", "K3b_interior_pos", "K4_neg_radical",
                    "K5a_C_clamped", "K5b_kink_B_clamp", "K5c_10ulp_near_B", "K5d_B_lt_h", "K5f_D_via_x_ge_B"):
            assert bug_viol is True and bug_lo < ex_i, f"max5 neg-ctrl failed on {name}"
        else:
            assert bug_viol is False
        print(f"    [PASS {name:17s}] ex={ex_i} in [{ref_lo},{ref_hi}] | gast={gast_i} | int={hit_int} | pieces={hit_p} | bug5_viol={bug_viol}", flush=True)

    # 1c-neg. Domain-guard & multi-kink-collision controls (same endpoint x0==x1 from multiple kinks):
    #   Multi-kink collision at x=3/2: C=B=3/2, m/(1-c)=b/(1-a)=3/2 (v_i=102*U, e_i=75*U//2) => R(D)==3/2 on [1,3/2]
    col_ex, col_gast, col_int = exact_min_cos_continuous_int(U, 3 * U // 2, U, 102 * U, 75 * U // 2, 3 * U // 2, 3 * U // 2)
    col_lo, col_hi, col_p, _, _ = independent_cos_min_bracket(U, 3 * U // 2, U, 102 * U, 75 * U // 2, 3 * U // 2, 3 * U // 2)
    # Exact rational check for R(D)==3/2 on [1,3/2], L=1: f(D)=(D^2 - 5/4)/(2D), f'(D)=(D^2 + 5/4)/(2D^2) > 0 => min at D=1 is -1/8!
    assert col_ex == col_lo == col_hi == -(U // 8) and col_int is False and col_ex >= col_gast
    assert col_p == ["C", "B", "m+cD", "b+aD", "D"], f"Multi-kink collision pieces mismatch: {col_p}"
    # Negative controls: reversed endpoints (h < l), zero/negative l, B < C MUST be rejected!
    for bad_lbl, bad_args in (
        ("reversed_l_gt_h", (U, U // 2, U, 0, 0, U // 2, 2 * U)),
        ("nonpos_l", (0, U, U, 0, 0, U // 2, 2 * U)),
        ("B_lt_C", (U, 3 * U // 2, U, 0, 0, 2 * U, U)),
    ):
        try:
            exact_min_cos_continuous_int(*bad_args)
            raise AssertionError(f"Bad-arg neg-ctrl {bad_lbl} NOT rejected by exact_min_cos_continuous_int!")
        except AssertionError as exc:
            if "NOT rejected" in str(exc):
                raise
    print(f"  [PASS 1c-neg GUARDS/COLLISION] multi-kink collision at x=3/2 (ex=-U//8, pieces={col_p}) & 3 bad-arg neg-ctrls REJECTED", flush=True)

    # 1d. Zero-float spherical cap Q_2 & K_3D controls (acute, obtuse, containment, boundary, duality)
    def _asin_rat_ref_bracket(x_f: Fraction, n_t: int) -> tuple:
        """
        Certified exact-rational two-sided enclosure [lo, hi] for arcsin(x_f) on 0 <= x_f < 1,
        using the exact Maclaurin series with central binomial coefficients:
          arcsin(x) = sum_{k>=0} c_k(x),  c_k(x) = ((2k)! / (4^k (k!)^2 (2k+1))) * x^(2k+1),
        term recurrence:
          c_0 = x,  c_{k+1} = c_k * ((2k+1)^2 / ((2k+2)*(2k+3))) * x^2.
        Provable two-sided remainder bound for R_N(x) = sum_{k>=N} c_k(x) (0 <= x < 1, N >= 1):
          Let r_N = ((2N-1)^2 / (2N*(2N+1))) * x^2 be the ratio c_N / c_{N-1}.
          Since (2k+1)^2 / ((2k+2)*(2k+3)) = 1 - (6k+5)/(4k^2+10k+6) is strictly increasing in k,
          we have r_N <= c_{N+m+1}/c_{N+m} < x^2 for all m >= 0, hence by geometric domination:
            c_N(x) / (1 - r_N)  <=  R_N(x)  <=  c_N(x) / (1 - x^2).
        ZERO uniform slack padding; width <= c_N(x) * (x^2 - r_N) / ((1 - x^2)*(1 - r_N)).
        """
        assert Fraction(0) <= x_f < Fraction(1) and n_t >= 1
        if x_f == 0:
            return Fraction(0), Fraction(0)
        x2 = x_f * x_f
        s = Fraction(0)
        term = x_f
        r_last = Fraction(0)
        for k in range(n_t):
            s += term
            r_last = (Fraction((2 * k + 1) ** 2, (2 * k + 2) * (2 * k + 3))) * x2
            term *= r_last
        # term == c_{n_t}(x_f), r_last == c_{n_t}/c_{n_t-1} < x2 < 1
        assert Fraction(0) < r_last < x2 < Fraction(1)
        rem_lo = term / (Fraction(1) - r_last)
        rem_hi = term / (Fraction(1) - x2)
        assert rem_lo <= rem_hi
        return s + rem_lo, s + rem_hi

    def _acos_ref_bracket_rat(cf: Fraction) -> tuple:
        """Exact rational two-sided enclosure [lo, hi] for arccos(cf) with ZERO uniform slack padding."""
        assert Fraction(-1) <= cf <= Fraction(1)
        if cf == 1:
            return Fraction(0), Fraction(0)
        if cf == -1:
            return PI_LO_F, PI_HI_F
        if cf == 0:
            return PI_LO_F / 2, PI_HI_F / 2
        if cf < 0:
            lp, hp_ = _acos_ref_bracket_rat(-cf)
            return PI_LO_F - hp_, PI_HI_F - lp
        if cf < Fraction(1, 4):
            sl, sh = _asin_rat_ref_bracket(cf, 45)
            return PI_LO_F / 2 - sh, PI_HI_F / 2 - sl
        # Exact half-angle identity arccos(cf) = 2 * arcsin(sqrt((1 - cf)/2)):
        #   for cf in [1/4, 3/4]: y <= sqrt(3/8) < 0.613, n_t=110 => c_110(0.613) < 10^-48;
        #   for cf in (3/4, 1):   y <= sqrt(1/8) < 0.354, n_t=50  => c_50(0.354)  < 10^-46.
        # Exact rational sqrt bracket at sc=10^22 gives exact singleton on rational squares
        # (e.g. cf=1/2 => y=1/2 exact) and width < 3*10^-22 << 10^-20 on irrational y2.
        y2 = (Fraction(1) - cf) / 2
        sc = 10 ** 22
        rad_num = y2.numerator * sc * sc
        rad_den = y2.denominator
        k_lo = math.isqrt(rad_num // rad_den)
        k_hi = k_lo if k_lo * k_lo * rad_den == rad_num else k_lo + 1
        yl, yh = Fraction(k_lo, sc), Fraction(k_hi, sc)
        assert yl * yl <= y2 <= yh * yh and yh < Fraction(62, 100)
        nt = 50 if cf > Fraction(3, 4) else 110
        sl, _ = _asin_rat_ref_bracket(yl, nt)
        _, sh = _asin_rat_ref_bracket(yh, nt)
        return 2 * sl, 2 * sh

    # Self-certification of _asin_rat_ref_bracket & _acos_ref_bracket_rat + old atanh negative control:
    as12_lo, as12_hi = _asin_rat_ref_bracket(Fraction(1, 2), 50)
    assert as12_lo < as12_hi and as12_hi - as12_lo < Fraction(1, 10 ** 24)
    assert as12_lo <= PI_HI_F / 6 and as12_hi >= PI_LO_F / 6
    assert Fraction(52359877, 10 ** 8) < as12_lo < as12_hi < Fraction(52359878, 10 ** 8)
    ac12_lo, ac12_hi = _acos_ref_bracket_rat(Fraction(1, 2))
    assert ac12_lo < ac12_hi and ac12_hi - ac12_lo < Fraction(1, 10 ** 20)
    assert ac12_lo <= PI_HI_F / 3 and ac12_hi >= PI_LO_F / 3
    # Real negative control: old atanh(1/2) = sum x^(2k+1)/(2k+1) ~ 0.549306 MUST FAIL to enclose arcsin(1/2)=pi/6 ~ 0.523599!
    _at_s, _at_xp = Fraction(0), Fraction(1, 2)
    for _k in range(50):
        _at_s += _at_xp / (2 * _k + 1)
        _at_xp *= Fraction(1, 4)
    _at_lo, _at_hi = _at_s, _at_s + _at_xp / (Fraction(101) * Fraction(3, 4))
    assert _at_lo > Fraction(54, 100) and _at_lo > PI_HI_F / 6 and not (_at_lo <= PI_HI_F / 6 and _at_hi >= PI_LO_F / 6)
    # Direct anchor check at z=-U/2 (exact Q_2(-1/2; 0, 0) == 1/6) and z=+U/2 (exact Q_2(+1/2; 0, 0) == 1/3):
    _qm5_lo, _qm5_hi = q2_bounds_int(-U // 2, 0, 0)
    _qp5_lo, _qp5_hi = q2_bounds_int(U // 2, 0, 0)
    assert _qm5_lo <= U // 6 <= _qm5_hi and _qp5_lo <= U // 3 <= _qp5_hi
    print(
        f"  [PASS 2a-0 ASIN/ACOS REF] asin(1/2) encloses pi/6 (w<{10**-24}) | acos(1/2) encloses pi/3 | "
        f"Q2(-0.5,0,0)=[{_qm5_lo},{_qm5_hi}] encloses U/6={U//6} | old atanh(1/2) neg-ctrl REJECTED",
        flush=True,
    )

    # 2a-1 Hemisphere closed form & antipodal complement
    ang3_00 = fp_angular3(0, 0, 0)
    f_00 = fp_angular_3d(0, 0, 0)
    k3d_00_lo = independent_k3d_lower_bound_int(0, 0, 0, n_steps=256)
    k3d_00_hi = independent_k3d_upper_bound_int(0, 0, 0, n_steps=256)
    exact_00_lo_f = Fraction(U) / (4 * PI_HI_F)
    exact_00_hi_f = Fraction(U) / (4 * PI_LO_F)
    assert f_00 == 7957747 and k3d_00_lo <= f_00 <= k3d_00_hi
    assert k3d_00_lo <= exact_00_lo_f and k3d_00_hi >= exact_00_hi_f, (
        f"K3D(0,0,0)=[{k3d_00_lo},{k3d_00_hi}] fails to enclose U/(4*pi)=[{exact_00_lo_f},{exact_00_hi_f}]"
    )
    for z_pt in (-U // 2, -U // 4, 0, U // 3, U // 2, 3 * U // 4):
        q_a_lo, q_a_hi = q2_bounds_int(z_pt, 0, 0)
        q_b_lo, q_b_hi = q2_bounds_int(-z_pt, 0, 0)
        a_lo, a_hi = _acos_ref_bracket_rat(Fraction(z_pt, U))
        f_lo = (PI_LO_F - a_hi) / (2 * PI_HI_F)
        f_hi = (PI_HI_F - a_lo) / (2 * PI_LO_F)
        # Exact integer-vs-Fraction enclosure (ZERO float tolerance, ZERO arbitrary slack):
        # if q_a_lo <= U*v <= q_a_hi (integers) and f_lo <= v <= f_hi (Fractions), then
        #   q_a_lo <= floor(U * f_hi), q_a_hi >= ceil(U * f_lo), and [q_a_lo/U, q_a_hi/U] overlaps [f_lo, f_hi].
        assert (
            q_a_lo <= (f_hi.numerator * U) // f_hi.denominator
            and q_a_hi >= ceil_div(f_lo.numerator * U, f_lo.denominator)
            and Fraction(q_a_lo, U) <= f_hi
            and Fraction(q_a_hi, U) >= f_lo
        ), (
            f"2a-1 Q_2(z,0,0) mismatch at z={z_pt}: q2=[{q_a_lo},{q_a_hi}] "
            f"vs ref=[{f_lo},{f_hi}] (floor(f_hi*U)={(f_hi.numerator * U) // f_hi.denominator}, "
            f"ceil(f_lo*U)={ceil_div(f_lo.numerator * U, f_lo.denominator)})"
        )
        assert Fraction(q_a_lo + q_b_lo, U) <= Fraction(1, 2) <= Fraction(q_a_hi + q_b_hi, U), (
            f"2a-1 antipodal complement failed at z={z_pt}: [{q_a_lo + q_b_lo},{q_a_hi + q_b_hi}] vs {U // 2}"
        )
    print(
        f"  [PASS 2a-1 HEMISPHERE  ] ang3(0,0,0)={ang3_00} f_00={f_00} | "
        f"K3D(0,0,0)=[{k3d_00_lo},{k3d_00_hi}] encloses U/(4*pi) | closed+comp(6 pts)=OK",
        flush=True,
    )

    # 2a-2 Independent M_REF=10^12 acute/obtuse/asymmetric Q_2 reference brackets (exact endpoint-derived outer enclosure)
    def _indep_ov_ref(u_f: Fraction, t_f: Fraction, z_f: Fraction) -> tuple:
        su2, st2, sz2 = Fraction(1) - u_f * u_f, Fraction(1) - t_f * t_f, Fraction(1) - z_f * z_f
        M_SC = 10 ** 12

        def _cos_rat(num: Fraction, rad_f: Fraction) -> tuple:
            assert rad_f > 0
            k_lo = math.isqrt((rad_f.numerator * M_SC * M_SC) // rad_f.denominator)
            r_lo = Fraction(k_lo, M_SC)
            r_hi = Fraction(k_lo + 1, M_SC)
            assert r_lo * r_lo <= rad_f <= r_hi * r_hi
            v1, v2 = num / r_lo, num / r_hi
            return max(Fraction(-1), min(v1, v2)), min(Fraction(1), max(v1, v2))

        g_l, g_h = _cos_rat(z_f - u_f * t_f, su2 * st2)
        b1_l, b1_h = _cos_rat(t_f - u_f * z_f, su2 * sz2)
        b2_l, b2_h = _cos_rat(u_f - t_f * z_f, st2 * sz2)

        gl_1, gh_1 = _acos_ref_bracket_rat(g_l)
        gl_2, gh_2 = _acos_ref_bracket_rat(g_h)
        g_lo, g_hi = min(gl_1, gl_2), max(gh_1, gh_2)
        b1l_1, b1h_1 = _acos_ref_bracket_rat(b1_l)
        b1l_2, b1h_2 = _acos_ref_bracket_rat(b1_h)
        b1_lo, b1_hi = min(b1l_1, b1l_2), max(b1h_1, b1h_2)
        b2l_1, b2h_1 = _acos_ref_bracket_rat(b2_l)
        b2l_2, b2h_2 = _acos_ref_bracket_rat(b2_h)
        b2_lo, b2_hi = min(b2l_1, b2l_2), max(b2h_1, b2h_2)
        ov_lo = (PI_LO_F - g_hi - u_f * b1_hi - t_f * b2_hi) / (2 * PI_HI_F)
        ov_hi = (PI_HI_F - g_lo - u_f * b1_lo - t_f * b2_lo) / (2 * PI_LO_F)
        return ov_lo, ov_hi

    for lbl, z_q, u_q, t_q, kind in (
        ("ac_sym_60",  Fraction(1, 2),  Fraction(1, 2),  Fraction(1, 2),  "ac_ac"),
        ("ac_sym_90",  Fraction(0),     Fraction(1, 2),  Fraction(1, 2),  "ac_ac"),
        ("ob_ac_90",   Fraction(0),     Fraction(-1, 2), Fraction(1, 2),  "ob_ac"),
        ("ob_ac_asym", Fraction(1, 4),  Fraction(-1, 4), Fraction(1, 2),  "ob_ac"),
        ("ob_ob_60",   Fraction(1, 2),  Fraction(-1, 2), Fraction(-1, 2), "ob_ob"),
        ("ob_ob_asym", Fraction(1, 4),  Fraction(-1, 4), Fraction(-1, 2), "ob_ob"),
    ):
        if kind == "ac_ac":
            ol, oh = _indep_ov_ref(u_q, t_q, z_q)
            rl, rh = (u_q + t_q) / 2 + ol, (u_q + t_q) / 2 + oh
        elif kind == "ob_ac":
            ol, oh = _indep_ov_ref(-u_q, t_q, -z_q)
            rl, rh = (1 + u_q) / 2 - oh, (1 + u_q) / 2 - ol
        else:
            ol, oh = _indep_ov_ref(-u_q, -t_q, z_q)
            rl, rh = ol, oh
        q_lo, q_hi = q2_bounds_int(int(z_q * U), int(u_q * U), int(t_q * U))
        assert (
            q_lo <= (rh.numerator * U) // rh.denominator
            and q_hi >= ceil_div(rl.numerator * U, rl.denominator)
            and Fraction(q_lo, U) <= rh
            and Fraction(q_hi, U) >= rl
        ), (
            f"2a-2 {lbl} mismatch: q2=[{q_lo},{q_hi}] vs ref=[{rl},{rh}] "
            f"(floor(rh*U)={(rh.numerator * U) // rh.denominator}, ceil(rl*U)={ceil_div(rl.numerator * U, rl.denominator)})"
        )
        print(f"  [PASS 2a-2 {lbl:11s}] q2=[{q_lo},{q_hi}] encloses independent exact-Fraction bracket", flush=True)

    # 2a-2b F1 regression suite: opposite-sign (one pos + one neg), swap symmetry,
    # zero boundaries, exact analytic small examples, old-bug counterexamples, and
    # lower_only=True vs lower_only=False lower-bound identity across all regimes.
    opp_sign_ref_cases = (
        ("opp_neg_pos_m5",   -U // 2, -U // 2,  U // 2, Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)),
        ("opp_pos_neg_m5",   -U // 2,  U // 2, -U // 2, Fraction(-1, 2), Fraction(1, 2),  Fraction(-1, 2)),
        ("opp_neg_pos_z0",         0, -U // 2,  U // 2, Fraction(0),     Fraction(-1, 2), Fraction(1, 2)),
        ("opp_pos_neg_z0",         0,  U // 2, -U // 2, Fraction(0),     Fraction(1, 2),  Fraction(-1, 2)),
        ("opp_neg_pos_asym",  U // 4, -U // 4,  U // 2, Fraction(1, 4),  Fraction(-1, 4), Fraction(1, 2)),
        ("opp_pos_neg_asym",  U // 4,  U // 2, -U // 4, Fraction(1, 4),  Fraction(1, 2),  Fraction(-1, 4)),
        ("opp_neg_pos_sat0", -U // 4, -3 * U // 4, U // 2, Fraction(-1, 4), Fraction(-3, 4), Fraction(1, 2)),
        ("opp_pos_neg_sat0", -U // 4,  U // 2, -3 * U // 4, Fraction(-1, 4), Fraction(1, 2), Fraction(-3, 4)),
        ("opp_zbnd_u0_tm5",        0,       0, -U // 2, Fraction(0),     Fraction(0),     Fraction(-1, 2)),
        ("opp_zbnd_um5_t0",        0, -U // 2,       0, Fraction(0),     Fraction(-1, 2), Fraction(0)),
        ("opp_zbnd_zp5_u0",  U // 2,       0, -U // 2, Fraction(1, 2),  Fraction(0),     Fraction(-1, 2)),
        ("opp_zbnd_zp5_t0",  U // 2, -U // 2,       0, Fraction(1, 2),  Fraction(-1, 2), Fraction(0)),
    )
    for lbl, z_i, u_i, t_i, z_f, u_f, t_f in opp_sign_ref_cases:
        ol, oh = _indep_ov_ref(-u_f, t_f, -z_f)
        rl, rh = (1 + u_f) / 2 - oh, (1 + u_f) / 2 - ol
        q_lo, q_hi = q2_bounds_int(z_i, u_i, t_i, lower_only=False)
        q_lo_only, q_hi_only = q2_bounds_int(z_i, u_i, t_i, lower_only=True)
        assert q_lo_only == q_lo and q_hi_only == q_lo and q2_lower_bound_int(z_i, u_i, t_i) == q_lo, (
            f"2a-2b lower_only mismatch at {lbl}: ({q_lo_only},{q_hi_only}) vs ({q_lo},{q_hi})"
        )
        assert (
            q_lo <= (rh.numerator * U) // rh.denominator
            and q_hi >= ceil_div(rl.numerator * U, rl.denominator)
            and Fraction(q_lo, U) <= rh
            and Fraction(q_hi, U) >= rl
        ), f"2a-2b {lbl} enclosure mismatch: [{q_lo},{q_hi}] vs [{rl},{rh}]"
        assert q2_bounds_int(z_i, t_i, u_i, lower_only=False) == (q_lo, q_hi), f"2a-2b swap mismatch (full) at {lbl}"
        assert q2_bounds_int(z_i, t_i, u_i, lower_only=True) == (q_lo, q_lo), f"2a-2b swap mismatch (lower_only) at {lbl}"
        assert q2_lower_bound_int(z_i, t_i, u_i) == q_lo, f"2a-2b swap mismatch (q2_lo) at {lbl}"
    print(
        f"  [PASS 2a-2b OPP/SWAP  ] all {len(opp_sign_ref_cases)} opposite-sign & zero-boundary cases "
        f"enclose exact-Fraction ref + swap + lower_only==full",
        flush=True,
    )

    # Strict analytic exact-rational / exact-closed-form small examples + old-bug F1 counterexamples:
    ac13_lo, ac13_hi = _acos_ref_bracket_rat(Fraction(1, 3))
    sc3 = 10 ** 22
    k3_lo = math.isqrt((sc3 * sc3) // 3)
    k3_hi = k3_lo + 1
    inv_s3_lo, inv_s3_hi = Fraction(k3_lo, sc3), Fraction(k3_hi, sc3)
    assert inv_s3_lo * inv_s3_lo < Fraction(1, 3) < inv_s3_hi * inv_s3_hi
    b1_is3_lo = PI_LO_F / 2 - _asin_rat_ref_bracket(inv_s3_hi, 110)[1]
    b1_is3_hi = PI_HI_F / 2 - _asin_rat_ref_bracket(inv_s3_lo, 110)[0]
    q2_z0_m5_lo = Fraction(1, 4) - (ac13_hi - b1_is3_lo) / (2 * PI_LO_F)
    q2_z0_m5_hi = Fraction(1, 4) - (ac13_lo - b1_is3_hi) / (2 * PI_HI_F)
    q2_m5_sym_lo = ac13_lo / PI_HI_F - Fraction(1, 4)
    q2_m5_sym_hi = ac13_hi / PI_LO_F - Fraction(1, 4)
    assert Fraction(0) < q2_z0_m5_lo < q2_z0_m5_hi and q2_z0_m5_hi - q2_z0_m5_lo < Fraction(1, 10 ** 20)
    assert Fraction(0) < q2_m5_sym_lo < q2_m5_sym_hi and q2_m5_sym_hi - q2_m5_sym_lo < Fraction(1, 10 ** 20)

    # Exact rational small cases (zero transcendental functions):
    for lbl, z_i, u_i, t_i, ex_f in (
        ("rat_origin_000",    0,      0,      0, Fraction(1, 4)),
        ("rat_zbnd_u0_tm5",   0,      0, -U // 2, Fraction(1, 8)),
        ("rat_zbnd_um5_t0",   0, -U // 2,      0, Fraction(1, 8)),
        ("rat_bdry_0_mU_p5",  0,     -U,  U // 2, Fraction(0)),
        ("rat_bdry_0_p5_mU",  0,  U // 2,     -U, Fraction(0)),
        ("rat_bdry_U_m5_p5",  U, -U // 2,  U // 2, Fraction(1, 4)),
        ("rat_bdry_U_p5_m5",  U,  U // 2, -U // 2, Fraction(1, 4)),
    ):
        ql, qh = q2_bounds_int(z_i, u_i, t_i, lower_only=False)
        qlo_o, qhi_o = q2_bounds_int(z_i, u_i, t_i, lower_only=True)
        ex_fl = (ex_f.numerator * U) // ex_f.denominator
        ex_ch = ceil_div(ex_f.numerator * U, ex_f.denominator)
        assert qlo_o == ql and qhi_o == ql and ql <= ex_fl and qh >= ex_ch, (
            f"2a-2b {lbl}: [{ql},{qh}] fails exact rational {ex_f} ([{ex_fl},{ex_ch}])"
        )
        assert q2_bounds_int(z_i, t_i, u_i, lower_only=False) == (ql, qh)

    # Concrete counterexamples where the OLD buggy implementation (passing lower_only=True
    # into _ov_acute_bounds_int in opposite-sign subtraction) STRICTLY EXCEEDS exact truth:
    f1_counterexamples = (
        ("neg_ctrl_rat_u0_tm5",  0,      0, -U // 2, Fraction(1, 8),  Fraction(1, 8)),
        ("neg_ctrl_rat_um5_t0",  0, -U // 2,      0, Fraction(1, 8),  Fraction(1, 8)),
        ("neg_ctrl_sym_pos_neg", -U // 2,  U // 2, -U // 2, q2_m5_sym_lo, q2_m5_sym_hi),
        ("neg_ctrl_sym_neg_pos", -U // 2, -U // 2,  U // 2, q2_m5_sym_lo, q2_m5_sym_hi),
        ("neg_ctrl_z0_pos_neg",        0,  U // 2, -U // 2, q2_z0_m5_lo,  q2_z0_m5_hi),
        ("neg_ctrl_z0_neg_pos",        0, -U // 2,  U // 2, q2_z0_m5_lo,  q2_z0_m5_hi),
    )
    for lbl, z_i, u_i, t_i, ex_lo_f, ex_hi_f in f1_counterexamples:
        ql, qh = q2_bounds_int(z_i, u_i, t_i, lower_only=False)
        qlo_o, qhi_o = q2_bounds_int(z_i, u_i, t_i, lower_only=True)
        assert qlo_o == ql and qhi_o == ql and q2_lower_bound_int(z_i, u_i, t_i) == ql
        assert (
            ql <= (ex_lo_f.numerator * U) // ex_lo_f.denominator
            and qh >= ceil_div(ex_hi_f.numerator * U, ex_hi_f.denominator)
            and Fraction(ql, U) <= ex_hi_f
            and Fraction(qh, U) >= ex_lo_f
        ), f"2a-2b {lbl} fixed q2_bounds_int failed exact enclosure: [{ql},{qh}] vs [{ex_lo_f},{ex_hi_f}]"
        lo_bug = _diag_legacy_f1_q2_lo_int(z_i, u_i, t_i)
        ex_hi_ceil = ceil_div(ex_hi_f.numerator * U, ex_hi_f.denominator)
        assert lo_bug > ex_hi_ceil and lo_bug > ql, (
            f"2a-2b {lbl} old-bug counterexample did NOT exceed exact truth: lo_bug={lo_bug} <= {ex_hi_ceil}"
        )
        assert q2_bounds_int(z_i, t_i, u_i, lower_only=False) == (ql, qh)
        assert q2_bounds_int(z_i, t_i, u_i, lower_only=True) == (ql, ql)
    print(
        f"  [PASS 2a-2b ANALYTIC  ] {len(f1_counterexamples)} exact analytic small examples + "
        f"old-F1-bug counterexamples ALL PASS (old bug strictly rejected on both opp-sign branches)",
        flush=True,
    )

    # Exhaustive zero-boundary, odd-integer boundary, and lower_only==full consistency matrix across ALL regimes:
    consistency_pts = []
    vals = (-U, -U // 2, -U // 4, -1, 0, 1, U // 4, U // 2, U)
    for z_v in (-U, -U // 2, -U // 4, 0, U // 4, U // 2, U):
        for u_v in vals:
            for t_v in vals:
                consistency_pts.append((z_v, u_v, t_v))
    for z_v, u_v, t_v in consistency_pts:
        lo_f_v, hi_f_v = q2_bounds_int(z_v, u_v, t_v, lower_only=False)
        lo_o_v, hi_o_v = q2_bounds_int(z_v, u_v, t_v, lower_only=True)
        assert lo_o_v == lo_f_v and hi_o_v == lo_f_v, (
            f"2a-2b lower_only!=full at ({z_v},{u_v},{t_v}): ({lo_o_v},{hi_o_v}) vs ({lo_f_v},{hi_f_v})"
        )
        assert q2_lower_bound_int(z_v, u_v, t_v) == lo_f_v
        assert 0 <= lo_f_v <= hi_f_v <= U
        assert q2_bounds_int(z_v, t_v, u_v, lower_only=False) == (lo_f_v, hi_f_v)
        assert q2_lower_bound_int(z_v, t_v, u_v) == lo_f_v
    print(
        f"  [PASS 2a-2b CONSIST   ] {len(consistency_pts)} zero/boundary/all-regime triples: "
        f"lower_only==full lower bound + swap invariance 100% OK",
        flush=True,
    )

    # 2a-3 Exact algebraic containment, disjoint, boundary & odd half-grid controls
    for lbl, z_pt, u_pt, t_pt, exp_lo, exp_hi in (
        ("contain_ac_in_ac", 19 * U // 20, U // 2, U // 5, (U + U // 5) // 2, (U + U // 5) // 2),
        ("contain_ac_in_ob", 19 * U // 20, U // 2, -U // 5, (U - U // 5) // 2, (U - U // 5) // 2),
        ("tangent_disjoint", -U // 2, U // 2, U // 2, U // 2, U // 2),
        ("strict_disjoint", -3 * U // 4, U // 2, U // 2, U // 2, U // 2),
        ("antipodal_ob_ob", -U, -U // 2, -U // 2, 0, 0),
        ("concentric_ob_ob", U, -U // 2, -U // 2, U // 4, U // 4),
        ("bdry_u_eq_U_pos", 0, U, U // 2, 3 * U // 4, 3 * U // 4),
        ("bdry_u_eq_U_neg", 0, U, -U // 2, U // 4, U // 4),
        ("odd_half_cont_p", U, U, 1, (U + 1) // 2, U // 2 + 1),
        ("odd_half_cont_m", U, -1, -1, (U - 1) // 2, U // 2),
        ("odd_half_ob_con", U, 1, -1, (U - 1) // 2, U // 2),
        ("odd_half_ob_anti", -U, -U // 2, -U // 2, 0, 0),
    ):
        ql, qh = q2_bounds_int(z_pt, u_pt, t_pt)
        assert ql == exp_lo and qh == exp_hi, f"2a-3 {lbl}: [{ql},{qh}] vs [{exp_lo},{exp_hi}]"
    print("  [PASS 2a-3 CONTAIN/BDRY] all 12 containment/disjoint/boundary/odd-half-grid controls OK", flush=True)

    # 2a-4 Complementary duality Q_2(z; u, t) + Q_2(-z; -u, t) == (1 + t) / 2
    for z_pt, u_pt, t_pt in (
        (U // 2, U // 2, U // 2),
        (U // 4, -U // 4, U // 2),
        (U // 4, -U // 4, -U // 2),
        (0, -U // 2, U // 2),
        (0, U // 2, U // 2),
        (-U // 2, -U // 2, -U // 2),
    ):
        a1, b1 = q2_bounds_int(z_pt, u_pt, t_pt)
        a2, b2 = q2_bounds_int(-z_pt, -u_pt, t_pt)
        assert Fraction(a1 + a2, U) <= Fraction(U + t_pt, 2 * U) <= Fraction(b1 + b2, U)
    print("  [PASS 2a-4 DUALITY     ] all 6 complementary duality pairs enclose (1+t)/2", flush=True)

    # 2a-5 K_3D closed forms, monotonicity & S_3 permutation symmetry
    assert independent_k3d_lower_bound_int(U, 0, 0, n_steps=64) == U // 4
    assert independent_k3d_upper_bound_int(U, 0, 0, n_steps=64) == U // 4
    k_m5_lo = independent_k3d_lower_bound_int(-U // 2, U // 2, U // 2, n_steps=256)
    k_m5_hi = independent_k3d_upper_bound_int(-U // 2, U // 2, U // 2, n_steps=256)
    assert k_m5_lo <= U // 8 <= k_m5_hi
    # Exact Pythagorean tangent boundary (0, 3/5, 4/5): cos(acos(3/5)+acos(4/5)) = 0 = s => K_3D == 7/20
    k_pyt_lo = independent_k3d_lower_bound_int(0, 3 * U // 5, 4 * U // 5, n_steps=256)
    k_pyt_hi = independent_k3d_upper_bound_int(0, 3 * U // 5, 4 * U // 5, n_steps=256)
    assert k_pyt_lo <= (7 * U) // 20 <= k_pyt_hi
    m_vals = [independent_k3d_lower_bound_int(A_v, U // 2, U // 2, n_steps=128) for A_v in (-U, -U // 4, 0, U // 2, U)]
    assert m_vals[0] == 0 and m_vals[-1] == (9 * U) // 16 and m_vals == sorted(m_vals)
    p_lo = [independent_k3d_lower_bound_int(a, b, c, n_steps=256) for a, b, c in ((-U // 2, -U // 4, U // 2), (-U // 2, U // 2, -U // 4), (U // 2, -U // 2, -U // 4))]
    assert p_lo[0] == p_lo[1] == p_lo[2] and p_lo[0] > 0
    print(f"  [PASS 2a-5 K3D PROPS   ] K3D(1,0,0)=1/4 | K3D(-0.5,0.5,0.5) in [{k_m5_lo},{k_m5_hi}] | K3D(0,0.6,0.8) in [{k_pyt_lo},{k_pyt_hi}] | mono & S3 sym OK", flush=True)

    # 1e. Real-grid predicate witnesses (ZERO hardcoded cell indices) + 7 negative controls
    def enumerate_real_grid_cells(n_g: int, j_g: int, prefilter=None):
        for ri in range(1, n_g):
            r_i, R_i = ri * U // n_g, (ri + 1) * U // n_g
            for ti in range(n_g):
                t_i = 2 * U * (ti * ti) // (n_g * n_g)
                T_i = 2 * U * ((ti + 1) * (ti + 1)) // (n_g * n_g)
                a_i, c_i, x_i, X_i, XL, XH, ZL, ZH = fp_parameters(3, r_i, R_i, t_i, T_i)
                C_i, B_i = XL[0], XL[1]
                if B_i <= U:
                    continue
                Z_i = min(2 * c_i * U, (100 + a_i) * U - a_i * r_i) + 200 * T_i
                C_xh, B_xh, A_xh = XH
                v_xh, e_xh = X_i, X_i - a_i * R_i
                C_zh, B_zh, A_zh = ZH
                v_zh, e_zh = Z_i, Z_i - a_i * U
                assert B_xh >= B_i and B_zh >= B_i
                subcells = fp_radius_cells(B_i, C_i, j_g)
                for idx, (l_i, h_i, is_core) in enumerate(subcells):
                    if l_i >= h_i:
                        continue
                    assert B_i >= h_i and B_zh >= B_i >= h_i
                    ey_i = max(0, A_xh(l_i) - l_i)
                    ez_i = max(0, A_zh(l_i) - l_i)
                    u_gast_i = (r_i * U) // (2 * h_i) - ceil_div(ey_i * (2 * l_i + ey_i) * U, 2 * l_i * r_i)
                    v_gast_i = U2 // (2 * h_i) - ceil_div(ez_i * (2 * l_i + ez_i), 2 * l_i)
                    req_i = U + max(0, ceil_div(X_i - max((200 - 2 * c_i) * l_i, (100 - a_i) * l_i + a_i * r_i), 200))
                    A_i = (r_i * r_i + U2 - req_i * req_i) // (2 * r_i)
                    f_pub_i = fp_angular_3d(A_i, u_gast_i, v_gast_i)
                    if prefilter is not None and not prefilter(is_core, A_i, u_gast_i, v_gast_i, f_pub_i):
                        continue
                    u_ex_i, _, _ = exact_min_cos_continuous_int(l_i, h_i, r_i, v_xh, e_xh, C_xh, B_xh, A_fn_ref=A_xh)
                    v_ex_i, _, _ = exact_min_cos_continuous_int(l_i, h_i, U, v_zh, e_zh, C_zh, B_zh, A_fn_ref=A_zh)
                    assert u_ex_i >= u_gast_i and v_ex_i >= v_gast_i and u_ex_i <= U and v_ex_i <= U
                    f_new_i = fp_angular_3d(A_i, u_ex_i, v_ex_i)
                    dvol_i = h_i ** 3 - l_i ** 3
                    rt_mass_i = (R_i ** 3 - r_i ** 3) * (T_i - t_i)
                    base = {
                        "grid": (n_g, j_g), "cell_id": (ri, ti, is_core, idx),
                        "l_i": l_i, "h_i": h_i, "r_i": r_i, "R_i": R_i, "t_i": t_i, "T_i": T_i,
                        "A_i": A_i, "dvol_i": dvol_i, "rt_mass_i": rt_mass_i, "B_x": B_i, "B_zh": B_zh,
                    }
                    rec_pub = dict(base, u_gast_i=u_gast_i, v_gast_i=v_gast_i, f_pub_i=f_pub_i)
                    rec_ex = dict(base, u_ex_i=u_ex_i, v_ex_i=v_ex_i, f_new_i=f_new_i,
                                  v_xh=v_xh, e_xh=e_xh, C_xh=C_xh, B_xh=B_xh,
                                  v_zh=v_zh, e_zh=e_zh, C_zh=C_zh, B_zh=B_zh)
                    yield rec_pub, rec_ex

    def find_witness(grid_specs, reason, prefilter, predicate):
        for n_g, j_g in grid_specs:
            for rp, re_ in enumerate_real_grid_cells(n_g, j_g, prefilter=prefilter):
                if predicate(rp, re_):
                    return rp, re_
        raise AssertionError(f"Required witness NOT found ({reason})")

    # Witness A: positive core cell
    rp_c, re_c = find_witness(
        ((24, 12),), "core_pos",
        prefilter=lambda ic, A, ug, vg, fp: ic and fp > 0,
        predicate=lambda rp, re_: rp["cell_id"][2] is True and rp["f_pub_i"] > 0 and re_["f_new_i"] > 0,
    )
    f_s2_c, f_pub_c, f_new_c, _ = step2_cell_cos_lower_bound(rp_c, re_c)
    u_il, u_ih, _, _, _ = independent_cos_min_bracket(re_c["l_i"], re_c["h_i"], re_c["r_i"], re_c["v_xh"], re_c["e_xh"], re_c["C_xh"], re_c["B_xh"])
    v_il, v_ih, _, _, _ = independent_cos_min_bracket(re_c["l_i"], re_c["h_i"], U, re_c["v_zh"], re_c["e_zh"], re_c["C_zh"], re_c["B_zh"])
    assert u_il <= re_c["u_ex_i"] <= u_ih and v_il <= re_c["v_ex_i"] <= v_ih
    st_c, klo_c, stu_c = certified_k3d_audit_fp_int(re_c["A_i"], re_c["u_ex_i"], re_c["v_ex_i"], f_s2_c)
    assert st_c == "FP_VERIFIED" and klo_c >= f_s2_c

    # Witness B: step-dip cell (f_new < f_pub => f_step2 == f_pub)
    rp_d, re_d = find_witness(
        ((24, 12), (72, 24)), "step_dip",
        prefilter=lambda ic, A, ug, vg, fp: fp > 0,
        predicate=lambda rp, re_: 0 < re_["f_new_i"] < rp["f_pub_i"],
    )
    f_s2_d, f_pub_d, f_new_d, dip_d = step2_cell_cos_lower_bound(rp_d, re_d)
    assert dip_d is True and f_s2_d == f_pub_d and f_new_d < f_s2_d

    # Witness C: rescued shell cell (f_pub == 0 < f_new)
    rp_r, re_r = find_witness(
        ((24, 12), (72, 24)), "rescue_0+p",
        prefilter=lambda ic, A, ug, vg, fp: (not ic) and fp == 0 and A > -U,
        predicate=lambda rp, re_: rp["f_pub_i"] == 0 and re_["f_new_i"] > 0,
    )
    f_s2_r, f_pub_r, f_new_r, dip_r = step2_cell_cos_lower_bound(rp_r, re_r)
    assert f_pub_r == 0 and f_new_r > 0 and f_s2_r == f_new_r and dip_r is False
    st_r, klo_r, stu_r = certified_k3d_audit_fp_int(re_r["A_i"], re_r["u_ex_i"], re_r["v_ex_i"], f_s2_r)
    assert st_r == "FP_VERIFIED" and klo_r >= f_s2_r

    # Seven negative controls on same-cell / same-measure / hierarchy / range / forged f
    cid_r = rp_r["cell_id"]
    bad_cid = (cid_r[0], cid_r[1], cid_r[2], max(0, cid_r[3] - 1) if cid_r[3] > 0 else cid_r[3] + 1)
    neg_cases = [
        ("diff_cell_id", dict(rp_r), dict(re_r, cell_id=bad_cid)),
        ("diff_A_i", dict(rp_r), dict(re_r, A_i=rp_r["A_i"] + 1)),
        ("diff_measure", dict(rp_r), dict(re_r, rt_mass_i=rp_r["rt_mass_i"] + 1)),
        ("u_ex<u_gast", dict(rp_r), dict(re_r, u_ex_i=rp_r["u_gast_i"] - 1,
                                         f_new_i=fp_angular_3d(rp_r["A_i"], rp_r["u_gast_i"] - 1, re_r["v_ex_i"]))),
        ("v_ex>U", dict(rp_r), dict(re_r, v_ex_i=U + 1)),
        ("forged_f_pub", dict(rp_r, f_pub_i=1), dict(re_r)),
        ("forged_f_new", dict(rp_r), dict(re_r, f_new_i=f_new_r + 1)),
    ]
    for label, rp, re_ in neg_cases:
        try:
            step2_cell_cos_lower_bound(rp, re_)
            raise AssertionError(f"Negative control {label!r} NOT rejected!")
        except AssertionError as exc:
            if "NOT rejected" in str(exc):
                raise
    print(
        f"  [2b. REAL-GRID WITNESSES & 7 NEG-CTRLS PASS]\n"
        f"    core_pos  : {rp_c['cell_id']} f_pub={f_pub_c} -> f_s2={f_s2_c} <= k3d_lo={klo_c} (N={stu_c})\n"
        f"    step_dip  : {rp_d['cell_id']} f_new={f_new_d} < f_pub={f_pub_d} => f_s2={f_s2_d} (dip protected)\n"
        f"    rescue_0+p: {rp_r['cell_id']} f_pub=0 -> f_s2={f_s2_r} <= k3d_lo={klo_r} (N={stu_r})\n"
        f"    neg_ctrls : {len(neg_cases)}/{len(neg_cases)} same-cell/measure/hierarchy/range/forged REJECTED",
        flush=True,
    )
    print(f"  [STAGE 1 PASS] All pure-integer/exact-Fraction controls PASSED ({int((time.time() - t0) * 1000)} ms)!", flush=True)


# =============================================================================
# 5. Stage 2: Full Pure-Integer Step-2 Certification & Non-Credited 3-Pt Audit
# =============================================================================

def _report_stage2_summary(
    n: int, m: int, j: int,
    tot_step0: list, tot_step2_fp: list, tot_step2_full: list,
    delta_nonresc: list, mass_fp_ver: list, mass_fp_unp: list,
    cls_counts: dict,
    rescued_mass_raw: int,
    valid_rt_boxes: int, rate_tuples_checked: int, subcells_checked: int,
    step0_cells: int, step0_core_cells: int, step0_shell_cells: int,
    step2_fp_cells: int, step2_fp_core_cells: int, step2_fp_shell_cells: int,
    step2_full_cells: int,
    step_dip_cells: int, step_dip_list: list,
    rescued_cells: int, rescued_core_cells: int, rescued_shell_cells: int,
    cause_counts: dict, fp_status_counts: dict,
    fp_unproved_list: list,
    diff3pt_cells: int, diff3pt_verified: int, diff3pt_mass_raw: int, diff3pt_list: list,
    riemann_max_steps: int, first_rescued,
    f1_audit: dict,
    elapsed_ms: int, ri_range: tuple,
) -> dict:
    """
    Exact integer reporting & single-replacement verification (shared by full run & --combine).
    Verifies that every Step-0 cell's old contribution is replaced ONCE (zero double-counting,
    zero omission) and reports exact conservative rational + floored lower bounds plus
    opposite-sign F1 audit counters, conservative fallback status, and all cell differences.
    """
    fp_ver_n = fp_status_counts["FP_VERIFIED"]
    fp_unp_n = fp_status_counts["FP_UNPROVED"]
    opp_sign_rescued_cells = int(f1_audit["opp_sign_rescued_cells"])
    opp_sign_rescued_core_cells = int(f1_audit["opp_sign_rescued_core_cells"])
    opp_sign_rescued_shell_cells = int(f1_audit["opp_sign_rescued_shell_cells"])
    opp_sign_invoked_rescued_cells = int(f1_audit["opp_sign_invoked_rescued_cells"])
    opp_sign_q2_branch_calls = int(f1_audit["opp_sign_q2_branch_calls"])
    opp_sign_fp_verified_cells = int(f1_audit["opp_sign_fp_verified_cells"])
    opp_sign_fp_unproved_cells = int(f1_audit["opp_sign_fp_unproved_cells"])
    opp_sign_diff3pt_invoked_cells = int(f1_audit["opp_sign_diff3pt_invoked_cells"])
    opp_sign_f1_diff_cells = int(f1_audit["opp_sign_f1_diff_cells"])
    opp_sign_f1_status_flip_cells = int(f1_audit["opp_sign_f1_status_flip_cells"])
    opp_sign_lower_only_mismatches = int(f1_audit["opp_sign_lower_only_mismatches"])
    opp_sign_f1_diff_list = list(f1_audit["opp_sign_f1_diff_list"])

    # 1. Exact single-replacement & zero-omission/zero-double-count raw invariants (scale S * U^9):
    for b in (0, 1):
        assert tot_step0[b] >= 0 and delta_nonresc[b] >= 0 and mass_fp_ver[b] >= 0 and mass_fp_unp[b] >= 0
        assert tot_step0[b] + delta_nonresc[b] + mass_fp_ver[b] == tot_step2_fp[b], f"FP_ONLY decomp mismatch b={b}"
        assert tot_step2_fp[b] + mass_fp_unp[b] == tot_step2_full[b], f"Full raw decomp mismatch b={b}"
        assert 0 <= tot_step0[b] <= tot_step2_fp[b] <= tot_step2_full[b]
    assert mass_fp_ver[0] + mass_fp_ver[1] + mass_fp_unp[0] + mass_fp_unp[1] == rescued_mass_raw

    # 2. Exact 4-class cell partition invariants (Step-0 replaced ONCE, zero overlap):
    assert sum(cls_counts.values()) == subcells_checked
    assert cls_counts["non_rescued_pos"] == step0_cells == (step2_full_cells - rescued_cells)
    assert cls_counts["rescued_fp_ver"] == fp_ver_n and cls_counts["rescued_fp_unp"] == fp_unp_n
    assert fp_ver_n + fp_unp_n == rescued_cells
    assert step2_fp_cells == step0_cells + fp_ver_n
    assert len(step_dip_list) == step_dip_cells
    assert len(fp_unproved_list) == fp_unp_n
    assert diff3pt_verified <= diff3pt_cells == len(diff3pt_list)
    assert opp_sign_rescued_cells == opp_sign_rescued_core_cells + opp_sign_rescued_shell_cells
    assert opp_sign_invoked_rescued_cells <= opp_sign_rescued_cells <= rescued_cells
    assert opp_sign_fp_verified_cells + opp_sign_fp_unproved_cells == opp_sign_invoked_rescued_cells
    assert opp_sign_fp_unproved_cells <= fp_unp_n
    assert opp_sign_f1_status_flip_cells <= opp_sign_f1_diff_cells == len(opp_sign_f1_diff_list)
    assert opp_sign_lower_only_mismatches == 0

    # 3. Exact floor truncation at denominator 10^17:
    s0_core = tot_step0[0] * DEN17 // DEN_RAW
    s0_shell = tot_step0[1] * DEN17 // DEN_RAW
    s0_inc = (tot_step0[0] + tot_step0[1]) * DEN17 // DEN_RAW

    fp_core = tot_step2_fp[0] * DEN17 // DEN_RAW
    fp_shell = tot_step2_fp[1] * DEN17 // DEN_RAW
    fp_inc = (tot_step2_fp[0] + tot_step2_fp[1]) * DEN17 // DEN_RAW

    full_core = tot_step2_full[0] * DEN17 // DEN_RAW
    full_shell = tot_step2_full[1] * DEN17 // DEN_RAW
    full_inc = (tot_step2_full[0] + tot_step2_full[1]) * DEN17 // DEN_RAW

    dnr_core = delta_nonresc[0] * DEN17 // DEN_RAW
    dnr_shell = delta_nonresc[1] * DEN17 // DEN_RAW
    fpv_inc = (mass_fp_ver[0] + mass_fp_ver[1]) * DEN17 // DEN_RAW
    unp_inc = (mass_fp_unp[0] + mass_fp_unp[1]) * DEN17 // DEN_RAW
    rescued_mass_17 = rescued_mass_raw * DEN17 // DEN_RAW
    diff3pt_mass_17 = diff3pt_mass_raw * DEN17 // DEN_RAW

    assert 0 <= s0_core <= fp_core <= full_core
    assert 0 <= s0_shell <= fp_shell <= full_shell
    assert 0 <= s0_inc <= fp_inc <= full_inc
    assert s0_core + s0_shell <= s0_inc <= s0_core + s0_shell + 1
    assert fp_core + fp_shell <= fp_inc <= fp_core + fp_shell + 1
    assert full_core + full_shell <= full_inc <= full_core + full_shell + 1

    # Exact rational interval for FP_ONLY total (since floor(x) <= x < floor(x) + 1):
    fp_inc_hi = fp_inc + 1

    print(f"  [DOMAIN] ri={ri_range} | valid_rt_boxes={valid_rt_boxes} | rate_tuples={rate_tuples_checked} | subcells={subcells_checked} | time={elapsed_ms} ms")
    print(
        f"  [SINGLE-REPLACEMENT & LAYER INVARIANTS PASS] 4-class={cls_counts} (sum==subcells={subcells_checked}) | "
        f"old Step-0 replaced ONCE (non_rescued_pos={step0_cells}) | "
        f"order@1e17: 0 <= s0 <= fp_only <= full (core/shell/inc ALL PASS)"
    )
    print(f"  [STEP 0 BASELINE (denom=10^17, INTEGER ONLY)]")
    print(f"    cells       : {step0_cells} (core={step0_core_cells}, shell={step0_shell_cells}, step_dips={step_dip_cells})")
    print(f"    core_floor  : {s0_core} / 10^17 | shell_floor : {s0_shell} / 10^17 | inc_floor : {s0_inc} / 10^17")

    if (n, m, j) == (72, 44, 24) and ri_range == (1, n):
        assert step0_cells == PUB_GAIN3_72["cells"], f"52471 cells diff: {step0_cells}"
        assert s0_core == PUB_GAIN3_72["core_floor"]
        assert s0_shell == PUB_GAIN3_72["shell_floor"]
        assert s0_inc == PUB_GAIN3_72["increment_floor"]
        print(
            f"    [vs PUBLIC gain3.json EXACT ZERO-DIFF PASS] cells={step0_cells}==52471 | "
            f"diff(core,shell,inc)=(0, 0, 0)"
        )

    print(f"  [CERTIFIED CONSERVATIVE FP_ONLY LOWER BOUND (EXCLUDES ALL UNPROVED & 3-PT-DIFF CELLS)]")
    print(f"    cells       : {step2_fp_cells} (core={step2_fp_core_cells}, shell={step2_fp_shell_cells}; Step0={step0_cells} + fp_verified={fp_ver_n}/{rescued_cells}; excluded_unproved={fp_unp_n})")
    print(f"    core_floor  : {fp_core} / 10^17 | shell_floor : {fp_shell} / 10^17 | inc_floor : {fp_inc} / 10^17")
    print(f"    exact_bound : [{fp_inc} / 10^17, {fp_inc_hi} / 10^17)  (conservative floor = {fp_inc} / 10^17)")
    print(
        f"    delta vs Step0 (exact int @10^17) : "
        f"core={fp_core - s0_core:+d} | shell={fp_shell - s0_shell:+d} | inc={fp_inc - s0_inc:+d} "
        f"(non_resc_deltas=({dnr_core},{dnr_shell}) + fp_ver_resc={fpv_inc}; excluded_unp={unp_inc})"
    )

    if (n, m, j) == (72, 44, 24) and ri_range == (1, n):
        # Strict single-replacement rational comparisons against upstream public baselines ONLY:
        #   - Replaces upstream gain3.json (11402912939705 / 10^17) ONCE (never added on top);
        #   - Compares conservatively against the UPPER endpoint PUB_ARB_72_INC_HI_F of gain_arb.log.txt
        #     (constructed purely from verbatim decimal center +/- radius strings in exact Fraction arithmetic);
        #   - Does NOT fabricate a combined C_113b constant without verified upstream base provenance.
        fp_lo_f = Fraction(fp_inc, DEN17)
        fp_hi_f = Fraction(fp_inc_hi, DEN17)
        gain3_hi_f = Fraction(PUB_GAIN3_72["increment_floor"], DEN17)
        d_gain3 = fp_inc - PUB_GAIN3_72["increment_floor"]
        d_arb_cons_f = fp_lo_f - PUB_ARB_72_INC_HI_F
        d_arb_opt_f = fp_hi_f - PUB_ARB_72_INC_LO_F
        assert d_gain3 > 0 and d_arb_cons_f > 0 and d_arb_opt_f >= d_arb_cons_f
        scale38 = 10 ** 38
        scale21 = 10 ** 21
        d_arb_cons_17 = (d_arb_cons_f.numerator * DEN17) // d_arb_cons_f.denominator
        d_arb_opt_17 = ceil_div(d_arb_opt_f.numerator * DEN17, d_arb_opt_f.denominator)
        d_arb_cons_38 = (d_arb_cons_f.numerator * scale38) // d_arb_cons_f.denominator
        d_arb_opt_38 = ceil_div(d_arb_opt_f.numerator * scale38, d_arb_opt_f.denominator)
        arb_inc_17_lo = (PUB_ARB_72_INC_LO_F.numerator * DEN17) // PUB_ARB_72_INC_LO_F.denominator
        arb_inc_17_hi = ceil_div(PUB_ARB_72_INC_HI_F.numerator * DEN17, PUB_ARB_72_INC_HI_F.denominator)
        assert d_arb_cons_17 > 0 and d_arb_cons_38 > 0
        assert d_arb_cons_17 * scale21 <= d_arb_cons_38 < (d_arb_cons_17 + 1) * scale21
        assert (d_arb_opt_17 - 1) * scale21 < d_arb_opt_38 <= d_arb_opt_17 * scale21
        print(
            f"    [SINGLE-REPLACEMENT COMPARISON vs UPSTREAM PUBLIC RATIONAL BASELINES (72x44x24, ZERO HP)]\n"
            f"      vs gain3.json   ({PUB_GAIN3_72['increment_floor']}/10^17): replace ONCE => net_gain = {d_gain3:+d} / 10^17\n"
            f"      vs gain_arb.log ([{arb_inc_17_lo},{arb_inc_17_hi}]/10^17, exact Fraction parsed from decimal +/- rad): replace ONCE =>\n"
            f"        conservative (vs upper end): >= {d_arb_cons_17:+d} / 10^17 (exact >= {d_arb_cons_38} / 10^38)\n"
            f"        full rational interval     : [{d_arb_cons_17:+d}, {d_arb_opt_17:+d}] / 10^17 ([{d_arb_cons_38}, {d_arb_opt_38}] / 10^38)\n"
            f"      NOTE: Full C_113b combination requires verified upstream rational base (excluding old d=3 increment ONCE)."
        )

    print(f"  [STEP-DIP PROTECTION AUDIT (f_new < f_pub => f_step2 = max(f_pub, f_new) = f_pub)]")
    print(f"    step_dip_cells = {step_dip_cells} (zero regression: every dip cell retains f_pub > f_new)")
    for rec in step_dip_list[:15]:
        cid, A0, ug, ue, vg, ve, fp0, fn0 = rec
        print(f"      STEP_DIP cell={cid} A={A0} u:{ug}->{ue} v:{vg}->{ve} | f_new={fn0} < f_pub={fp0} => kept f_s2={fp0}")
    if len(step_dip_list) > 15:
        print(f"      ... ({len(step_dip_list) - 15} more step-dip cells persisted in JSON)")

    print(f"  [RESCUED-CELL INDEPENDENT FP_TABLE RIEMANN K_3D AUDIT]")
    print(
        f"    rescued={rescued_cells} (core={rescued_core_cells}, shell={rescued_shell_cells}) | "
        f"status={fp_status_counts} | causes={cause_counts} | max_N={riemann_max_steps} | "
        f"rescued_mass={rescued_mass_17}/10^17 (verified={fpv_inc}, excluded_unp={unp_inc})"
    )
    if first_rescued is not None:
        cid, cause, A0, ug, ue, vg, ve, fs2, klo, stu, wi0 = first_rescued
        print(f"    first_rescued: cell={cid} cause={cause} A={A0} u:{ug}->{ue} v:{vg}->{ve} f_s2={fs2} <= fp_lo={klo} (N={stu})")
    if fp_unproved_list:
        print(f"    [EXCLUDED FP_UNPROVED CELLS ({len(fp_unproved_list)} cells reverted to public 0; NEVER credited in FP_ONLY)]")
        for rec in fp_unproved_list:
            cid, A0, ug, ue, vg, ve, fp0, fn0, fs2, fplo, fstu, l0, h0, r0, R0, t0_, T0_, tm2 = rec
            print(
                f"      EXCLUDED cell={cid} | l={l0} h={h0} r={r0} R={R0} t={t0_} T={T0_} | "
                f"A={A0} u:{ug}->{ue} v:{vg}->{ve} | f_pub={fp0} f_new={fn0} f_s2={fs2} | "
                f"fp_lo={fplo}(N={fstu}) | excluded_mass@1e17={tm2 * DEN17 // DEN_RAW}"
            )

    print(f"  [NON-CREDITED DIAGNOSTIC: 3-POINT (u_env,v_env) DIFFERENCE LOCATOR (EXCLUDED FROM FP_ONLY)]")
    print(
        f"    diff3pt_cells={diff3pt_cells} (fp_table_verified={diff3pt_verified}/{diff3pt_cells}, "
        f"unverified={diff3pt_cells - diff3pt_verified}) | extra_mass@1e17={diff3pt_mass_17} (NOT added to FP_ONLY!)"
    )
    for rec in diff3pt_list[:25]:
        cid, is_c, A0, ug, uenv, ue, vg, venv, ve, fp0, fenv, fn0, klo3, st3, stu3, tm3 = rec
        print(
            f"      DIFF3PT cell={cid} core={is_c} st={st3}(N={stu3}) | A={A0} "
            f"u:{ug}/{uenv}/{ue} v:{vg}/{venv}/{ve} | f(pub/env/ex)=({fp0},{fenv},{fn0}) | "
            f"fp_lo_3pt={klo3} | extra@1e17={tm3 * DEN17 // DEN_RAW}"
        )
    if len(diff3pt_list) > 25:
        print(f"      ... ({len(diff3pt_list) - 25} more 3-pt diff cells persisted in JSON)")

    unverified_diff3pt_cells = diff3pt_cells - diff3pt_verified
    conservative_fallback = {
        "mode": "FP_ONLY",
        "reverted_rescued_cells": fp_unp_n,
        "reverted_mass_17": unp_inc,
        "excluded_diff3pt_all_cells": diff3pt_cells,
        "excluded_diff3pt_unverified_cells": unverified_diff3pt_cells,
        "excluded_diff3pt_all_extra_mass_17": diff3pt_mass_17,
        "total_excluded_extra_cells": fp_unp_n + diff3pt_cells,
        "fp_only_vs_full_core_diff": fp_core - full_core,
        "fp_only_vs_full_shell_diff": fp_shell - full_shell,
        "fp_only_vs_full_inc_diff": fp_inc - full_inc,
        "fp_only_equals_full": (fp_core == full_core and fp_shell == full_shell and fp_inc == full_inc),
    }
    f1_audit_report = {
        "opp_sign_rescued_cells": opp_sign_rescued_cells,
        "opp_sign_rescued_core_cells": opp_sign_rescued_core_cells,
        "opp_sign_rescued_shell_cells": opp_sign_rescued_shell_cells,
        "opp_sign_invoked_rescued_cells": opp_sign_invoked_rescued_cells,
        "opp_sign_q2_branch_calls": opp_sign_q2_branch_calls,
        "opp_sign_fp_verified_cells": opp_sign_fp_verified_cells,
        "opp_sign_fp_unproved_cells": opp_sign_fp_unproved_cells,
        "opp_sign_diff3pt_invoked_cells": opp_sign_diff3pt_invoked_cells,
        "opp_sign_f1_diff_cells": opp_sign_f1_diff_cells,
        "opp_sign_f1_status_flip_cells": opp_sign_f1_status_flip_cells,
        "opp_sign_lower_only_mismatches": opp_sign_lower_only_mismatches,
        "final_failed_cells": fp_unp_n,
        "conservative_fallback": conservative_fallback,
        "opp_sign_f1_diff_list": [list(x) for x in opp_sign_f1_diff_list],
    }

    print(f"  [F1 OPPOSITE-SIGN AUDIT, CONSERVATIVE FALLBACK & DIFF REPORT]")
    print(
        f"    opp_sign_rescued={opp_sign_rescued_cells} (core={opp_sign_rescued_core_cells}, shell={opp_sign_rescued_shell_cells}) | "
        f"opp_sign_branch_invoked_rescued={opp_sign_invoked_rescued_cells} "
        f"(q2_opp_calls={opp_sign_q2_branch_calls}, ver={opp_sign_fp_verified_cells}, unproved={opp_sign_fp_unproved_cells}) | "
        f"opp_sign_diff3pt_invoked={opp_sign_diff3pt_invoked_cells}"
    )
    print(
        f"    final_failed_cells={fp_unp_n} | conservative_fallback=FP_ONLY "
        f"(unproved_reverted={fp_unp_n}, reverted_mass={unp_inc}/10^17; "
        f"excluded_diff3pt_all={diff3pt_cells} [unverified={unverified_diff3pt_cells}], "
        f"excluded_diff3pt_all_extra_mass={diff3pt_mass_17}/10^17; "
        f"total_excluded_extra={fp_unp_n + diff3pt_cells} [unproved={fp_unp_n} + diff3pt_all={diff3pt_cells}]; "
        f"FP_ONLY-full=(core:{fp_core - full_core:+d}, shell:{fp_shell - full_shell:+d}, inc:{fp_inc - full_inc:+d}), "
        f"fp_only_equals_full={conservative_fallback['fp_only_equals_full']})"
    )
    print(
        f"    lower_only_vs_full_mismatches={opp_sign_lower_only_mismatches} | "
        f"f1_diff_cells={opp_sign_f1_diff_cells} (status_flips={opp_sign_f1_status_flip_cells})"
    )
    if opp_sign_f1_diff_list:
        print(f"    [ALL F1 OPPOSITE-SIGN DIFFERENCES (FIXED vs PRE-FIX LEGACY SHADOW, {len(opp_sign_f1_diff_list)} cells; DIFF3PT mass is full term3, NOT incremental term3-term2)]")
        for rec in opp_sign_f1_diff_list:
            tag, cid, is_c, A0, uu, vv, f_tgt, ocalls, fst0, flo0, fstu0, lst0, llo0, lstu0, tm_d = rec
            print(
                f"      F1_DIFF[{tag}] cell={cid} core={is_c} opp_calls={ocalls} | A={A0} u={uu} v={vv} target_f={f_tgt} | "
                f"FIXED=({fst0}, fp_lo={flo0}, N={fstu0}) vs LEGACY_F1=({lst0}, fp_lo={llo0}, N={lstu0}) | "
                f"delta_lo(legacy-fixed)={llo0 - flo0:+d} | total_mass@1e17={tm_d * DEN17 // DEN_RAW}"
            )
    else:
        print("    [ALL F1 OPPOSITE-SIGN DIFFERENCES]: NONE (0 cells differed in status, fp_lo, or N)")

    return {
        "grid": [n, m, j],
        "ri_range": list(ri_range),
        "raw_tot_step0": [int(tot_step0[0]), int(tot_step0[1])],
        "raw_tot_step2_fp_only": [int(tot_step2_fp[0]), int(tot_step2_fp[1])],
        "raw_tot_step2_full": [int(tot_step2_full[0]), int(tot_step2_full[1])],
        "raw_delta_nonresc": [int(delta_nonresc[0]), int(delta_nonresc[1])],
        "raw_mass_fp_ver": [int(mass_fp_ver[0]), int(mass_fp_ver[1])],
        "raw_mass_fp_unp": [int(mass_fp_unp[0]), int(mass_fp_unp[1])],
        "cls_counts": cls_counts,
        "raw_rescued_mass": int(rescued_mass_raw),
        "valid_rt_boxes": valid_rt_boxes,
        "rate_tuples_checked": rate_tuples_checked,
        "subcells_checked": subcells_checked,
        "step0_cells": step0_cells,
        "step0_core_cells": step0_core_cells,
        "step0_shell_cells": step0_shell_cells,
        "step0_core": s0_core,
        "step0_shell": s0_shell,
        "step0_inc": s0_inc,
        "step2_fp_only_cells": step2_fp_cells,
        "step2_fp_only_core_cells": step2_fp_core_cells,
        "step2_fp_only_shell_cells": step2_fp_shell_cells,
        "step2_full_cells": step2_full_cells,
        "step2_fp_only_core": fp_core,
        "step2_fp_only_shell": fp_shell,
        "step2_fp_only_inc": fp_inc,
        "step2_full_core": full_core,
        "step2_full_shell": full_shell,
        "step2_full_inc": full_inc,
        "rescued_mass_17": rescued_mass_17,
        "step_dip_cells": step_dip_cells,
        "step_dip_list": [list(x) for x in step_dip_list],
        "step2_rescued": rescued_cells,
        "rescued_core_cells": rescued_core_cells,
        "rescued_shell_cells": rescued_shell_cells,
        "cause_counts": cause_counts,
        "fp_status_counts": fp_status_counts,
        "fp_unproved_list": [list(x) for x in fp_unproved_list],
        "diff3pt_cells": diff3pt_cells,
        "diff3pt_verified": diff3pt_verified,
        "raw_diff3pt_mass": int(diff3pt_mass_raw),
        "diff3pt_mass_17": diff3pt_mass_17,
        "diff3pt_list": [list(x) for x in diff3pt_list],
        "riemann_max_steps": riemann_max_steps,
        "first_rescued": list(first_rescued) if first_rescued is not None else None,
        "f1_opp_sign_audit": f1_audit_report,
        "elapsed_ms": elapsed_ms,
    }


def run_stage2_grid(n: int, m: int, j: int, ri_start: int = 1, ri_end: int = None) -> dict:
    """
    Pure-integer Step-0 + Step-2 grid scan (d=3, simple=False, G4 disabled, ZERO HP).
    Verifies per-cell partial order & single replacement on every subcell, strictly excludes
    unproved rescued cells from FP_ONLY, and runs a strictly non-credited 3-point diagnostic
    to locate all difference cells where the intermediate B-clamped envelope exceeds max(f_pub, f_new).
    """
    if ri_end is None:
        ri_end = n
    assert 1 <= ri_start < ri_end <= n
    ri_range = (ri_start, ri_end)
    t0 = time.time()
    print("=" * 78)
    print(f"STAGE 2 GRID {n}x{m}x{j} ri=[{ri_start},{ri_end}) (PURE INTEGER FP_TABLE ONLY, G4 DISABLED)")
    print("=" * 78)

    tot_step0 = [0, 0]
    tot_step2_fp = [0, 0]
    tot_step2_full = [0, 0]
    delta_nonresc = [0, 0]
    mass_fp_ver = [0, 0]
    mass_fp_unp = [0, 0]
    cls_counts = {"zero": 0, "non_rescued_pos": 0, "rescued_fp_ver": 0, "rescued_fp_unp": 0}
    step0_cells = step0_core_cells = step0_shell_cells = 0
    step2_fp_cells = step2_fp_core_cells = step2_fp_shell_cells = 0
    step2_full_cells = 0
    step_dip_cells = 0
    step_dip_list = []
    rescued_cells = rescued_core_cells = rescued_shell_cells = 0
    rescued_mass_raw = 0
    cause_counts = {"bound_trunc_nonpos_sum": 0, "cosine_rescue_from_zero_K": 0}
    fp_status_counts = {"FP_VERIFIED": 0, "FP_UNPROVED": 0}
    fp_unproved_list = []
    diff3pt_cells = diff3pt_verified = diff3pt_mass_raw = 0
    diff3pt_list = []
    riemann_max_steps = 0
    first_rescued = None
    opp_sign_rescued_cells = opp_sign_rescued_core_cells = opp_sign_rescued_shell_cells = 0
    opp_sign_invoked_rescued_cells = opp_sign_q2_branch_calls = 0
    opp_sign_fp_verified_cells = opp_sign_fp_unproved_cells = 0
    opp_sign_diff3pt_invoked_cells = 0
    opp_sign_f1_diff_cells = opp_sign_f1_status_flip_cells = 0
    opp_sign_lower_only_mismatches = 0
    opp_sign_f1_diff_list = []

    valid_rt_boxes = rate_tuples_checked = subcells_checked = 0

    for ri in range(ri_start, ri_end):
        r_i = ri * U // n
        R_i = (ri + 1) * U // n
        r_vol = (R_i ** 3) - (r_i ** 3)
        for ti in range(n):
            t_i = 2 * U * (ti * ti) // (n * n)
            T_i = 2 * U * ((ti + 1) * (ti + 1)) // (n * n)
            a_i, c_i, x_i, X_i, XL, XH, ZL, ZH = fp_parameters(3, r_i, R_i, t_i, T_i)
            C_i, B_i = XL[0], XL[1]
            if B_i <= U:
                continue
            valid_rt_boxes += 1
            Z_i = min(2 * c_i * U, (100 + a_i) * U - a_i * r_i) + 200 * T_i
            C_xh, B_xh, A_xh = XH
            v_xh, e_xh = X_i, X_i - a_i * R_i
            C_zh, B_zh, A_zh = ZH
            v_zh, e_zh = Z_i, Z_i - a_i * U
            assert B_xh >= B_i and B_zh >= B_i

            table = fp_shells(R_i, c_i, XL, XH, ZL, ZH, m)
            rates = fp_shape(table)
            rate_tuples_checked += len(rates)
            rt_mass_i = r_vol * (T_i - t_i)
            assert rt_mass_i > 0

            subcells = fp_radius_cells(B_i, C_i, j)
            for idx, (l_i, h_i, is_core) in enumerate(subcells):
                if l_i >= h_i:
                    continue
                subcells_checked += 1
                assert B_i >= h_i and B_zh >= B_i >= h_i

                q_i = 0
                if not is_core:
                    k_i = min(
                        h_i,
                        max(
                            0,
                            ceil_div(200 * h_i - x_i, 2 * c_i),
                            ceil_div(100 * h_i - x_i + a_i * r_i, a_i),
                        ),
                    )
                    q_i = ceil_div((k_i ** 3) * 11, 16 * U2)

                ey_i = max(0, A_xh(l_i) - l_i)
                ez_i = max(0, A_zh(l_i) - l_i)
                u_gast_i = (r_i * U) // (2 * h_i) - ceil_div(ey_i * (2 * l_i + ey_i) * U, 2 * l_i * r_i)
                v_gast_i = U2 // (2 * h_i) - ceil_div(ez_i * (2 * l_i + ez_i), 2 * l_i)
                req_i = U + max(0, ceil_div(X_i - max((200 - 2 * c_i) * l_i, (100 - a_i) * l_i + a_i * r_i), 200))
                A_i = (r_i * r_i + U2 - req_i * req_i) // (2 * r_i)

                u_ex_i, _, _ = exact_min_cos_continuous_int(l_i, h_i, r_i, v_xh, e_xh, C_xh, B_xh, A_fn_ref=A_xh)
                v_ex_i, _, _ = exact_min_cos_continuous_int(l_i, h_i, U, v_zh, e_zh, C_zh, B_zh, A_fn_ref=A_zh)

                dvol_i = (h_i ** 3) - (l_i ** 3)
                assert dvol_i > 0
                cell_id = (ri, ti, is_core, idx)
                base = {
                    "cell_id": cell_id,
                    "l_i": l_i, "h_i": h_i, "r_i": r_i, "R_i": R_i, "t_i": t_i, "T_i": T_i,
                    "A_i": A_i, "dvol_i": dvol_i, "rt_mass_i": rt_mass_i,
                }
                rec_pub = dict(base, u_gast_i=u_gast_i, v_gast_i=v_gast_i)
                rec_ex = dict(base, u_ex_i=u_ex_i, v_ex_i=v_ex_i)
                f_step2, f_pub_i, f_new_i, had_dip = step2_cell_cos_lower_bound(rec_pub, rec_ex)

                b = int(not is_core)
                w_i = None
                term0 = 0
                term2 = 0
                if f_pub_i > 0:
                    w_i = fp_moment(rates, q_i)
                    assert w_i > 0
                    term0 = UNIT_3D * rt_mass_i * dvol_i * f_pub_i * w_i
                    tot_step0[b] += term0
                    step0_cells += 1
                    if is_core:
                        step0_core_cells += 1
                    else:
                        step0_shell_cells += 1
                    if had_dip:
                        step_dip_cells += 1
                        step_dip_list.append((cell_id, A_i, u_gast_i, u_ex_i, v_gast_i, v_ex_i, f_pub_i, f_new_i))

                if f_step2 == 0:
                    assert f_pub_i == 0 and term0 == 0
                    cls_counts["zero"] += 1
                else:
                    if w_i is None:
                        w_i = fp_moment(rates, q_i)
                        assert w_i > 0
                    term2 = UNIT_3D * rt_mass_i * dvol_i * f_step2 * w_i
                    tot_step2_full[b] += term2
                    step2_full_cells += 1

                    if f_pub_i > 0:
                        cls_counts["non_rescued_pos"] += 1
                        term2_fp = term2
                        delta_nonresc[b] += (term2 - term0)
                        assert 0 < term0 <= term2_fp == term2, f"Non-rescued partial order failed at {cell_id}"
                        tot_step2_fp[b] += term2_fp
                        step2_fp_cells += 1
                        if is_core:
                            step2_fp_core_cells += 1
                        else:
                            step2_fp_shell_cells += 1
                    else:
                        assert term0 == 0
                        rescued_cells += 1
                        if is_core:
                            rescued_core_cells += 1
                        else:
                            rescued_shell_cells += 1
                        rescued_mass_raw += term2
                        u_g_cl = max(-U, min(U, u_gast_i))
                        v_g_cl = max(-U, min(U, v_gast_i))
                        u_e_cl = max(-U, min(U, u_ex_i))
                        v_e_cl = max(-U, min(U, v_ex_i))
                        cause = "bound_trunc_nonpos_sum" if (u_g_cl + v_g_cl <= 0 and u_e_cl + v_e_cl > 0) else "cosine_rescue_from_zero_K"
                        cause_counts[cause] += 1

                        opp_hits = [0]
                        _, u_t_sorted, u_u_sorted = sorted(max(-U, min(U, x)) for x in (A_i, u_ex_i, v_ex_i))
                        if u_t_sorted < 0 < u_u_sorted:
                            opp_sign_rescued_cells += 1
                            if is_core:
                                opp_sign_rescued_core_cells += 1
                            else:
                                opp_sign_rescued_shell_cells += 1
                        fst, fp_lo, fp_stu = certified_k3d_audit_fp_int(A_i, u_ex_i, v_ex_i, f_step2, _opp_hits=opp_hits)
                        fp_status_counts[fst] += 1
                        riemann_max_steps = max(riemann_max_steps, fp_stu)
                        if opp_hits[0] > 0:
                            opp_sign_invoked_rescued_cells += 1
                            opp_sign_q2_branch_calls += opp_hits[0]
                            if fst == "FP_VERIFIED":
                                opp_sign_fp_verified_cells += 1
                            else:
                                opp_sign_fp_unproved_cells += 1
                            opp_sign_lower_only_mismatches += _check_lower_only_consistency_k3d(
                                A_i, u_ex_i, v_ex_i, fp_stu
                            )
                            leg_st, leg_lo, leg_stu = _diag_legacy_f1_k3d_audit_fp_int(A_i, u_ex_i, v_ex_i, f_step2)
                            if fst != leg_st or fp_lo != leg_lo or fp_stu != leg_stu:
                                opp_sign_f1_diff_cells += 1
                                if fst != leg_st:
                                    opp_sign_f1_status_flip_cells += 1
                                opp_sign_f1_diff_list.append((
                                    "RESCUED", cell_id, is_core, A_i, u_ex_i, v_ex_i, f_step2,
                                    opp_hits[0], fst, fp_lo, fp_stu, leg_st, leg_lo, leg_stu, term2,
                                ))
                        if fst == "FP_VERIFIED":
                            assert fp_lo >= f_step2
                            cls_counts["rescued_fp_ver"] += 1
                            term2_fp = term2
                            mass_fp_ver[b] += term2
                            tot_step2_fp[b] += term2_fp
                            step2_fp_cells += 1
                            if is_core:
                                step2_fp_core_cells += 1
                            else:
                                step2_fp_shell_cells += 1
                        else:
                            cls_counts["rescued_fp_unp"] += 1
                            term2_fp = 0  # STRICTLY EXCLUDED (reverted to proved public value 0)!
                            mass_fp_unp[b] += term2
                            fp_unproved_list.append((
                                cell_id, A_i, u_gast_i, u_ex_i, v_gast_i, v_ex_i,
                                f_pub_i, f_new_i, f_step2, fp_lo, fp_stu,
                                l_i, h_i, r_i, R_i, t_i, T_i, term2,
                            ))
                        assert term0 == 0 <= term2_fp <= term2
                        if first_rescued is None:
                            first_rescued = (
                                cell_id, cause, A_i, u_gast_i, u_ex_i,
                                v_gast_i, v_ex_i, f_step2, fp_lo, fp_stu, w_i,
                            )

                # Strictly non-credited diagnostic: check intermediate B-clamped envelope (u_env, v_env)
                # on EVERY zero/dip/rescued-candidate subcell to locate all 3-point difference cells.
                if f_pub_i == 0 or had_dip:
                    u_env_i = b_clamped_env_cos_int(l_i, h_i, r_i, ey_i, B_xh)
                    v_env_i = b_clamped_env_cos_int(l_i, h_i, U, ez_i, B_zh)
                    assert u_gast_i <= u_env_i <= u_ex_i and v_gast_i <= v_env_i <= v_ex_i, (
                        f"3-pt hierarchy failed at {cell_id}: u=({u_gast_i},{u_env_i},{u_ex_i}), v=({v_gast_i},{v_env_i},{v_ex_i})"
                    )
                    f_env_i = fp_angular_3d(A_i, u_env_i, v_env_i)
                    if f_env_i > f_step2:
                        if w_i is None:
                            w_i = fp_moment(rates, q_i)
                            assert w_i > 0
                        diff3pt_cells += 1
                        term3 = UNIT_3D * rt_mass_i * dvol_i * f_env_i * w_i
                        diff3pt_mass_raw += term3 - term2
                        opp_hits3 = [0]
                        st3, klo3, stu3 = certified_k3d_audit_fp_int(A_i, u_env_i, v_env_i, f_env_i, _opp_hits=opp_hits3)
                        if opp_hits3[0] > 0:
                            opp_sign_diff3pt_invoked_cells += 1
                            opp_sign_q2_branch_calls += opp_hits3[0]
                            opp_sign_lower_only_mismatches += _check_lower_only_consistency_k3d(
                                A_i, u_env_i, v_env_i, stu3
                            )
                            leg_st3, leg_lo3, leg_stu3 = _diag_legacy_f1_k3d_audit_fp_int(A_i, u_env_i, v_env_i, f_env_i)
                            if st3 != leg_st3 or klo3 != leg_lo3 or stu3 != leg_stu3:
                                opp_sign_f1_diff_cells += 1
                                if st3 != leg_st3:
                                    opp_sign_f1_status_flip_cells += 1
                                opp_sign_f1_diff_list.append((
                                    "DIFF3PT", cell_id, is_core, A_i, u_env_i, v_env_i, f_env_i,
                                    opp_hits3[0], st3, klo3, stu3, leg_st3, leg_lo3, leg_stu3, term3,
                                ))
                        if st3 == "FP_VERIFIED":
                            diff3pt_verified += 1
                        diff3pt_list.append((
                            cell_id, is_core, A_i, u_gast_i, u_env_i, u_ex_i,
                            v_gast_i, v_env_i, v_ex_i, f_pub_i, f_env_i, f_new_i,
                            klo3, st3, stu3, term3,
                        ))

    elapsed_ms = int((time.time() - t0) * 1000)
    f1_audit = {
        "opp_sign_rescued_cells": opp_sign_rescued_cells,
        "opp_sign_rescued_core_cells": opp_sign_rescued_core_cells,
        "opp_sign_rescued_shell_cells": opp_sign_rescued_shell_cells,
        "opp_sign_invoked_rescued_cells": opp_sign_invoked_rescued_cells,
        "opp_sign_q2_branch_calls": opp_sign_q2_branch_calls,
        "opp_sign_fp_verified_cells": opp_sign_fp_verified_cells,
        "opp_sign_fp_unproved_cells": opp_sign_fp_unproved_cells,
        "opp_sign_diff3pt_invoked_cells": opp_sign_diff3pt_invoked_cells,
        "opp_sign_f1_diff_cells": opp_sign_f1_diff_cells,
        "opp_sign_f1_status_flip_cells": opp_sign_f1_status_flip_cells,
        "opp_sign_lower_only_mismatches": opp_sign_lower_only_mismatches,
        "opp_sign_f1_diff_list": opp_sign_f1_diff_list,
    }
    return _report_stage2_summary(
        n=n, m=m, j=j,
        tot_step0=tot_step0, tot_step2_fp=tot_step2_fp, tot_step2_full=tot_step2_full,
        delta_nonresc=delta_nonresc, mass_fp_ver=mass_fp_ver, mass_fp_unp=mass_fp_unp,
        cls_counts=cls_counts, rescued_mass_raw=rescued_mass_raw,
        valid_rt_boxes=valid_rt_boxes, rate_tuples_checked=rate_tuples_checked,
        subcells_checked=subcells_checked,
        step0_cells=step0_cells, step0_core_cells=step0_core_cells, step0_shell_cells=step0_shell_cells,
        step2_fp_cells=step2_fp_cells, step2_fp_core_cells=step2_fp_core_cells,
        step2_fp_shell_cells=step2_fp_shell_cells, step2_full_cells=step2_full_cells,
        step_dip_cells=step_dip_cells, step_dip_list=step_dip_list,
        rescued_cells=rescued_cells, rescued_core_cells=rescued_core_cells,
        rescued_shell_cells=rescued_shell_cells, cause_counts=cause_counts,
        fp_status_counts=fp_status_counts, fp_unproved_list=fp_unproved_list,
        diff3pt_cells=diff3pt_cells, diff3pt_verified=diff3pt_verified,
        diff3pt_mass_raw=diff3pt_mass_raw, diff3pt_list=diff3pt_list,
        riemann_max_steps=riemann_max_steps, first_rescued=first_rescued,
        f1_audit=f1_audit,
        elapsed_ms=elapsed_ms, ri_range=ri_range,
    )


def combine_stage2_slices(paths: list) -> dict:
    """Verifiably combines non-overlapping [ri_start, ri_end) slice JSONs covering [1, n)."""
    t0 = time.time()
    recs = []
    for p in paths:
        with open(p, "r", encoding="utf-8") as fh:
            recs.append(json.load(fh))
    assert recs, "No slice files given to --combine"
    grid0 = tuple(recs[0]["grid"])
    assert all(tuple(r["grid"]) == grid0 for r in recs)
    n, m, j = grid0
    recs.sort(key=lambda r: (r["ri_range"][0], r["ri_range"][1]))

    cursor = 1
    tot_step0 = [0, 0]
    tot_step2_fp = [0, 0]
    tot_step2_full = [0, 0]
    delta_nonresc = [0, 0]
    mass_fp_ver = [0, 0]
    mass_fp_unp = [0, 0]
    cls_counts = {"zero": 0, "non_rescued_pos": 0, "rescued_fp_ver": 0, "rescued_fp_unp": 0}
    rescued_mass_raw = 0
    valid_rt_boxes = rate_tuples_checked = subcells_checked = 0
    step0_cells = step0_core_cells = step0_shell_cells = 0
    step2_fp_cells = step2_fp_core_cells = step2_fp_shell_cells = step2_full_cells = 0
    step_dip_cells = 0
    step_dip_list = []
    rescued_cells = rescued_core_cells = rescued_shell_cells = 0
    cause_counts = {"bound_trunc_nonpos_sum": 0, "cosine_rescue_from_zero_K": 0}
    fp_status_counts = {"FP_VERIFIED": 0, "FP_UNPROVED": 0}
    fp_unproved_list = []
    diff3pt_cells = diff3pt_verified = diff3pt_mass_raw = 0
    diff3pt_list = []
    riemann_max_steps = 0
    first_rescued = None
    opp_sign_rescued_cells = opp_sign_rescued_core_cells = opp_sign_rescued_shell_cells = 0
    opp_sign_invoked_rescued_cells = opp_sign_q2_branch_calls = 0
    opp_sign_fp_verified_cells = opp_sign_fp_unproved_cells = 0
    opp_sign_diff3pt_invoked_cells = 0
    opp_sign_f1_diff_cells = opp_sign_f1_status_flip_cells = 0
    opp_sign_lower_only_mismatches = 0
    opp_sign_f1_diff_list = []
    total_slice_ms = 0

    for r in recs:
        a, b = r["ri_range"]
        assert a == cursor and a < b <= n, f"Slice coverage gap/overlap at {cursor} vs [{a},{b})"
        cursor = b
        tot_step0[0] += int(r["raw_tot_step0"][0])
        tot_step0[1] += int(r["raw_tot_step0"][1])
        tot_step2_fp[0] += int(r["raw_tot_step2_fp_only"][0])
        tot_step2_fp[1] += int(r["raw_tot_step2_fp_only"][1])
        tot_step2_full[0] += int(r["raw_tot_step2_full"][0])
        tot_step2_full[1] += int(r["raw_tot_step2_full"][1])
        delta_nonresc[0] += int(r["raw_delta_nonresc"][0])
        delta_nonresc[1] += int(r["raw_delta_nonresc"][1])
        mass_fp_ver[0] += int(r["raw_mass_fp_ver"][0])
        mass_fp_ver[1] += int(r["raw_mass_fp_ver"][1])
        mass_fp_unp[0] += int(r["raw_mass_fp_unp"][0])
        mass_fp_unp[1] += int(r["raw_mass_fp_unp"][1])
        for k_cls, v_cls in r["cls_counts"].items():
            cls_counts[k_cls] = cls_counts.get(k_cls, 0) + int(v_cls)
        rescued_mass_raw += int(r["raw_rescued_mass"])
        valid_rt_boxes += int(r["valid_rt_boxes"])
        rate_tuples_checked += int(r["rate_tuples_checked"])
        subcells_checked += int(r["subcells_checked"])
        step0_cells += int(r["step0_cells"])
        step0_core_cells += int(r["step0_core_cells"])
        step0_shell_cells += int(r["step0_shell_cells"])
        step2_fp_cells += int(r["step2_fp_only_cells"])
        step2_fp_core_cells += int(r["step2_fp_only_core_cells"])
        step2_fp_shell_cells += int(r["step2_fp_only_shell_cells"])
        step2_full_cells += int(r["step2_full_cells"])
        step_dip_cells += int(r["step_dip_cells"])
        step_dip_list.extend(tuple(x) for x in r.get("step_dip_list", []))
        rescued_cells += int(r["step2_rescued"])
        rescued_core_cells += int(r["rescued_core_cells"])
        rescued_shell_cells += int(r["rescued_shell_cells"])
        for k_c, v_c in r["cause_counts"].items():
            cause_counts[k_c] = cause_counts.get(k_c, 0) + int(v_c)
        for k_f, v_f in r["fp_status_counts"].items():
            fp_status_counts[k_f] = fp_status_counts.get(k_f, 0) + int(v_f)
        fp_unproved_list.extend(tuple(x) for x in r.get("fp_unproved_list", []))
        diff3pt_cells += int(r["diff3pt_cells"])
        diff3pt_verified += int(r["diff3pt_verified"])
        diff3pt_mass_raw += int(r["raw_diff3pt_mass"])
        diff3pt_list.extend(tuple(x) for x in r.get("diff3pt_list", []))
        riemann_max_steps = max(riemann_max_steps, int(r["riemann_max_steps"]))
        if first_rescued is None and r["first_rescued"] is not None:
            first_rescued = tuple(r["first_rescued"])
        assert "f1_opp_sign_audit" in r, f"Slice ri={r['ri_range']} missing f1_opp_sign_audit; recompute slices with fixed verifier"
        fa = r["f1_opp_sign_audit"]
        opp_sign_rescued_cells += int(fa["opp_sign_rescued_cells"])
        opp_sign_rescued_core_cells += int(fa["opp_sign_rescued_core_cells"])
        opp_sign_rescued_shell_cells += int(fa["opp_sign_rescued_shell_cells"])
        opp_sign_invoked_rescued_cells += int(fa["opp_sign_invoked_rescued_cells"])
        opp_sign_q2_branch_calls += int(fa["opp_sign_q2_branch_calls"])
        opp_sign_fp_verified_cells += int(fa["opp_sign_fp_verified_cells"])
        opp_sign_fp_unproved_cells += int(fa["opp_sign_fp_unproved_cells"])
        opp_sign_diff3pt_invoked_cells += int(fa["opp_sign_diff3pt_invoked_cells"])
        opp_sign_f1_diff_cells += int(fa["opp_sign_f1_diff_cells"])
        opp_sign_f1_status_flip_cells += int(fa["opp_sign_f1_status_flip_cells"])
        opp_sign_lower_only_mismatches += int(fa["opp_sign_lower_only_mismatches"])
        opp_sign_f1_diff_list.extend(tuple(x) for x in fa.get("opp_sign_f1_diff_list", []))
        total_slice_ms += int(r["elapsed_ms"])

    assert cursor == n, f"Incomplete slice coverage: ended at {cursor} != {n}"
    print("=" * 78)
    print(f"VERIFIED NON-OVERLAPPING COMBINE {n}x{m}x{j} ({len(recs)} slices covering [1,{n}))")
    print("=" * 78)
    f1_audit = {
        "opp_sign_rescued_cells": opp_sign_rescued_cells,
        "opp_sign_rescued_core_cells": opp_sign_rescued_core_cells,
        "opp_sign_rescued_shell_cells": opp_sign_rescued_shell_cells,
        "opp_sign_invoked_rescued_cells": opp_sign_invoked_rescued_cells,
        "opp_sign_q2_branch_calls": opp_sign_q2_branch_calls,
        "opp_sign_fp_verified_cells": opp_sign_fp_verified_cells,
        "opp_sign_fp_unproved_cells": opp_sign_fp_unproved_cells,
        "opp_sign_diff3pt_invoked_cells": opp_sign_diff3pt_invoked_cells,
        "opp_sign_f1_diff_cells": opp_sign_f1_diff_cells,
        "opp_sign_f1_status_flip_cells": opp_sign_f1_status_flip_cells,
        "opp_sign_lower_only_mismatches": opp_sign_lower_only_mismatches,
        "opp_sign_f1_diff_list": opp_sign_f1_diff_list,
    }
    res = _report_stage2_summary(
        n=n, m=m, j=j,
        tot_step0=tot_step0, tot_step2_fp=tot_step2_fp, tot_step2_full=tot_step2_full,
        delta_nonresc=delta_nonresc, mass_fp_ver=mass_fp_ver, mass_fp_unp=mass_fp_unp,
        cls_counts=cls_counts, rescued_mass_raw=rescued_mass_raw,
        valid_rt_boxes=valid_rt_boxes, rate_tuples_checked=rate_tuples_checked,
        subcells_checked=subcells_checked,
        step0_cells=step0_cells, step0_core_cells=step0_core_cells, step0_shell_cells=step0_shell_cells,
        step2_fp_cells=step2_fp_cells, step2_fp_core_cells=step2_fp_core_cells,
        step2_fp_shell_cells=step2_fp_shell_cells, step2_full_cells=step2_full_cells,
        step_dip_cells=step_dip_cells, step_dip_list=step_dip_list,
        rescued_cells=rescued_cells, rescued_core_cells=rescued_core_cells,
        rescued_shell_cells=rescued_shell_cells, cause_counts=cause_counts,
        fp_status_counts=fp_status_counts, fp_unproved_list=fp_unproved_list,
        diff3pt_cells=diff3pt_cells, diff3pt_verified=diff3pt_verified,
        diff3pt_mass_raw=diff3pt_mass_raw, diff3pt_list=diff3pt_list,
        riemann_max_steps=riemann_max_steps, first_rescued=first_rescued,
        f1_audit=f1_audit,
        elapsed_ms=total_slice_ms + int((time.time() - t0) * 1000), ri_range=(1, n),
    )
    return res


def main():
    parser = argparse.ArgumentParser(description="Primary pure-integer Step-2 verifier (ZERO HP, ZERO floats)")
    parser.add_argument("--stage1-only", action="store_true")
    parser.add_argument("--only", type=str, default="", help="Single grid e.g. 24,18,12 or 72,44,24")
    parser.add_argument("--ri-slice", nargs=2, type=int, metavar=("START", "END"), default=None)
    parser.add_argument("--out", type=str, default="")
    parser.add_argument("--combine", nargs="+", default=None)
    args = parser.parse_args()

    t_all = time.time()
    run_stage1_controls()
    if args.stage1_only:
        return

    if args.combine:
        res = combine_stage2_slices(args.combine)
        fa_c = res["f1_opp_sign_audit"]
        print("=" * 78)
        print(
            f"COMBINE PASS {tuple(res['grid'])}: Step0={res['step0_cells']} ({res['step0_inc']}/10^17) | "
            f"FP_ONLY={res['step2_fp_only_cells']} core={res['step2_fp_only_core']} shell={res['step2_fp_only_shell']} "
            f"inc={res['step2_fp_only_inc']}/10^17 | status={res['fp_status_counts']} | dips={res['step_dip_cells']} | "
            f"opp_resc={fa_c['opp_sign_invoked_rescued_cells']}/{fa_c['opp_sign_rescued_cells']} "
            f"(f1_diff={fa_c['opp_sign_f1_diff_cells']}, flip={fa_c['opp_sign_f1_status_flip_cells']}) | "
            f"diff3pt_diag={res['diff3pt_cells']}(ver={res['diff3pt_verified']}, +{res['diff3pt_mass_17']}/10^17 NOT credited) | "
            f"total={int((time.time() - t_all) * 1000)} ms"
        )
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
        res = run_stage2_grid(n, m, j, ri_start=ri_s, ri_end=ri_e)
        if args.out:
            with open(args.out, "w", encoding="utf-8") as fh:
                json.dump(res, fh, sort_keys=True)
        results.append(res)

    print("=" * 78)
    print(f"PRIMARY VERIFIER COMPLETED (ZERO FLOATS, FP_TABLE ONLY, total={int((time.time() - t_all) * 1000)} ms)")
    for res in results:
        n, m, j = res["grid"]
        fa_r = res["f1_opp_sign_audit"]
        print(
            f"  SUMMARY {n}x{m}x{j} ri={tuple(res['ri_range'])}: "
            f"Step0={res['step0_cells']} ({res['step0_inc']}/10^17) | "
            f"FP_ONLY={res['step2_fp_only_cells']} core={res['step2_fp_only_core']} shell={res['step2_fp_only_shell']} "
            f"inc={res['step2_fp_only_inc']}/10^17 | status={res['fp_status_counts']} | dips={res['step_dip_cells']} | "
            f"opp_resc={fa_r['opp_sign_invoked_rescued_cells']}/{fa_r['opp_sign_rescued_cells']} "
            f"(f1_diff={fa_r['opp_sign_f1_diff_cells']}, flip={fa_r['opp_sign_f1_status_flip_cells']}) | "
            f"diff3pt_diag={res['diff3pt_cells']}(ver={res['diff3pt_verified']}, +{res['diff3pt_mass_17']}/10^17 NOT credited)"
        )


if __name__ == "__main__":
    main()
