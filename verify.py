#!/usr/bin/env python3
"""Exact rational certification (verify.py) for the omitted 3D spatial triple tail (t > 3)."""

from fractions import Fraction

A_SLOPE, C_CAP, RHO_SPLIT, T_MIN = Fraction(3, 4), Fraction(33, 50), Fraction(43, 75), Fraction(3)
V_CBRT_HI = Fraction(1611992, 10**6)
OLD_SIX_ROWS = (
    Fraction(295906131043824700035515456254582515, 10**36),
    Fraction(5876154062101819825632453598370865, 10**37),
    Fraction(365378453744824, 10**17),
    Fraction(4672329682254, 10**17),
    Fraction(23355079657075266, 10**23),
    Fraction(6312840180031, 10**17),
)
OLD_SIX_SUM = Fraction(3002576162369025427707387016144196015, 10**37)

def _req(cond, msg):
    if not cond: raise ValueError(msg)

def _atan_bounds(num, den, pairs):
    x = Fraction(num, den)
    x2, power, total, lo, hi = x * x, x, Fraction(0), Fraction(0), Fraction(1)
    for k in range(2 * pairs):
        total = total + power / (2 * k + 1) if k % 2 == 0 else total - power / (2 * k + 1)
        hi, lo = (total, lo) if k % 2 == 0 else (hi, total)
        power = power * x2
    _req(lo < hi, "atan")
    return lo, hi

def _verify_v_cbrt_upper(v_cbrt, pi_hi):
    _req(isinstance(v_cbrt, Fraction) and v_cbrt > 0, "v_cbrt type")
    _req(3 * (v_cbrt ** 3) >= 4 * pi_hi, "4*pi/3 scale")

def _verify_e_upper(e_cand):
    # e = sum_{k=0}^{12} 1/k! + sum_{k=13}^inf 1/k! < partial + 14/(13*13!).
    _req(isinstance(e_cand, Fraction), "e type")
    partial, term = Fraction(1), Fraction(1)
    for k in range(1, 13):
        term = term / k
        partial = partial + term
    tail = Fraction(14, 13) * (term / 13)
    _req(e_cand >= partial + tail, "e_upper")
    _req(partial > Fraction(2718281828, 10**9) and partial + tail < Fraction(2718281829, 10**9), "e range")
    return partial, partial + tail

def _R_orig(rho, t):
    y_val = min(C_CAP, (1 + A_SLOPE - A_SLOPE * rho) / 2)
    return Fraction(50, 17) * (y_val + t) + 1 + rho

def _verify_piecewise_eta(p1, q1, p2, q2):
    _req((1 + A_SLOPE - A_SLOPE * RHO_SPLIT) / 2 == C_CAP, "branch")
    for r1 in (Fraction(0), Fraction(1, 2), RHO_SPLIT):
        _req(_R_orig(r1, T_MIN) == p1 + q1 * r1, "R1")
    for r2 in (RHO_SPLIT, Fraction(4, 5), Fraction(1)):
        _req(_R_orig(r2, T_MIN) == p2 + q2 * r2, "R2")
    _req(_R_orig(RHO_SPLIT, T_MIN) == Fraction(15731, 1275), "join")
    _req(_R_orig(Fraction(1), T_MIN) == Fraction(209, 17), "rho=1")

def _check_tail_regime(rho, t):
    _req(isinstance(rho, Fraction) and isinstance(t, Fraction), "types")
    _req(Fraction(0) < rho < Fraction(1) and t > T_MIN, "domain")
    y_val = min(C_CAP, (1 + A_SLOPE - A_SLOPE * rho) / 2)
    sigma = 1 - rho / 2 - y_val
    _req(t - sigma > 0, "t - sigma")
    mx, mz = rho / 2 + (t - sigma), y_val + t
    bx, bz = 2 * mx - A_SLOPE * rho, 2 * mz - A_SLOPE
    b_x = max(max(Fraction(1), 2 * mx), min(mx / (1 - C_CAP), bx / (1 - A_SLOPE)))
    b_z = max(max(Fraction(1), 2 * mz), min(mz / (1 - C_CAP), bz / (1 - A_SLOPE)))
    _req(b_x == Fraction(50, 17) * (y_val + t - 1 + rho), "Bx")
    _req(b_z == Fraction(50, 17) * (y_val + t) and 0 < b_x < b_z, "Bz")

def _poly_integral(p, q, rho_a, rho_b, flip_c1=False):
    _req(q != 0 and rho_a < rho_b, "params")
    ua, ub = p + q * rho_a, p + q * rho_b
    _req(ua > 0 and ub > 0, "denom")
    r, s = -p / q, Fraction(1) / q
    c0, c1 = 6 * r**2 + 3 * r**3, 12 * r * s + 9 * r**2 * s
    if flip_c1: c1 = -c1
    c2, c3 = 6 * s**2 + 9 * r * s**2, 3 * s**3
    for tr in (Fraction(0), Fraction(1), Fraction(-1), Fraction(2)):
        u = p + q * tr
        _req(c0 + c1 * u + c2 * u**2 + c3 * u**3 == 6 * tr**2 + 3 * tr**3, "poly")
    def anti(u): return -c0 / (5 * u**5) - c1 / (4 * u**4) - c2 / (3 * u**3) - c3 / (2 * u**2)
    val = (anti(ub) - anti(ua)) / q
    _req(val > 0, "sign")
    return val

def _riemann_bracket(p, q, rho_a, rho_b, bins=64):
    step = (rho_b - rho_a) / bins
    lo, hi = Fraction(0), Fraction(0)
    for i in range(bins):
        xa, xb = rho_a + i * step, rho_a + (i + 1) * step
        da, db = p + q * xa, p + q * xb
        d_min, d_max = (da, db) if da <= db else (db, da)
        lo = lo + step * (6 * xa**2 + 3 * xa**3) / (d_max**6)
        hi = hi + step * (6 * xb**2 + 3 * xb**3) / (d_min**6)
    return lo, hi

def _verify_tail_gain_and_floors(old_sum, tail_lo):
    _req(isinstance(old_sum, Fraction) and isinstance(tail_lo, Fraction), "gain types")
    _req(old_sum > 0 and tail_lo > 0, "gain")
    new_total = old_sum + tail_lo
    sc17, sc12 = 10**17, 10**12
    tl17 = (tail_lo.numerator * sc17) // tail_lo.denominator
    tl12 = (tail_lo.numerator * sc12) // tail_lo.denominator
    fl17 = (new_total.numerator * sc17) // new_total.denominator
    fl12 = (new_total.numerator * sc12) // new_total.denominator
    _req(Fraction(tl12, sc12) <= Fraction(tl17, sc17) <= tail_lo, "tail floor")
    _req(Fraction(fl12, sc12) <= Fraction(fl17, sc17) <= new_total, "total floor")
    _req(Fraction(fl12, sc12) > old_sum, "floor12")
    return new_total, tl17, tl12, fl17, fl12

def _expect_err(fn):
    try: fn()
    except ValueError: return 1
    raise ValueError("negative control was not rejected")

def main():
    old_sum = sum(OLD_SIX_ROWS, Fraction(0))
    _req(old_sum == OLD_SIX_SUM, "six-row sum")
    a_lo, a_hi = _atan_bounds(1, 5, 10)
    b_lo, b_hi = _atan_bounds(1, 239, 4)
    pi_hi = 16 * a_hi - 4 * b_lo
    _req(Fraction(3) < 16 * a_lo - 4 * b_hi < pi_hi < Fraction(22, 7), "pi")
    _verify_v_cbrt_upper(V_CBRT_HI, pi_hi)

    e_partial = Fraction(1)
    term = Fraction(1)
    for k in range(1, 13):
        term = term / k
        e_partial = e_partial + term
    e_hi = e_partial + Fraction(14, 13) * (term / 13)
    e_lo, e_hi_chk = _verify_e_upper(e_hi)
    _req(e_hi == e_hi_chk, "e_hi")
    g73_lo = Fraction(2, 15) + Fraction(2) / e_hi + Fraction(9) / (e_hi ** 8)

    p1, q1, p2, q2 = Fraction(200, 17), Fraction(1), Fraction(843, 68), Fraction(-7, 68)
    _verify_piecewise_eta(p1, q1, p2, q2)
    j1, j2 = _poly_integral(p1, q1, Fraction(0), RHO_SPLIT), _poly_integral(p2, q2, RHO_SPLIT, Fraction(1))
    j1_lo, j1_hi = _riemann_bracket(p1, q1, Fraction(0), RHO_SPLIT)
    j2_lo, j2_hi = _riemann_bracket(p2, q2, RHO_SPLIT, Fraction(1))
    _req(j1_lo < j1 < j1_hi and j2_lo < j2 < j2_hi, "Riemann")

    tail_lo = g73_lo * (Fraction(17, 300) / (4 * V_CBRT_HI)) * (j1 + j2)
    new_total, tl17, tl12, fl17, fl12 = _verify_tail_gain_and_floors(old_sum, tail_lo)

    for rho_s in (Fraction(1, 1000), RHO_SPLIT, Fraction(999, 1000)):
        _check_tail_regime(rho_s, Fraction(3001, 1000))
    _check_tail_regime(Fraction(1, 2), Fraction(100))

    bad_cases = (
        lambda: _check_tail_regime(Fraction(1, 2), Fraction(3)),
        lambda: _check_tail_regime(Fraction(1, 2), Fraction(1, 10)),
        lambda: _check_tail_regime(Fraction(0), Fraction(4)),
        lambda: _check_tail_regime(Fraction(1), Fraction(4)),
        lambda: _verify_v_cbrt_upper(Fraction(1611991, 10**6), pi_hi),
        lambda: _verify_e_upper(e_lo),
        lambda: _verify_e_upper(e_lo + Fraction(1, 10**12)),
        lambda: _verify_e_upper(Fraction(2718, 1000)),
        lambda: _verify_piecewise_eta(Fraction(199, 17), q1, p2, q2),
        lambda: _verify_piecewise_eta(p1, q1, p2, Fraction(-8, 68)),
        lambda: _poly_integral(p2, q2, RHO_SPLIT, Fraction(1), True),
        lambda: _poly_integral(p1, Fraction(0), Fraction(0), RHO_SPLIT),
        lambda: _verify_tail_gain_and_floors(old_sum, Fraction(0)),
        lambda: _verify_tail_gain_and_floors(old_sum, Fraction(-1, 10**9)),
        lambda: _verify_tail_gain_and_floors(old_sum, Fraction(1, 10**20)),
    )
    nc_count = sum(_expect_err(fn) for fn in bad_cases)

    sc17, sc12 = 10**17, 10**12
    print(f"OLD_SIX_SUM: {old_sum.numerator}/{old_sum.denominator}")
    print(f"GAMMA_73_LOWER: {g73_lo.numerator}/{g73_lo.denominator}")
    print(f"TAIL_LOWER_EXACT: {tail_lo.numerator}/{tail_lo.denominator}")
    print(f"TAIL_LOWER_FLOOR17: 0.{tl17:017d}")
    print(f"TAIL_LOWER_FLOOR12: 0.{tl12:012d}")
    print(f"NEW_TOTAL_FLOOR17: {fl17 // sc17}.{fl17 % sc17:017d}")
    print(f"NEW_TOTAL_FLOOR12: {fl12 // sc12}.{fl12 % sc12:012d}")
    print(f"NEGATIVE_CONTROLS_REJECTED: {nc_count}/{len(bad_cases)}")
    print("STATUS: PASS")

if __name__ == "__main__":
    main()
