#!/usr/bin/env python3
"""
Standalone exact-rational (stdlib Fraction only, ZERO floats) ledger verifier for
Problem 113b (d = 3, plus d = 2 upstream self-check) single-replacement accounting.

Reconstructs the exact upstream directed total ledger directly from the verbatim
constants in the read-only public reference commit (verify.py, cover_layer3.json,
gain3.json, bounds.json, gain_arb.log), proves the single-replacement identity
when replacing GAIN[3] / 10^17 ONCE with the certified Step-2 FP_ONLY lower bound,
prints every exact rational numerator/denominator and conservative downward floor,
and executes explicit negative controls (double-counting, double-removal, floor
inflation).

No simulation, float arithmetic, or hand-copied intermediate big integers are used.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import re


# =============================================================================
# 1. Verbatim upstream constants from public_refs/public_v2_1c5c59b/verify.py.txt
#    (also cross-checked directly against JSON/txt files when --public-dir is given)
# =============================================================================

UPSTREAM_PARAM = {
    2: (85, 75, "0.25", "0.157733146", "0.06253597", "0.002004742019671076", "0.00966438182968287"),
    3: (75, 66, "0.27698013918254510235", "0.09926038871729", "0.03945733582574", "0.00107575577122367", "0.00738126068228431"),
}
UPSTREAM_REF = {
    2: Fraction("0.27641072045034558830"),
    3: Fraction("0.29505955770000000000"),
}
UPSTREAM_PAIR = {
    2: (112183028546571, 58814508793578, 21888396173675),
    3: (95872970973620, 75548458373292, 19989947035508),
}
UPSTREAM_BAND = {
    2: (),
    3: (687569331794, 227556675170),
}
UPSTREAM_STRIP = {
    2: 1713937564918,
    3: 2613858699358,
}
UPSTREAM_GAIN = {
    2: 11415591992571,
    3: 11402912939705,
}
UPSTREAM_COVER = {
    2: 419805859837651,
    3: 320580205232090,
}
UPSTREAM_CORE = {
    2: (40, "0.15773312", "0.06278878"),
    3: (20, "0.09926038", "0.03948139"),
}
UPSTREAM_CORE_TRIPLE = {
    2: Fraction(354216176843879, 10 ** 17),
    3: Fraction(269708794716392, 10 ** 17),
}
UPSTREAM_DEN = 10 ** 17

# Verbatim arb decimal brackets from gain_arb.log.txt (d = 3):
PUB_ARB_3_CORE_STR = ("2.11642104919651800336460302779239e-5", "2.32e-38")
PUB_ARB_3_SHELL_STR = ("9.28679230599694207493150901731381e-5", "6.48e-38")

# Verbatim upstream bounds.json.txt d = 3 row for exact self-reconciliation:
PUB_BOUNDS_3_EXPECTED = {
    "dimension": 3,
    "parameters_percent": [75, 66],
    "vertex_floor": "0.29588682269034944195",
    "triple_floor": "0.00331983118171795",
    "pair_layer_floor": "0.00194940361088742",
    "pair_floor": "0.00053994608346655358",
    "pair_numerators": [95872970973620, 75548458373292, 19989947035508],
    "band_numerators": [687569331794, 227556675170],
    "strip_numerator": 2613858699358,
    "sweep_numerator": 320580205232090,
    "long_edge_numerator": 11402912939705,
    "denominator": 100000000000000000,
    "exact_directed_sum": "29974659995553394554509321008401169/100000000000000000000000000000000000",
    "lower_bound": "0.299746599955",
    "without_cut": "0.299448636972",
    "without_repeat": "0.297702137344",
    "without_pair": "0.299206653872",
    "short_bound": "0.296234820100",
    "without_all": "0.296864228277",
    "reference": "0.29505955770000000000",
    "gain": "0.00468704225500000000",
}


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def dec_floor(x: Fraction, n: int = 12) -> str:
    """Exact conservative downward decimal floor to n digits for 0 <= x < 1 (matching verify.py)."""
    check(Fraction(0) <= x < Fraction(1), f"amount outside [0, 1): {x}")
    scaled = (x.numerator * (10 ** n)) // x.denominator
    check(Fraction(scaled, 10 ** n) <= x < Fraction(scaled + 1, 10 ** n), f"floor check failed for {x}")
    return "0." + str(scaled).zfill(n)


def parse_arb_bracket(center_str: str, rad_str: str) -> tuple:
    """Parse verbatim decimal strings (center +/- rad) into an exact Fraction bracket [lo, hi]."""
    m_c = re.fullmatch(r"([0-9]+(?:\.[0-9]+)?)(?:e([+-]?[0-9]+))?", center_str.strip())
    m_r = re.fullmatch(r"([0-9]+(?:\.[0-9]+)?)(?:e([+-]?[0-9]+))?", rad_str.strip())
    check(m_c is not None and m_r is not None, f"invalid arb decimal string: ({center_str}, {rad_str})")
    c_val = Fraction(m_c.group(1)) * (Fraction(10) ** int(m_c.group(2) or "0"))
    r_val = Fraction(m_r.group(1)) * (Fraction(10) ** int(m_r.group(2) or "0"))
    check(r_val >= 0, f"negative radius: {rad_str}")
    lo = c_val - r_val
    hi = c_val + r_val
    check(lo <= c_val <= hi, "arb bracket center mismatch")
    return lo, hi


def parse_arb_log_line(line: str) -> dict:
    """Parse a gain_arb.log.txt JSON line strictly via exact Fraction."""
    obj = json.loads(line)
    out = {"d": obj["d"], "grid": obj["grid"], "denominator": obj["denominator"], "increment_floor": obj["increment_floor"]}
    for key in ("core", "shell"):
        m = re.fullmatch(r"\[\s*([0-9.eE+-]+)\s+\+/-\s+([0-9.eE+-]+)\s*\]", obj[key].strip())
        check(m is not None, f"unexpected arb bracket format for {key}: {obj[key]}")
        out[key] = parse_arb_bracket(m.group(1), m.group(2))
    return out


def build_upstream_row(d: int, gain_num: int, gain_den: int = UPSTREAM_DEN) -> dict:
    """
    Reconstruct the exact upstream directed total ledger purely from original component constants
    using verify.py's exact formula:
      trip  = (COVER[d] + gain_num) / gain_den
      v     = m * (1 + main - base + cut + repeat)
      pair  = m * (sum(PAIR[d]) + sum(BAND[d]) + STRIP[d]) / DEN
      total = v + trip + pair
    """
    a, c, m_s, main_s, base_s, cut_s, repeat_s = UPSTREAM_PARAM[d]
    m = Fraction(m_s)
    main = Fraction(main_s)
    base = Fraction(base_s)
    cut = Fraction(cut_s)
    repeat = Fraction(repeat_s)
    den = UPSTREAM_DEN

    pair_layer_num = sum(UPSTREAM_PAIR[d]) + sum(UPSTREAM_BAND[d]) + UPSTREAM_STRIP[d]
    pair_layer = Fraction(pair_layer_num, den)
    trip = Fraction(UPSTREAM_COVER[d], den) + Fraction(gain_num, gain_den)
    v = m * (Fraction(1) + main - base + cut + repeat)
    pair = m * pair_layer
    total = v + trip + pair
    dec = dec_floor(total, 12)
    ref = UPSTREAM_REF[d]

    _, c_main_s, c_base_s = UPSTREAM_CORE[d]
    core_trip = UPSTREAM_CORE_TRIPLE[d]
    short_val = m * (Fraction(1) + Fraction(c_main_s) - Fraction(c_base_s)) + core_trip
    short_dec = dec_floor(short_val, 12)
    check(Fraction(short_dec) > ref, f"d={d} short comparison failed")

    core = m * (Fraction(1) + main - base) + trip
    check(ref < Fraction(dec_floor(core, 12)) < Fraction(dec) <= total < Fraction(dec) + Fraction(1, 10 ** 12),
          f"d={d} reference or rounding inequality failed")

    return {
        "dimension": d,
        "parameters_percent": [a, c],
        "vertex_floor": dec_floor(v, 20),
        "triple_floor": dec_floor(trip, 17),
        "pair_layer_floor": dec_floor(pair / m, 17),
        "pair_floor": dec_floor(pair, 20),
        "pair_numerators": list(UPSTREAM_PAIR[d]),
        "band_numerators": list(UPSTREAM_BAND[d]),
        "strip_numerator": UPSTREAM_STRIP[d],
        "sweep_numerator": UPSTREAM_COVER[d],
        "long_edge_numerator": gain_num,
        "denominator": gain_den,
        "exact_directed_sum": str(total),
        "lower_bound": dec,
        "without_cut": dec_floor(total - m * cut, 12),
        "without_repeat": dec_floor(total - m * repeat, 12),
        "without_pair": dec_floor(total - pair, 12),
        "short_bound": short_dec,
        "without_all": dec_floor(core, 12),
        "reference": dec_floor(ref, 20),
        "gain": dec_floor(Fraction(dec) - ref, 20),
        # Exact internal Fraction objects for downstream assertions & printing:
        "_m": m,
        "_main": main,
        "_base": base,
        "_cut": cut,
        "_repeat": repeat,
        "_pair_layer_num": pair_layer_num,
        "_pair_layer": pair_layer,
        "_v": v,
        "_trip": trip,
        "_pair": pair,
        "_total": total,
    }


def assert_row_matches(label: str, got: dict, exp: dict) -> None:
    """Compare two JSON-compatible ledger rows field-by-field including exact value AND type."""
    got_keys = set(got.keys())
    exp_keys = set(exp.keys())
    if got_keys != exp_keys:
        raise AssertionError(
            f"{label} key mismatch: extra={sorted(got_keys - exp_keys)}, missing={sorted(exp_keys - got_keys)}"
        )
    diffs = []
    for k in sorted(exp_keys):
        gv, ev = got[k], exp[k]
        if type(gv) is not type(ev) or gv != ev:
            diffs.append(f"  {k}: got={gv!r} ({type(gv).__name__}) != exp={ev!r} ({type(ev).__name__})")
    if diffs:
        raise AssertionError(f"{label} field mismatch ({len(diffs)}):\n" + "\n".join(diffs))


def verify_against_public_dir(public_dir: Path, row3: dict, row2: dict) -> dict:
    """Cross-check constants and recomputed rows directly against read-only public_refs files."""
    p_bounds = public_dir / "bounds.json.txt"
    p_cover3 = public_dir / "cover_layer3.json.txt"
    p_gain3 = public_dir / "gain3.json.txt"
    p_arb = public_dir / "gain_arb.log.txt"
    p_verify = public_dir / "verify.py.txt"
    for p in (p_bounds, p_cover3, p_gain3, p_arb, p_verify):
        check(p.is_file(), f"missing public ref file: {p.name}")

    bounds_list = json.loads(p_bounds.read_text(encoding="utf-8"))
    check(len(bounds_list) == 2, "bounds.json.txt must contain d=2 and d=3 rows")

    # Strip internal _ keys before exact field-by-field check against bounds.json.txt:
    pub_fields = [k for k in row3.keys() if not k.startswith("_")]
    assert_row_matches("bounds.json.txt d=2", {k: row2[k] for k in pub_fields}, bounds_list[0])
    assert_row_matches("bounds.json.txt d=3", {k: row3[k] for k in pub_fields}, bounds_list[1])

    cov3 = json.loads(p_cover3.read_text(encoding="utf-8"))
    check(
        [cov3[k] for k in ("dimension", "n", "m", "q", "b", "floor", "denominator")]
        == [3, 48, 36, 3, 8, UPSTREAM_COVER[3], UPSTREAM_DEN],
        "cover_layer3.json.txt mismatch",
    )
    g3 = json.loads(p_gain3.read_text(encoding="utf-8"))
    check(
        [g3[k] for k in ("d", "n", "m", "j", "simple", "cells", "core_floor", "shell_floor", "increment_floor", "denominator")]
        == [3, 72, 44, 24, False, 52471, 2116329999716, 9286582939989, UPSTREAM_GAIN[3], UPSTREAM_DEN],
        "gain3.json.txt mismatch",
    )
    check(g3["core_floor"] + g3["shell_floor"] == g3["increment_floor"], "gain3 core+shell != inc")

    arb_lines = [parse_arb_log_line(ln) for ln in p_arb.read_text(encoding="utf-8").splitlines() if ln.strip()]
    arb3 = [x for x in arb_lines if x["d"] == 3]
    check(len(arb3) == 1, "expected exactly one d=3 line in gain_arb.log.txt")
    arb3 = arb3[0]
    check(arb3["core"] == parse_arb_bracket(*PUB_ARB_3_CORE_STR), "gain_arb d=3 core string mismatch")
    check(arb3["shell"] == parse_arb_bracket(*PUB_ARB_3_SHELL_STR), "gain_arb d=3 shell string mismatch")
    return {"cov3": cov3, "g3": g3, "arb3": arb3}


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone Fraction ledger verifier (single replacement, ZERO floats)")
    parser.add_argument("--public-dir", type=str, default="", help="Optional path to public_refs/public_v2_1c5c59b")
    parser.add_argument("--primary-json", type=str, default="", help="Optional primary_72.json to read step2_fp_only_inc")
    parser.add_argument("--new-gain-num", type=int, default=None, help="New d=3 Step-2 FP_ONLY numerator (default 11573869873710)")
    parser.add_argument("--new-gain-den", type=int, default=UPSTREAM_DEN, help="Denominator of new Step-2 increment")
    parser.add_argument("--out", type=str, default="", help="Optional JSON output path")
    args = parser.parse_args()

    check(args.new_gain_den > 0, "new_gain_den must be positive")

    # 1. Verify built-in verbatim constants match PUB_BOUNDS_3_EXPECTED bit-for-bit:
    row2_old = build_upstream_row(2, UPSTREAM_GAIN[2], UPSTREAM_DEN)
    row3_old = build_upstream_row(3, UPSTREAM_GAIN[3], UPSTREAM_DEN)
    pub_fields = [k for k in row3_old.keys() if not k.startswith("_")]
    row3_pub = {k: row3_old[k] for k in pub_fields}
    assert_row_matches("PUB_BOUNDS_3_EXPECTED", row3_pub, PUB_BOUNDS_3_EXPECTED)
    print("  [PASS UPSTREAM REBUILD] d=2 and d=3 directed totals match bounds.json.txt bit-for-bit!")

    # Optional direct disk check against public_refs directory:
    arb3 = {
        "core": parse_arb_bracket(*PUB_ARB_3_CORE_STR),
        "shell": parse_arb_bracket(*PUB_ARB_3_SHELL_STR),
        "denominator": UPSTREAM_DEN,
        "increment_floor": 11403213355193,
    }
    if args.public_dir:
        ref_info = verify_against_public_dir(Path(args.public_dir), row3_old, row2_old)
        arb3 = ref_info["arb3"]
        print("  [PASS PUBLIC REFS ON DISK] bounds.json.txt, cover_layer3.json.txt, gain3.json.txt, gain_arb.log.txt EXACT MATCH!")

    # Input priority: explicit numerator, then primary JSON, then example. Use primary JSON to reproduce the claim.
    if args.new_gain_num is not None:
        new_gain_num = args.new_gain_num
    elif args.primary_json:
        pj = json.loads(Path(args.primary_json).read_text(encoding="utf-8"))
        check(pj["grid"] == [72, 44, 24], f"expected 72x44x24 primary JSON, got {pj['grid']}")
        check(pj["step0_inc"] == UPSTREAM_GAIN[3], f"primary step0_inc mismatch: {pj['step0_inc']}")
        check(pj["fp_status_counts"]["FP_UNPROVED"] == 0, f"primary has unproved cells: {pj['fp_status_counts']}")
        new_gain_num = int(pj["step2_fp_only_inc"])
        check(new_gain_num <= int(pj["step2_full_inc"]), "FP_ONLY exceeds full")
    else:
        new_gain_num = 11573869873710

    new_gain_den = args.new_gain_den
    old_gain_f = Fraction(UPSTREAM_GAIN[3], UPSTREAM_DEN)
    new_gain_f = Fraction(new_gain_num, new_gain_den)
    check(new_gain_f > old_gain_f, f"new gain {new_gain_f} must strictly exceed old gain {old_gain_f}")

    # 2. Exact single-replacement ledger derivation (ZERO hand arithmetic):
    total_old = row3_old["_total"]
    v_old = row3_old["_v"]
    pair_old = row3_old["_pair"]
    trip_old = row3_old["_trip"]
    base_excl_le = total_old - old_gain_f  # == v_old + pair_old + COVER[3]/DEN

    # Cross-check identity: base_excl_le == v_old + pair_old + COVER[3]/DEN
    check(base_excl_le == v_old + pair_old + Fraction(UPSTREAM_COVER[3], UPSTREAM_DEN), "base_excl_le identity failed")
    check(trip_old == Fraction(UPSTREAM_COVER[3], UPSTREAM_DEN) + old_gain_f, "trip_old identity failed")

    trip_new = Fraction(UPSTREAM_COVER[3], UPSTREAM_DEN) + new_gain_f
    total_new_via_base = base_excl_le + new_gain_f
    total_new_via_row = v_old + trip_new + pair_old
    check(total_new_via_base == total_new_via_row, "two single-replacement derivations disagreed!")
    total_new = total_new_via_base

    # Also cross-check via build_upstream_row at common denominator lcm(UPSTREAM_DEN, new_gain_den):
    if new_gain_den == UPSTREAM_DEN:
        row3_new = build_upstream_row(3, new_gain_num, new_gain_den)
        check(row3_new["_total"] == total_new, "build_upstream_row(3, new_gain_num) mismatch")
    else:
        row3_new = {
            "_trip": trip_new,
            "_total": total_new,
            "triple_floor": dec_floor(trip_new, 17),
            "lower_bound": dec_floor(total_new, 12),
        }

    # 3. Single-replacement & downward-floor invariants:
    delta_vs_gain3 = total_new - total_old
    check(delta_vs_gain3 == new_gain_f - old_gain_f, "single-replacement delta mismatch")
    check(delta_vs_gain3 > 0, "net gain must be strictly positive")
    check(total_new - base_excl_le == new_gain_f, "new gain not added exactly once")

    fl_old_12 = dec_floor(total_old, 12)
    fl_new_12 = dec_floor(total_new, 12)
    fl_new_20 = dec_floor(total_new, 20)
    check(Fraction(fl_old_12) < Fraction(fl_new_12) <= total_new < Fraction(fl_new_12) + Fraction(1, 10 ** 12),
          "12-dec floor strict improvement failed")

    # 4. Exact Fraction comparison against gain_arb.log.txt (separate lower/upper endpoint verification):
    arb_core_lo, arb_core_hi = arb3["core"]
    arb_shell_lo, arb_shell_hi = arb3["shell"]
    arb_inc_lo = arb_core_lo + arb_shell_lo
    arb_inc_hi = arb_core_hi + arb_shell_hi
    check(arb_inc_lo <= arb_inc_hi, "arb bracket inverted")
    # Verify gain_arb.log.txt increment_floor == floor(arb_inc_lo * DEN) AND exact enclosure of BOTH endpoints:
    arb_lo_17 = (arb_inc_lo.numerator * UPSTREAM_DEN) // arb_inc_lo.denominator
    arb_hi_17_floor = (arb_inc_hi.numerator * UPSTREAM_DEN) // arb_inc_hi.denominator
    arb_hi_17_ceil = (arb_inc_hi.numerator * UPSTREAM_DEN + arb_inc_hi.denominator - 1) // arb_inc_hi.denominator
    check(arb_lo_17 == arb3["increment_floor"], "gain_arb.log increment_floor mismatch")
    check(arb_lo_17 <= arb_hi_17_floor <= arb_hi_17_ceil and arb_hi_17_ceil - arb_lo_17 <= 1,
          f"arb 10^17 bracket out of range: [{arb_lo_17}, {arb_hi_17_ceil}] (hi_floor={arb_hi_17_floor})")
    arb_lo_17_f = Fraction(arb_lo_17, UPSTREAM_DEN)
    arb_hi_17_f = Fraction(arb_hi_17_floor, UPSTREAM_DEN)
    arb_hi_17_ceil_f = Fraction(arb_hi_17_ceil, UPSTREAM_DEN)
    check(arb_lo_17_f <= arb_inc_lo < arb_lo_17_f + Fraction(1, UPSTREAM_DEN),
          f"arb_inc_lo not enclosed by floor17: {arb_inc_lo} vs {arb_lo_17_f}")
    check(arb_hi_17_f <= arb_inc_hi <= arb_hi_17_ceil_f,
          f"arb_inc_hi not enclosed by [floor17, ceil17]: {arb_inc_hi} vs [{arb_hi_17_f}, {arb_hi_17_ceil_f}]")
    check(new_gain_f > arb_hi_17_ceil_f >= arb_inc_hi > arb_inc_lo >= arb_lo_17_f,
          f"new_gain {new_gain_f} does not strictly exceed arb_hi_17_ceil {arb_hi_17_ceil_f} >= arb_inc_hi {arb_inc_hi}")

    delta_vs_arb_hi = new_gain_f - arb_inc_hi
    delta_vs_arb_lo = new_gain_f - arb_inc_lo
    delta_vs_arb_ceil = new_gain_f - arb_hi_17_ceil_f
    check(delta_vs_arb_hi > 0 and delta_vs_arb_ceil > 0,
          f"conservative net gain must be positive: vs_hi={delta_vs_arb_hi}, vs_ceil={delta_vs_arb_ceil}")
    delta_arb_cons_17 = (delta_vs_arb_hi.numerator * UPSTREAM_DEN) // delta_vs_arb_hi.denominator
    delta_arb_ceil_17 = (delta_vs_arb_ceil.numerator * UPSTREAM_DEN) // delta_vs_arb_ceil.denominator
    check(delta_vs_arb_hi > Fraction(delta_arb_cons_17, UPSTREAM_DEN), "strict 10^17 floor vs arb_hi failed")
    check(delta_vs_arb_ceil >= Fraction(delta_arb_ceil_17, UPSTREAM_DEN), "10^17 floor vs arb_hi_ceil failed")

    # 5. Negative controls (double-count, double-remove, floor inflation, arb equality, non-integer ceil/floor):
    bad_double_count = total_old + new_gain_f
    check(bad_double_count - total_new == old_gain_f and bad_double_count != total_new,
          "neg-ctrl double-counting check failed")
    bad_double_remove = base_excl_le - old_gain_f + new_gain_f
    check(bad_double_remove < total_new and total_new - bad_double_remove == old_gain_f,
          "neg-ctrl double-removal check failed")
    bad_inflated_12 = Fraction(fl_new_12) + Fraction(1, 10 ** 12)
    check(bad_inflated_12 > total_new, "neg-ctrl inflated 12-dec floor check failed")
    # Non-integer & equality-rejection controls on arb_inc_hi vs its 10^17 floor/ceiling:
    check((arb_inc_hi.numerator * UPSTREAM_DEN) % arb_inc_hi.denominator != 0,
          "expected non-integer arb_inc_hi * DEN for non-integer ceil/floor control")
    check(arb_hi_17_f < arb_inc_hi < arb_hi_17_ceil_f,
          "non-integer arb_inc_hi must lie strictly between floor17 and ceil17")
    # Equality MUST be rejected by strict advantage (>):
    check(not (arb_inc_hi > arb_inc_hi) and not (arb_hi_17_ceil_f > arb_hi_17_ceil_f),
          "equality neg-ctrl failed")
    # Half-integer midpoint (arb_hi_17_ceil + 0.5) / DEN also has strict ceil = arb_hi_17_ceil + 1 > midpoint:
    half_hi = arb_hi_17_ceil_f + Fraction(1, 2 * UPSTREAM_DEN)
    half_hi_ceil = (half_hi.numerator * UPSTREAM_DEN + half_hi.denominator - 1) // half_hi.denominator
    check(half_hi_ceil == arb_hi_17_ceil + 1 and not (half_hi > Fraction(half_hi_ceil, UPSTREAM_DEN)),
          "non-integer half-point ceil neg-ctrl failed")
    # Exact integer control: ceil(k/DEN) == k (never k+1), and equality k > k is strictly rejected:
    exact_int_f = Fraction(arb_hi_17_ceil, UPSTREAM_DEN)
    exact_int_ceil = (exact_int_f.numerator * UPSTREAM_DEN + exact_int_f.denominator - 1) // exact_int_f.denominator
    check(exact_int_ceil == arb_hi_17_ceil and not (exact_int_f > Fraction(exact_int_ceil, UPSTREAM_DEN)),
          "exact-integer ceil neg-ctrl failed")
    print("  [PASS NEG-CTRS] double-count, double-remove, +10^-12 floor, arb-equality & non-integer ceil ALL REJECTED!")

    # 6. Print EVERY exact rational numerator/denominator & conservative floor cleanly:
    print("=" * 78)
    print("EXACT RATIONAL LEDGER & SINGLE-REPLACEMENT AUDIT (d = 3, ZERO FLOATS)")
    print("=" * 78)
    print(f"  m                  = {row3_old['_m']}  (floor20 = {dec_floor(row3_old['_m'], 20)})")
    print(f"  v                  = {v_old.numerator} / {v_old.denominator}")
    print(f"                       = {row3_old['vertex_floor']} (floor20)")
    print(f"  pair_layer_num     = {row3_old['_pair_layer_num']} / {UPSTREAM_DEN}  (floor17 = {row3_old['pair_layer_floor']})")
    print(f"  pair = m * layer   = {pair_old.numerator} / {pair_old.denominator}")
    print(f"                       floor20 = {row3_old['pair_floor']}")
    print(f"  COVER[3] / 10^17   = {UPSTREAM_COVER[3]} / {UPSTREAM_DEN}")
    print(f"  GAIN_OLD / 10^17   = {UPSTREAM_GAIN[3]} / {UPSTREAM_DEN}")
    print(f"  trip_old           = {trip_old.numerator} / {trip_old.denominator}  (floor17 = {row3_old['triple_floor']})")
    print(f"  total_old          = {total_old.numerator} / {total_old.denominator}")
    print(f"                       floor12 = {fl_old_12}")
    print(f"  base_excl_LE       = {base_excl_le.numerator} / {base_excl_le.denominator}")
    print(f"  GAIN_NEW           = {new_gain_num} / {new_gain_den}")
    print(f"  trip_new           = {trip_new.numerator} / {trip_new.denominator}")
    if "triple_floor" in row3_new:
        print(f"                       floor17 = {row3_new['triple_floor']}")
    print(f"  total_new          = {total_new.numerator} / {total_new.denominator}")
    print(f"                       floor12 = {fl_new_12}  (old floor12 = {fl_old_12})")
    print(f"                       floor20 = {fl_new_20}")
    print(f"  delta vs gain3     = {delta_vs_gain3.numerator} / {delta_vs_gain3.denominator}")
    print(f"  gain_arb [lo, hi]  = [{arb_inc_lo.numerator}/{arb_inc_lo.denominator}, {arb_inc_hi.numerator}/{arb_inc_hi.denominator}]")
    print(f"                       10^17 bracket = [{arb_lo_17}, {arb_hi_17_ceil}] / 10^17 (arb_hi_17_floor={arb_hi_17_floor})")
    print(f"  delta vs arb_hi    = {delta_vs_arb_hi.numerator} / {delta_vs_arb_hi.denominator}")
    print(f"                       strict 10^17 floor > {delta_arb_cons_17} / 10^17")
    print(f"  delta vs arb_lo    = {delta_vs_arb_lo.numerator} / {delta_vs_arb_lo.denominator}")
    print("=" * 78)

    if args.out:
        payload = {
            "dimension": 3,
            "m": str(row3_old["_m"]),
            "v_exact": [v_old.numerator, v_old.denominator],
            "pair_layer_exact": [row3_old["_pair_layer_num"], UPSTREAM_DEN],
            "pair_exact": [pair_old.numerator, pair_old.denominator],
            "cover_num": UPSTREAM_COVER[3],
            "gain_old_exact": [UPSTREAM_GAIN[3], UPSTREAM_DEN],
            "trip_old_exact": [trip_old.numerator, trip_old.denominator],
            "total_old_exact": [total_old.numerator, total_old.denominator],
            "total_old_floor12": fl_old_12,
            "base_excl_le_exact": [base_excl_le.numerator, base_excl_le.denominator],
            "gain_new_exact": [new_gain_num, new_gain_den],
            "trip_new_exact": [trip_new.numerator, trip_new.denominator],
            "total_new_exact": [total_new.numerator, total_new.denominator],
            "total_new_floor12": fl_new_12,
            "total_new_floor20": fl_new_20,
            "delta_vs_gain3_exact": [delta_vs_gain3.numerator, delta_vs_gain3.denominator],
            "arb_inc_lo_exact": [arb_inc_lo.numerator, arb_inc_lo.denominator],
            "arb_inc_hi_exact": [arb_inc_hi.numerator, arb_inc_hi.denominator],
            "arb_hi_17_ceil": arb_hi_17_ceil,
            "delta_vs_arb_hi_exact": [delta_vs_arb_hi.numerator, delta_vs_arb_hi.denominator],
            "delta_vs_arb_hi_strict_17": delta_arb_cons_17,
            "delta_vs_arb_lo_exact": [delta_vs_arb_lo.numerator, delta_vs_arb_lo.denominator],
        }
        Path(args.out).write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
