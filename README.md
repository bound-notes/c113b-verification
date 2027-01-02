# Conditional Lower Bound $\beta_3 > 0.300257622347$: Omitted 3D Spatial Triple Tail ($t > 3$)

- **Author:** Anonymous
- **Status:** Proposed conditional lower bound, unrefereed. No independent certification, human audit, or peer review is claimed.
- **AI Disclosure:** General-purpose AI assisted with mathematical derivation, manuscript writing, verification-code development (`verify.py`), and automated execution of the verification run recorded in `verify.log`.

## Package Contents

Exactly five public files are included: `README.md`, `proof.md`, `verify.py`, `verify.log`, and `SHA256SUMS`.

## Claimed Bound

Relative to the six-row cube sum in `v3/EVIDENCE.md`:
- `OLD_SIX_SUM`: `600515232473805085541477403228839203/2000000000000000000000000000000000000` (`= 3002576162369025427707387016144196015 / 10^37 = 0.3002576162369025427707387016144196015`).

Bounding the omitted spatial triple tail ($t > 3$) yields the verified rational increment `TAIL_LOWER_EXACT` satisfying:
- 17-decimal downward floor: `0.00000000611073720` (strictly positive, `> 0`);
- 12-decimal downward floor: `0.000000006110`.

Adding this increment once to `OLD_SIX_SUM` yields the conditional lower bound:
- 17-decimal downward floor: `0.30025762234763974`;
- conservative 12-decimal bound: `0.300257622347` (strictly exceeding `OLD_SIX_SUM`).

## Reproduction (Python 3.12 Standard Library Only)

Verify file integrity, run `verify.py` in normal mode (using only `fractions.Fraction` and integers; no third-party packages), and compare stdout against `verify.log`:

```bash
sha256sum -c SHA256SUMS
python3 verify.py | diff -u verify.log -
```

Expected output matches `verify.log`, ending with `NEGATIVE_CONTROLS_REJECTED: 15/15` and `STATUS: PASS`.

## Upstream Basis, Non-Duplication, and Scope

- Built on J. Gast's `v3` framework at `https://github.com/jg-codes/random-euclidean-matching/tree/171348635c0d77a85ebd902d418b3d55e240cf69/v3` (building on `v2` at `1c5c59bf62e9f159b5d1e90e9112a058f1616f49`) and the prior work credited in `v3/EVIDENCE.md`.
- The anonymous PR #1800 / `c113b-verification` increment is already included in Row 3 of `v3` and must not be added again.
- This full-tail ($t > 3$) supplement is mutually exclusive with any partial-grid or local-tail recovery and must not be combined with one.
- This verification checks the tail arithmetic and 15 parameterized negative controls inside `verify.py`; it does **not** rerun the upstream six rows or full `v3` / `v2` numerical computations.
