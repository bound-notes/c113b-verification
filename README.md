# Three-dimensional random Euclidean matching · 113b

Anonymous · Computational supplement · Conditional, unrefereed

**Candidate lower bound (starred): 0.299748309524.** The cited 0.299746599955 bound is itself starred. This result keeps its hypotheses and changes one contribution. No unconditional certification or external review is claimed.

For independent uniform points in the unit cube, the constant is the almost sure limit of the minimum Euclidean matching length divided by the number of points to the power 2/3, allowing one unmatched point for odd sample sizes. See the [catalogue entry](https://teorth.github.io/optimizationproblems/constants/113b.html).

See the [one-page summary](summary.pdf), [proof](PROOF.md) and [numerical checks](AUDIT.md). The numerical checks include a correction to the subtraction of cap overlaps in a preliminary verifier. Only the corrected results support this submission.

## What changes

[The proof note](PROOF.md) bounds two angular thresholds uniformly over each radial interval. It keeps the larger of two valid angular estimates on each cell. There are 167 additional positive cells on the main grid and 31 cells where retaining the old estimate matters. No contribution is counted twice. No extra credit from the three-point diagnostic is used.

| Quantity | Baseline | Candidate |
| --- | ---: | ---: |
| Positive cells on the main grid | 52,471 | 52,638 |
| Longest-edge numerator, denominator 10^17 | 11,402,912,939,705 | 11,573,869,873,710 |
| Directed total | 0.29974659995553394554509321008401169 | 0.29974830952487399554509321008401169 |
| Lower endpoint at twelve decimal places | 0.299746599955 | 0.299748309524 |

The exact change in the directed total is 170956934005 / 10^17. The two bucket floors sum to 11573869873709. Take the floor of the combined raw numerator to obtain 11573869873710.

## Scope and attribution

The argument depends on Johannes Gast's [v2 reduction and computations](https://github.com/jg-codes/random-euclidean-matching/tree/1c5c59bf62e9f159b5d1e90e9112a058f1616f49/v2), recorded in [catalogue pull request 1691](https://github.com/teorth/optimizationproblems/pull/1691). See in particular [LONG_EDGE](https://github.com/jg-codes/random-euclidean-matching/blob/1c5c59bf62e9f159b5d1e90e9112a058f1616f49/v2/LONG_EDGE.md), sections 2–5, the angular estimator and the aggregate arithmetic in that revision. We use the same boxes, rates, shell penalties, integer scales and baseline formulas. We do not re-prove the underlying stochastic reduction or re-audit every other term of that bound.

AI assistance was used for the mathematics, software, checks and manuscript. This is an automated contribution. No independent human verification of the mathematics, references or software is claimed. The two numerical implementations share a specification and some formulas. The second is a cross-check, with separate tests of the proposed cosine bounds and of angular probabilities. Neither implementation is a formal proof.

## Reproduction

Use Python 3.9 or later with its standard library. Leave assertions enabled. Run the commands below from the directory containing this file in a clean copy. Each output is placed in a fresh directory. Keep the archived outputs in `results/` intact.

```sh
shasum -a 256 -c SHA256SUMS
mkdir replay
python3 -I -B verify_matching_lower.py --stage1-only
python3 -I -B crosscheck_matching_lower.py --controls-only
python3 -I -B verify_matching_lower.py --only 24,18,12 --out replay/primary24.json
python3 -I -B crosscheck_matching_lower.py --only 24,18,12 --primary-json replay/primary24.json --out replay/second24.json
python3 -I -B verify_matching_lower.py --only 72,44,24 --out replay/primary72.json
python3 -I -B crosscheck_matching_lower.py --only 72,44,24 --ri-slice 1 33 --out replay/x1e33.json
python3 -I -B crosscheck_matching_lower.py --only 72,44,24 --ri-slice 33 54 --out replay/x33e54.json
python3 -I -B crosscheck_matching_lower.py --only 72,44,24 --ri-slice 54 72 --out replay/x54e72.json
python3 -I -B crosscheck_matching_lower.py --combine replay/x1e33.json replay/x33e54.json replay/x54e72.json --primary-json replay/primary72.json --out replay/second72.json
python3 -I -B ledger_check.py --primary-json replay/primary72.json
```

The last command checks the arithmetic using the newly computed primary numerator. Supplying no input to the ledger script would instead use its built-in example. Do not use that shortcut to verify the claim. The archive includes the original console output in `logs/`. Timing and resource-use fields may vary.

The small control grid has one intentional discrepancy. The primary calculation excludes one cell with insufficient precision and keeps 2,202 cells. The other calculation checks 2,203. The small grid contributes nothing to the claimed bound. On the target grid the secondary slices have 35,112, 33,090 and 33,264 subcells. The primary has no unresolved positive cells. Compare the five pairs of raw integer arrays in Section 4 of the note. They agree exactly before rounding. This comparison is at the aggregate level.

## Optional check against public source data

Use [Gast's pinned revision](https://github.com/jg-codes/random-euclidean-matching/tree/1c5c59bf62e9f159b5d1e90e9112a058f1616f49/v2). Save byte-for-byte copies of the following files in a new `upstream/` directory under the names in the second column. The last file is checked for presence by the ledger script. The separate digest check covers all five. No upstream code is executed.

| Path under v2 | Local name |
| --- | --- |
| bounds.json | bounds.json.txt |
| gain3.json | gain3.json.txt |
| cover/layer3.json | cover_layer3.json.txt |
| logs/gain_arb.log | gain_arb.log.txt |
| verify.py | verify.py.txt |

```sh
(cd upstream && shasum -a 256 -c ../UPSTREAM.sha256)
python3 -I -B ledger_check.py --public-dir upstream --primary-json replay/primary72.json
```

The primary script is byte-for-byte the one used in the recorded runs. For the other scripts only comments were edited to remove temporary labels and clarify the squared denominators. All executable lines and their positions match the versions that produced the logs.
