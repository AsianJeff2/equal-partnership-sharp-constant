# Certificates for the value at equal shares

This directory contains the two programs behind the computer-assisted part of Theorem 4.12 of
the paper ([`../paper/equal-partnership-sharp-constant.pdf`](../paper/equal-partnership-sharp-constant.pdf)):
the inequalities of Lemma 4.24, described in Appendix D.4. Status of the theorem: proved on
paper; computer-assisted (interval computations in integer arithmetic, two independent
programs). Its counterpart for value laws on bounded intervals is machine checked in Lean in
this repository (`Auctions.LawTwoPartner.rho_half_eq`, `rho_half_enclosure`; see
[`../README.md`](../README.md)), independently of these programs, which the Lean proof does not
use. The programs remain an independent route that is not formal, and the general statement
(laws with finite means) is not machine checked.

- [`original/`](original/) is the first program: intervals with endpoints in `2^-110 Z`,
  rational arithmetic for the upper bound.
- [`independent/`](independent/) is the second program, written separately and without use of
  the first: intervals with endpoints in `2^-128 Z`, its own enclosures of every function, its
  own subdivision and its own local box.

Both use only integer and exact rational arithmetic (Python integers and `fractions.Fraction`)
with outward rounding; no floating-point operation enters a certified inequality. Floating
point appears only in diagnostics, in the choice of centres, and in the decimal approximations
printed next to exact values.

## Notation

| Paper | Code | Meaning |
|---|---|---|
| `psi(A, B)` | `psi` | `AB + (1 - A)(1 - B) = 1 - A - B + 2AB` |
| `W(A, B, k)` | `D` | `(1 - k) E|V_A + V_B - 1|`, for independent `V_A`, `V_B` with `P(V_A > t) = min(1, A t^-k)` on `[0, 1)` |
| `Psi_c` | `F_c` | `psi - c W` |
| `c_3` | `c_3` | the infimum of `psi / W` over `(A, B, k)` with `W > 0` (Section 4.8 of the paper) |
| `L`, `U` | `C`, `CU` (first program), `L`, `U` (second) | `968579669716/10^12` and `968579669717/10^12` |
| the box `[1/2, 1]^2 x [1/32, 1/2]` | `root` (first), `K` (second) | outside it `psi >= (31/32) W` (Lemma 4.23) |
| `N = [0.845, 0.8455]^2 x [0.0773, 0.0778]` | `LOCAL` | local box of the first program |
| `N'' = [3460/4096, 3464/4096]^2 x [317/4096, 319/4096]` | `N'` (`NA`, `NK`) | local box of the second program |
| `z0 = (0.8452420635, 0.8452420635, 0.0775548138)` | `Z` | centre of the first program's Taylor bound |
| `(x0, k0) = (114415951/10^9, 387774069/(5 10^9))` | | rational parameter point of Proposition 4.11 |

## What the programs prove

The three claims, and how each program establishes them:

1. **Lower bound on the three-parameter infimum: `c_3 >= L`**, that is `Psi_L >= 0` on the
   box (outside the box this holds by Lemma 4.23, since `31/32 > U`).
   - First program (`original/check_lower.py`, statements (C1) to (C3) of Lemma 4.24):
     (C1) `Psi_U >= 0` on the box minus `N`, on each of the 5,405 leaves of the witness
     `cover.json`, a binary tree of bisections that the checker rebuilds from the root in exact
     rational arithmetic (5,373 leaves proved, 32 leaves inside `N`); (C2) for `c = L` and
     `c = U` the interval Hessian of `Psi_c` minus `I/4` is positive definite on all of `N`
     (Sylvester's criterion, lower bounds on the three leading principal minors above 1.03, 0.87
     and 3.03); (C3) `Psi_L(z0) - 2 |grad Psi_L(z0)|^2 > 7 * 10^-13`. With Taylor's formula,
     (C2) and (C3) give `Psi_L > 0` on `N`; with (C1), `Psi_L >= Psi_U >= 0` elsewhere on the box.
   - Second program (`independent/`, statements (D1) to (D3) of Appendix D.4): (D1)
     `Psi_U > 0` on the box outside the interior of `N''` (`cover.py`, 17,728 boxes: 15,533 by a
     second-order Taylor bound, 1,616 by the monotonicity bound, 577 mirror images under the
     symmetry `A <-> B`, 2 inside `N''`; smallest recorded lower bound `1.868e-9`), with an exact
     check that the boxes tile the box without gap or overlap (`verify_cover.py`); (D2) the
     Hessian of `Psi_c` is at least `I/8` on `N''` for every `c` in `[L, U]` at once
     (`local.py`, 8,192 boxes, worst rescaled eigenvalue bound `0.2028`); (D3) at a rational point
     `z0''` of `N''`, `Psi_L(z0'') > 7.5 * 10^-13` and the gradient is below `3 * 10^-17`, so
     `Psi_L > 0` on `N''` (`local.py`).
2. **The minimizer is on the diagonal.** Since `Psi_c` is affine in `c`, the Hessian bound for
   the two endpoints (first program) or for the interval `[L, U]` (second) covers `c = c_3`; so
   `Psi_{c_3}` is strictly convex on the local box. With claim 3 (`c_3 < U` strictly) and (C1)
   or (D1), every minimizer of `psi / W` lies in the local box; it is unique, and the symmetry
   `A <-> B` puts it on the diagonal, where `x = A^(1/k) < 0.12` (checked by both programs), so
   the minimum is the family's value `B(1/2)` (Proposition 4.25 of the paper).
3. **Upper bound at a rational point: `R(1/2, x0, k0) < U`** (statement (C4) of Lemma 4.24,
   Proposition 4.11). First program: `original/check_upper.py` encloses the family's ratio at
   `(x0, k0)` in rational interval arithmetic and checks that the upper end is below `U` (and
   the lower end above `L`), together with the admissibility condition `1/(2A) <= alpha <= 1`.
   Second program: `independent/upper.py` encloses the ratio at a dyadic point near the
   minimizer by two separate code paths, the family's closed form and the three-parameter
   objective `psi / W` on the diagonal; both enclosures lie in `[L, U)`, below `U` by `1.29e-14`.

Claims 1 to 3 give `L <= c_3 = B(1/2) < U`, which is part (c) of Theorem 4.12 and the
computational part of part (b). Everything else in the theorem is proved on paper.

## The enclosure lemmas

Every transcendental value enters through an enclosure lemma with an explicit remainder bound.

First program (`original/intervals.py` for the diagnostic cross-check, `original/check_lower.py`
for the proof; Appendix D.4, "The first program"):

- Logarithms: reduction of the argument to `[1, 2]` by powers of two, then 80 terms of
  `2 artanh((t - 1)/(t + 1))` with a geometric bound on the tail.
- Exponentials: Taylor polynomial of degree 30 after division of the exponent by 1024 (the
  exponent is at most 128 in absolute value), remainder at most `2 * 8^-31 / 31! < 2^-140`,
  then ten squarings.
- The incomplete beta series `J(z, k) = z^(1-k) sum_n [k(k+1)...(k+n-1)/n!] z^n / (n + 1 - k)`
  (displayed in Appendix D.4) and its first two `k`-derivatives: 128 terms; the three remainders
  are nonnegative and below `sum_{n>=128} 6 (n+67)^2 2^-n = 6 * 76836 * 2^-128 < 2^-109`, which the
  checker verifies (Appendix D.4).
- The derivatives of `W` are computed from the closed formulas displayed in Appendix D.4; on
  boxes that meet the surface `x + y = 1` the monotonicity bound of Appendix D.4 is used, and on
  `x + y >= 1` the first formula of Lemma 4.23(a).
- `original/check_derivatives.py` compares, at 150 rational points, these enclosures with
  enclosures obtained by interval automatic differentiation; they overlap in every case
  (diagnostic, not part of the proof).
- `original/check_upper.py` (Appendix C.3): the series of `int_0^sigma (1 - w^2)^-k dw` with
  100 terms and tail at most `sigma^(2 n0 + 1) / ((2 n0 + 1)(1 - sigma^2))`, 240 terms for
  logarithms, 100 terms for exponentials, outward rounding at `10^-45`.

Second program (Appendix D.4, "The second program"; each lemma is stated and proved in a comment
next to its code):

- LEMMA EXP (`ivl.py`): Taylor polynomial of degree 39 for arguments of absolute value at most
  `1/8`, remainder below `2 (1/8)^40 / 40! < 2^-260`, then squarings.
- LEMMA LOG (`ivl.py`): 50 terms of `2 artanh(w)`, `w = (q - 1)/(q + 1)` in `[0, 1/3)`, tail at
  most `(9/8) 3^-101 / 101 < 2^-166`.
- LEMMA J (`jbeta.py`): the same series and its first two `k`-derivatives, by exact
  logarithmic derivatives of the terms, with tail bounds of its own; enclosures over a box from
  the corners, by monotonicity in `z` and `k`.
- LEMMA MAX (`model.py`): for `x, y < 1`, `W` is the larger of the two closed forms of
  Lemma 4.23(a), so `Psi_c` is the smaller of the two corresponding expressions.
- LEMMA MONO (`cover.py`): on the box, `psi` is nondecreasing in `A` and `B`, and `E` in `A`,
  `B` and `k` (the monotonicity bound of Appendix D.4).
- Value, gradient and Hessian on a box come from second-order interval jets (`jet.py`), that is
  automatic differentiation in interval arithmetic, not from the hand formulas of the first
  program.

## Running the programs

Python: only the standard library is needed. The runs recorded below used CPython 3.14.8 on a
10-core Apple M5 Mac (macOS 26.5.2) while other work was running (load average 12 to 18), on
1 December 2026. `local.py` uses numpy, if available, only to choose the centre of its Taylor
bound; without numpy it uses the centre recorded in `independent/out/z0.txt`, which is the
output of that choice. `selftest.py` (diagnostic) needs numpy and scipy.

### First program (`original/`)

```sh
cd certificates/original
python3 check_lower.py   # (C1)-(C3); writes verification_lower.json
python3 check_upper.py   # (C4); writes verification_upper.json
python3 check_derivatives.py   # diagnostic; writes verification_derivatives.json
```

Expected output (recorded in `logs/` and `verification_*.json`): `check_lower.py` prints (after a progress
line every 45 s, if the run is slower) a JSON report with
`"PASS": true`, `"lower": "242144917429/250000000000"` (that is `968579669716/10^12`),
`"upper": "968579669717/1000000000000"`, `"leaves": 5405`, `"counts": {"bound": 5373, "local": 32}`,
`"hessian_lower": "1/4"`, `"diagonal_edge_admissible": true`, the exact lower bound
`"residual_lower"` of (C3) (about `7.525e-13`) and the digest
`7d1c23c9...61c1fe` of `cover.json`; time 38 s. `check_upper.py` prints `"PASS": true` with
`"parameter_ratio_upper": "968579669717/1000000000000"`; under 1 s. `check_derivatives.py` prints
`'PASS': True, 'cases': 150`; 8 s. Both checkers stop with an `AssertionError` if an inequality
they test does not hold.

`generate_cover.py` recomputes the witness and overwrites `cover.json` in its directory, so run
it in a copy. Rerun in a copy on 1 December 2026, it produced in 57 s a `cover.json` identical
to the committed one except for the field `"seconds"` (the time the search took), which the
checker does not use.

### Second program (`independent/`)

```sh
cd certificates/independent
python3 verify_cover.py                    # tiling check of out/job_*.leaves
for i in 0 1 2 3; do python3 local.py 8 part $i/4; done   # (D2), in four parts
python3 local.py 8 combine 4               # (D2) combined, then (D3); writes out/local.json
python3 upper.py                           # upper bound; writes out/upper.json
python3 check_paper_claims.py              # optional; writes out/paper_claims.json
for i in 0 1 2 3 4 5 6 7; do python3 compare_original.py $i 8; done   # optional
```

Expected output (recorded in `out/`): `verify_cover.py` prints
`{"leaves": 17728, "by_method": {"T": 15533, "M": 577, "C": 1616, "N": 2}, ..., "PASS": true}`
(2 s). `local.py 8 combine 4` prints `Hessian: n=8 initial split, 8192 leaves, certified mu = 1/8
(worst leaf 0.2029), max x on N' 0.116270` and a JSON report with `"PASS": true` and a Taylor
lower bound `7.525e-13` (each part about 30 s). `upper.py` prints both enclosures of the ratio with
`"family_lt_U": true`, `"three_lt_U": true`, `"family_gt_L": true`, `"three_gt_L": true`
(under 1 s); these flags, not an exception, report the outcome, so read them. `check_paper_claims.py` re-proves the numbers the paper states for the first
program: Hessian at least `I/4` on `N` for every `c` in `[L, U]` (3,921 sub-boxes), the value at
`z0` (`7.525e-13 > 7e-13`), the rational point (ratio in `[L, U)`, `(A, A, k)` in `N`), and
`x < 0.1157` on the diagonal of `N`; all `true`, 70 s. `compare_original.py` re-proves every
`bound` leaf of the first program's `cover.json` with this program's predicates (5,373 leaves:
1,737 proved whole, 3,636 after bisection, none failed) and checks that the 32 `local` leaves
lie in `N`; about 3 minutes per part.

The subdivision itself (D1) is recorded in `out/job_*.leaves`, and `run_cover.sh` restarts from
the checkpoints in `out/`, so in this directory it only confirms that every job is finished. To
recompute it anew, work in a copy:

```sh
cp -R certificates/independent fresh && cd fresh
rm out/job_*
NJ=6 ./run_cover.sh        # six processes; prints ALLDONE
python3 verify_cover.py
cmp out/job_5.leaves ../certificates/independent/out/job_5.leaves   # and likewise for jobs 0-4
```

Done this way on 1 December 2026, the recomputation took 263 s of wall time (631 CPU seconds)
and produced the six leaf files byte for byte identical to the committed ones; `verify_cover.py`
then printed the same line as above. (The recorded run was made earlier on the same machine
under heavier load, 2,160 CPU seconds.)

### Second interpreter

The quick checks were also rerun, in a copy, with the macOS system Python (CPython 3.9.6, no
numpy): `check_lower.py` (53 s), `check_upper.py`, `check_derivatives.py`, `verify_cover.py`,
`local.py` and `upper.py` all passed, and `out/local.json` (apart from its timing field) and
`out/upper.json` were identical to those of the CPython 3.14.8 run. This is the same machine;
a run on a second machine has not been made.

## SHA-256 digests of the witness files

```
7d1c23c9240fa7b634762783687cb1feeb14bd068c26242e4e8edca46761c1fe  original/cover.json
7c7a9b0b6f5d3839b1a6a7e9a53fd410d42002a5078040d363683f144cc993bf  independent/out/job_0.leaves
48abd2ab4ffabc1300fa246dd92d0c7957a8e663a45fb65291269cebf70cda6c  independent/out/job_1.leaves
747f1feaa902b56c25caea30b127b2af0c25c60bd3a4774ab26bbaa82f7f03ab  independent/out/job_2.leaves
631c31e70a5bb0f47a6e3858376e2a1da831568608c075b5d5ff138b8a6b6b65  independent/out/job_3.leaves
a37ed48a77835765672cc41c86dfda92e2b4841d31461ee79d39eec3249b0f49  independent/out/job_4.leaves
be65c9e5ed823390d2d76cbd07d25cf507d42dec47b28c0535d40a31246f16bc  independent/out/job_5.leaves
```

The first program's checker writes the digest of `cover.json` and of itself into
`original/verification_lower.json`.

## Files

`original/`:

| File | Role |
|---|---|
| `check_lower.py` | standalone checker of (C1) to (C3): replays `cover.json`, local box, admissibility on the diagonal |
| `cover.json` | witness: the tree of bisections of the box, 5,405 leaves |
| `generate_cover.py` | finds the subdivision and writes `cover.json` (not needed to check it) |
| `check_upper.py` | standalone checker of (C4) |
| `check_derivatives.py`, `intervals.py`, `family_interval.py` | diagnostic cross-check of the derivative formulas by interval automatic differentiation |
| `verification_*.json`, `logs/` | output of the run from this repository |

`independent/`:

| File | Role |
|---|---|
| `ivl.py` | interval arithmetic on integers; LEMMA EXP, LEMMA LOG |
| `jbeta.py` | `J(z, k)` and two `k`-derivatives; LEMMA J |
| `jet.py` | second-order interval jets in `(A, B, k)` |
| `model.py` | `psi`, the two closed forms of `W`, jets of `Psi_c`; LEMMA MAX |
| `cover.py`, `run_cover.sh` | (D1): the subdivision, in `NJ` parallel restartable jobs |
| `verify_cover.py` | exact check that the recorded boxes tile the box |
| `local.py` | (D2) and (D3) on `N''` |
| `upper.py` | upper bound at a dyadic point, by two code paths |
| `check_paper_claims.py` | re-proves, with this program's code, the numbers the paper states for the first program |
| `compare_original.py` | re-proves each leaf of the first program's witness with this program's predicates |
| `pointcheck.py`, `selftest.py` | diagnostics (not part of the proof) |
| `out/job_*.leaves` | witness: the boxes of (D1), with the method and the lower bound of each |
| `out/job_*.ckpt.json`, `out/job_*.log` | final state and log of each job of the recorded run |
| `out/*.json`, `out/*.log` | output of the run from this repository |
