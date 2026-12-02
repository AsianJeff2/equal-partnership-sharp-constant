# The worst-case efficiency of dissolving an equal partnership

Two partners each own half of an asset and have independent private values for it. The second
best (the best Bayesian incentive compatible, interim individually rational, budget balanced
mechanism) captures some fraction of the first-best gains from reallocating the asset. This
repository presents the exact worst case of that fraction over all pairs of value laws:

```
rho(1/2) = B(1/2),        968579669716 / 10^12  <=  rho(1/2)  <  968579669717 / 10^12
```

so `rho(1/2) = 0.968579669716...` (the first twelve digits are certified; nothing is claimed
about the later ones; the strict upper inequality is the paper's claim and is proved on paper
only, while Lean proves the enclosure with `<=`, see the status below). Here `rho(1/2)` is the infimum of `SB_{1/2} / FB_{1/2}` over all pairs
of independent value laws with finite means that are not the same point mass (exactly the pairs
with `0 < FB_{1/2} < infinity`), the mechanisms being those of Definition 2.1 of the paper
(Borel allocation rule, payments integrable together with their sections at every frozen
report). `B(1/2)` is the smallest ratio `SB_{1/2} / FB_{1/2}` within an explicit two-parameter
family of instances `I(x, k)`: partner 1's value has `P(v > t) = (x/t)^k` on `[x, 1)` and an atom
of mass `x^k` at `1`, and partner 2's value has the law of `1 - v`. The minimum is attained at
one instance of the family, which is therefore a worst case. This is Theorem 4.12 of the paper
in [`paper/`](paper/) ([PDF](paper/equal-partnership-sharp-constant.pdf), a working draft).

**Status.** For value laws on bounded intervals the value is machine checked in Lean in this
repository: `rho(1/2) = B(1/2)` (`Auctions.LawTwoPartner.rho_half_eq`) and
`968579669716/10^12 <= rho(1/2) <= 968579669717/10^12`
(`Auctions.LawTwoPartner.rho_half_enclosure`). In these Lean statements a value law is a
probability law that gives mass one to a bounded interval (atoms and gaps allowed), the
incentive and participation constraints hold at every value of the two intervals, also outside
the supports, the budget is balanced ex post, and `B(1/2)` is the infimum of the family's bound
over all parameters `0 < x < 1/2`, `0 < k < 1`. The Lean proofs use only the three standard
axioms of Lean with mathlib, and their interval computations are evaluated by Lean's kernel (no
`native_decide`). As a remark that is not machine checked (not a Lean statement): the lower
bound carries over to the model with the constraints on the supports only, whose feasible set
is larger.

In the generality of the paper (laws with finite means, unbounded supports allowed) Theorem 4.12
is proved on paper, with a computer-assisted step (interval computations in integer arithmetic,
two independent programs); this is not machine checked. Also on paper only: the strict upper
inequality, that the minimum is attained at one instance only, and that the library's `B(1/2)`
is the paper's `B(1/2)`. The paper takes the infimum over the admissible parameters only, so the
library's `B(1/2)` is at most the paper's; the two agree because the minimizing parameters are
admissible (paper, proof of Theorem 4.12). The twelve-digit enclosure of `rho(1/2)` in Lean does
not depend on this last point. The Python programs are not used by the Lean proof and remain an
independent route that is not formal.

## Status of each statement

| Statement | Class of laws | How established | Machine checked |
|---|---|---|---|
| `rho(1/2) = B(1/2)` and `968579669716/10^12 <= rho(1/2) < 968579669717/10^12` (Theorem 4.12) | all pairs of independent laws with finite means, not the same point mass; mechanisms with integrable payments (Definition 2.1) | proof on paper; computer-assisted: the inequalities of Lemma 4.24 are interval computations in integer arithmetic, made by two independent programs ([`certificates/`](certificates/)) | in this generality: no; for laws on bounded intervals, with `<=` in place of `<`: yes, third row |
| `rho(1/2) < 968579669717/10^12` at one rational parameter point of the family (Proposition 4.11) | the instance `I(x0, k0)` | rational interval arithmetic, by program (Appendix C.3; [`certificates/original/check_upper.py`](certificates/original/check_upper.py)) | no |
| `rho(1/2) = B(1/2)` and `968579669716/10^12 <= rho(1/2) <= 968579669717/10^12`, with `B(1/2)` the infimum of the family's bound over all `0 < x < 1/2`, `0 < k < 1` | arbitrary laws on compact intervals, constraints imposed on the whole interval of each law (the library's `rho`; the paper's `rho_int`) | Lean proof; its interval computations are evaluated by Lean's kernel | yes: `Auctions.LawTwoPartner.rho_half_eq`, `Auctions.LawTwoPartner.rho_half_enclosure` |
| `7/8 <= rho(1/2) <= 968582/10^6` | arbitrary laws on compact intervals, constraints imposed on the whole interval of each law (the library's `rho`; the paper's `rho_int`) | Lean proof (earlier bounds, now implied by the previous row) | yes: `Auctions.LawTwoPartner.seven_eighths_le_rho_half`, `Auctions.Extremal.rho_half_le` |
| `rho(q) <= B(q)` for every share `q` (upper bound from the family) | as in the previous row | Lean proof | yes: `Auctions.Extremal.rho_le_B` |
| `463/500 <= rho(1/2)` | the paper's class | proof on paper; its last step is a finite computation in exact integer arithmetic | no (superseded as a bound by the first row) |
| `SB >= FB / 2` for bilateral trade, and one half cannot be improved | laws with continuous densities positive on a compact interval | Lean proof | yes: `Auctions.BilateralTrade.half_firstBest_le_secondBest` and `Auctions.BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest` |

The library's `rho` imposes the incentive and participation constraints at every valuation of
each law's interval, also outside its support; so its lower bounds are lower bounds on `rho` in
the sense above. The paper shows, on paper, that the two ratios coincide (Section 2).

## How the proof goes

1. `rho(1/2) <= B(1/2)` is the family: its second best is found in closed form, its first best
   is explicit up to one incomplete beta integral (Theorem 4.2).
2. For the reverse inequality, on finite supports the second best equals the value of a dual
   problem: a budget multiplier `k` in `[0, 1)` and, for each partner, an arbitrary probability
   distribution (the anchor) weighting his participation constraints (Section 4.9,
   Proposition 4.14).
3. The map from values to virtual values is inverted by a stochastic matrix; the inverse sends
   the indicator of an upper set of types to a law dominated in the convex order by a mixture
   of the family's power laws, or by the reflection of one (Section 4.10).
4. If the virtual values are monotone, cutting both sides at a common level reduces the
   comparison to pairs of two-level laws, a minimization over three parameters `(A, B, k)`
   (Section 4.11; Corollary 4.17 and Lemma 4.19 handle arbitrary anchors on both sides).
5. Instances whose virtual values are not monotone are reduced to monotone ones by
   regularization at the vertices of a polytope (Section 4.12, Lemma 4.22).
6. Outside the box `[1/2, 1]^2 x [1/32, 1/2]` the three-parameter ratio is at least `31/32`, by
   elementary estimates (Lemma 4.23). On the box, interval arithmetic (Lemma 4.24) shows that
   the ratio is at least `968579669716/10^12`, that its minimizers lie in a small box where the
   relevant function is strictly convex, so the minimizer is unique and, by symmetry, on the
   diagonal, where it is the family's value `B(1/2)` (Section 4.13, Proposition 4.25).
7. A limit argument passes from finite supports to all pairs of laws with finite means
   (Section 4.14, Theorem 3.21).

## Rerunning the computer-assisted part

[`certificates/`](certificates/) contains the two programs behind Lemma 4.24, with their
witness files and the logs of a run from this repository. Both need only the Python standard
library, and both certify with integer (or exact rational) arithmetic only; no floating-point
operation enters a certified inequality.

```sh
cd certificates/original
python3 check_lower.py     # lower bound, minimizer on the diagonal: under a minute
python3 check_upper.py     # upper bound at a rational point: under 1 s

cd ../independent
python3 verify_cover.py                # tiling check of the recorded subdivision: a few seconds
for i in 0 1 2 3; do python3 local.py 8 part $i/4; done   # local box: about 2 minutes
python3 local.py 8 combine 4
python3 upper.py                       # upper bound at a dyadic point
```

The subdivision of the second program is recorded in `certificates/independent/out/`; it is
recomputed anew in a copy of that directory (about 5 minutes with six processes on the machine
used here), as described in [`certificates/README.md`](certificates/README.md).

[`certificates/README.md`](certificates/README.md) states what each program proves, the
enclosure lemmas it relies on, the expected output, the running times and the SHA-256 digests
of the witness files.

## The Lean library

The repository is also a Lean 4 library, built on mathlib, on partnership dissolution with
ownership shares `r` and `1 - r` and on bilateral trade. It contains a proof of the sharp value
for value laws on bounded intervals (see the status above). A single command checks the summary of results in [`RESULTS.md`](RESULTS.md)
against the library.

### What the library proves

With `R = max(r, 1 - r)` the larger share, `FB_r` the first-best and `SB_r` the second-best
gains at the share `r`.

**Arbitrary laws.** For two independent values with arbitrary probability laws on compact
intervals, atoms and gaps allowed, the incentive and participation constraints imposed at every
valuation of the interval of each law, and `rho r` the worst-case ratio, the infimum of
`SB_r / FB_r` over all pairs of laws with `FB_r > 0` (names in the namespace
`Auctions.LawTwoPartner` unless marked, files under `Auctions/Partnership/`):

| Result | Lean name | File |
|---|---|---|
| Equal shares, the worst case: `rho(1/2) = B(1/2)` and `968579669716/10^12 <= rho(1/2) <= 968579669717/10^12` | `rho_half_eq`, `rho_half_enclosure` | `Sharp/Main.lean` |
| Equal shares, earlier bounds: `7/8 <= rho(1/2) <= 0.968582` | `seven_eighths_le_rho_half`, `Auctions.Extremal.rho_half_le` | `Law/SevenEighths.lean`, `Extremal/Numeric.lean` |
| Equal shares, for every pair of laws: `SB_{1/2} >= (7/8) * FB_{1/2}` | `seven_eighths_mul_firstBest_le_secondBest` | `Law/SevenEighths.lean` |
| Uniform lower bound: `rho r >= 2 sqrt(1 - R) / (1 + sqrt(1 - R))` for `r` in `[0, 1]`, using no result on bilateral trade | `lowerRatio_le_rho` | `Law/Ratio.lean` |
| Shape: `rho(1 - r) = rho r`; `rho r <= 1` and quasi-concavity, `min (rho r') (rho r'') <= rho (a r' + (1 - a) r'')`, on `[0, 1]` | `rho_one_sub`, `rho_le_one`, `min_rho_le_rho_mix` | `Law/Ratio.lean` |
| Upper bound from an explicit family of laws with atoms: `rho q <= UB q x k / FB q x k` for `q` in `[0, 1]`, `0 < x < 1/2`, `0 < k < 1`, hence `rho q <= B q`, the infimum of these bounds | `Auctions.Extremal.rho_le_UB_div_FB`, `Auctions.Extremal.rho_le_B` | `Extremal/Main.lean` |
| Feasibility through the rule, for every share: a gain is feasible exactly when it is the gain of a measurable rule with monotone interim slopes and nonnegative budget surplus (gains minus the least expected rents); for `r` in `(0, 1)`, rules with surplus at least `-δ` have gains at most `SB_r + C * δ` | `gains_mem_feasibleGains_of_surplus_nonneg`, `exists_surplus_nonneg_of_mem_feasibleGains`, `exists_const_sub_le_secondBest` | `Law/Surplus.lean`, `Law/SurplusSlater.lean` |

The lower bound `7/8` comes from a mechanism that is efficient outside two squares of the value
plane determined by the two medians and a cut point. The upper bound comes from the family of
the paper: partner `0`'s value has `P(v > t) = (x/t)^k` on `[x, 1)` and an atom of mass `x^k`
at `1`, and partner `1`'s value has the law of `1 - v`. The library proves by weak duality that
the second best of the family is at most a closed form `UB q x k`
(`Auctions.Extremal.secondBest_le_UB`) and computes its first best `FB q x k`
(`Auctions.Extremal.firstBest_family`); at `x = (11/13)^13`, `k = 1/13` this gives
`rho(1/2) <= 0.968582` in exact rational arithmetic. The value itself,
`rho(1/2) = B(1/2)` with `0.968579669716 <= rho(1/2) <= 0.968579669717`, is proved in
`Sharp/Main.lean`; the section "Lean formalization of the sharp value" below describes the
proof. Concavity of `SB_r` in the share, the efficient shares and posted
prices also hold for arbitrary laws (files under `Auctions/Partnership/Law/`). On paper only
(not machine checked): the value `rho(1/2) = B(1/2)` in the generality of the paper (laws with
finite means and unbounded supports, the strict upper inequality, the uniqueness of the
minimizing instance), the limit at the endpoints, and the conjecture that the family is extremal
at the other interior shares.

**Distributions with continuous positive densities.** For every pair of value distributions with
continuous densities that are positive on compact intervals and every `r` in `[0, 1]` (all names
in the namespace `Auctions.TwoPartner`, all files under `Auctions/Partnership/`):

| Result | Lean name | File |
|---|---|---|
| Uniform lower bound: `SB_r >= 2 sqrt(1 - R) / (1 + sqrt(1 - R)) * FB_r`, using no result on bilateral trade | `lowerRatio_mul_firstBest_le_secondBest` | `UniformBound.lean` |
| Equal shares: `SB_{1/2} >= (2 sqrt 2 - 2) * FB_{1/2}`, about 0.828 | `sqrt_two_mul_firstBest_le_secondBest` | `UniformBound.lean` |
| One half at every share: `SB_r >= FB_r / 2` | `half_firstBest_le_secondBest` | `HalfEfficiency.lean` |
| For `R >= 3/4`: `SB_r >= FB_r / (2R)` | `firstBest_div_two_mul_max_le_secondBest` | `HalfEfficiency.lean` |
| Concavity: `r ↦ SB_r` is concave on `[0, 1]` | `concaveOn_secondBest` | `Mixing.lean` |
| Efficient share: some share, given by a common quantile of the two distributions, has `SB_r = FB_r` | `exists_efficientShare` | `EfficientShare.lean` |

Consequently, within this class, the worst case is strictly above one half at every interior
share, and bilateral trade (`r = 0` or `r = 1`), where one half is tight, is the unique worst
ownership structure (`Results.lean`, A8 and A9). For bilateral trade the library proves
`FB / 2 <= SB` for every pair in the class (`Auctions.BilateralTrade.half_firstBest_le_secondBest`,
`Auctions/HalfEfficiency/LowerBoundAll.lean`) and that one half cannot be improved
(`Auctions/HalfEfficiency/Tightness.lean`). [`RESULTS.md`](RESULTS.md) gives the full list, the
exact statements and the paper's numbering.

### Building and checking

1. Install Lean through [elan](https://github.com/leanprover/elan). The repository pins its Lean
   version in `lean-toolchain` (`leanprover/lean4:v4.36.0`) and mathlib at tag `v4.36.0`
   (`lakefile.toml`, `lake-manifest.json`); elan picks them up automatically.
2. Clone and build:

   ```sh
   git clone https://github.com/AsianJeff2/equal-partnership-sharp-constant.git
   cd equal-partnership-sharp-constant
   lake exe cache get   # download prebuilt mathlib
   lake build
   ```

3. Check the results summary:

   ```sh
   lake env lean Results.lean
   ```

   [`Results.lean`](Results.lean) restates every theorem of [`RESULTS.md`](RESULTS.md), each
   proved by the library theorem named there, and prints the axioms behind each one.
4. Run the full check:

   ```sh
   scripts/check.sh
   ```

   It builds the library and fails on any `sorry` (in the build output or in the sources),
   `admit`, `native_decide` or `axiom` declaration. It then runs `AxiomAudit.lean`, which prints
   the axioms behind each of the 213 headline theorems; `AxiomAuditAll.lean`, which checks all
   11050 declarations of the library; and `Results.lean`. Only the three standard axioms of Lean
   and mathlib, `propext`, `Classical.choice` and `Quot.sound`, appear: no `sorry` and no added
   axiom. The last line of a successful run is `check.sh: all checks passed`. Continuous
   integration on GitHub runs the same check on every push.

## Layout

- `RESULTS.md`, `Results.lean` — the summary of results and its formal check
- `certificates/` — the two programs behind the computer-assisted part of Theorem 4.12, with
  their witness files and logs ([`certificates/README.md`](certificates/README.md))
- `paper/` — the paper, *Ownership and the Worst-Case Efficiency of Partnership Dissolution*
  (working draft, November 2026): LaTeX sources and the compiled
  [`paper/equal-partnership-sharp-constant.pdf`](paper/equal-partnership-sharp-constant.pdf). Part I is about
  partnerships, Part II about bilateral trade and the formalization.
- `Auctions/` — the Lean library (`Auctions.lean` imports every module):
  - `Auctions/Partnership/` — two partners with different distributions: the first and second
    best at a share (`TwoPartner.lean`), the two-lot bound (`TwoLot.lean`), exchanging the
    partners (`Relabel.lean`), concavity (`Mixing.lean`), the efficient share
    (`EfficientShare.lean`, `EfficientRule.lean`, `NetGain.lean`), the uniform bound
    (`UniformBound.lean`), one half and `1/(2R)` (`HalfEfficiency.lean`); arbitrary laws, the
    worst-case ratio and the bound `7/8` at equal shares (`Law/`); the extremal family and the
    upper bounds on the worst-case ratio (`Extremal/`); the budget surplus of a rule
    (`Law/Surplus.lean` and the files it imports); finite instances at equal shares, the duality
    step behind the sharp constant, the virtual values and the inverse kernel of the finite-type
    dual, and the ironing of a finite weighted sequence (`Finite/`); the scalar problem at equal
    shares: series bounds for the incomplete beta integral, the power laws of the family on
    `[0, 1]` with two different parameters and the expectation `E|V_x + V_y - 1|`, the
    inequality outside a bounded box and the reduction to the diagonal (`Scalar/`); the
    comparison of finite instances with laws of finite support (`Sharp/`); and the
    Cramton–Gibbons–Klemperer theorems, also for arbitrary laws of the valuations
  - `Auctions/HalfEfficiency/` — first-best and second-best gains from trade: the benchmarks,
    the tightness of one half, the reduction of the lower bound to a discrete certificate, the
    certificate (`Certificate/`) and the lower bound for all pairs (`LowerBoundAll.lean`)
  - `Auctions/BilateralTrade/` — the Myerson–Satterthwaite theorems, the double auction, posted
    prices, the mirror symmetry that exchanges the two traders
  - `Auctions/Mechanism/`, `Auctions/Probability/`, `Auctions/MeasureTheory/`,
    `Auctions/Analysis/` — environments and mechanisms, the Krishna–Perry theorems, value
    distributions, and general lemmas; `Auctions/Analysis/FixedPoint/` is an interval arithmetic
    with integer endpoints at a binary scale that the kernel evaluates with `decide +kernel`
    (sum, product, quotient, exponential, logarithm, real power, truncated power series, each
    with its soundness theorem; measurements in `Bench.lean`)
  - `Auctions/PublicGood/`, `Auctions/Affiliation/`, `Auctions/SymmetricAuction/`,
    `Auctions/Examples/` — public goods (Mailath and Postlewaite; Rob), auctions with affiliated
    signals (Milgrom and Weber), and worked examples
- `AxiomAudit.lean`, `AxiomAuditAll.lean`, `scripts/check.sh` — the axiom audits and the full
  check
- `STATUS.md` — what the library proves, area by area, and what it does not
- `docs/theorems.md` — every headline theorem of the library with its Lean name and file
- `docs/how-the-proofs-work.md` — the proofs in plain language
- `docs/proofs/`, `docs/new-results/` — LaTeX documents that follow the Lean proofs lemma by
  lemma (built as PDFs by continuous integration); `docs/notes/ties.tex`, a short note on ties
- `blueprint/` — informal proofs as dependency graphs of lemmas, each with its Lean name
- `FINDINGS.md` — textbook assumptions that the formal proofs did not need

## Scope and limits

- The classes of distributions. The worst-case ratio `rho`, its value at equal shares and its
  bounds (`7/8 <= rho(1/2)`, `rho(1/2) <= 0.968582`, the uniform lower bound), its symmetry and
  quasi-concavity, the
  concavity of the second best, the efficient shares and posted prices are stated for arbitrary
  probability laws on compact intervals, atoms and gaps allowed (`Auctions.ValueLaw`). The
  formal statements about bilateral trade, and the two-partner bounds that use them (one half,
  and `FB_r / (2R)` for `R >= 3/4`), are for independent values whose laws have continuous
  densities that are positive on a compact interval (`Auctions.ValueDistribution`); atoms, gaps
  in the support and vanishing densities are not covered there, and these two bounds are not
  formalized for arbitrary laws. The one-half theorem of Liu, Qin, Ren and Wang covers every
  distribution on `[0, 1]`.
- For arbitrary laws the incentive and participation constraints are imposed at every valuation
  of each law's interval, also outside its support, so `rho` is the worst case for that
  formulation; its lower bounds also bound the worst case with the constraints imposed on the
  supports only. Laws with unbounded support are not value laws of the library, and its
  statements say nothing about them.
- The upper bound on `rho` from the extremal family and the value at equal shares,
  `rho(1/2) = B(1/2)` with `968579669716/10^12 <= rho(1/2) <= 968579669717/10^12`, are
  formalized for arbitrary laws on compact intervals. There `B(1/2)` is the infimum of the
  family's bound over all parameters `0 < x < 1/2`, `0 < k < 1`; that it equals the paper's
  `B(1/2)`, an infimum over the admissible parameters only, rests on the admissibility of the
  minimizing parameters, which is not formalized (the enclosure of `rho(1/2)` does not depend on
  it). Not formalized: the value for laws with finite means and unbounded supports, the strict
  inequality `rho(1/2) < 968579669717/10^12`, the uniqueness of the minimizing instance,
  the limit at the endpoints, the conjecture at the other interior shares and the numerical
  evidence (all in the paper); the statements of the
  paper for distributions outside the two classes above.
- [`STATUS.md`](STATUS.md) lists what is not formalized for the other results of the library.

## Lean formalization of the sharp value

`rho(1/2) = B(1/2)` and the enclosure `968579669716/10^12 <= rho(1/2) <= 968579669717/10^12`
are proved in Lean for value laws on bounded intervals
(`Auctions.LawTwoPartner.rho_half_eq`, `Auctions.LawTwoPartner.rho_half_enclosure`, file
`Auctions/Partnership/Sharp/Main.lean`; the model is stated under "Status" at the top of this
page). The proof has three parts: a finite model of the problem at equal shares, with the dual
on finite supports; a minimax theorem for the worst-off types (the anchors of the dual); and
interval covers of the three-parameter problem (the counterpart of Lemma 4.24), checked by the
Lean kernel itself. The definitions are in
`Auctions/Partnership/Finite/Model.lean` (finite instances, rules, rents and virtual values) and
`Auctions/Partnership/Scalar/Defs.lean` (the three-parameter problem). The steps of the proof
are described below; all of them are imported by `Auctions.lean`, checked by
`scripts/check.sh` and listed in `AxiomAudit.lean`. The last paragraph of this section states
the final step, and [`blueprint/sharp-final.md`](blueprint/sharp-final.md) gives its written
proof.

**Finite instances at equal shares.** For a finite instance of the dissolution problem at equal
shares (each partner has finitely many types, with constraints imposed at those types), the
library proves the duality step behind the sharp constant, without strong duality of linear
programming (namespace `Auctions.FinPartnership`, files under `Auctions/Partnership/Finite/`):
a rule with values in `[0, 1]` and nondecreasing interim net shares admits feasible utilities if
and only if its gains cover the two expected rents at every pair of anchor weights
(`Instance.exists_isFeasible_iff`, `Rent.lean`), and if for every budget multiplier `κ ≥ 0` and
every pair of anchor weights some such rule has Lagrangian value at least `c`, then `c` is at
most the second best (`Instance.le_secondBest_of_forall_lagrangian`, `Duality.lean`). The proof
uses one multiplier from strict separation in the plane and Sion's minimax theorem for the
anchor weights.

**Virtual values of the finite-type dual.** The library proves the finite-type part of the dual
(files under `Auctions/Partnership/Finite/`, namespace `Auctions.FinPartnership`). For two
partners with finitely many types, every rule `y`, every multiplier `κ >= 0` and all anchor
weights, the Lagrangian of the second-best problem is `(1 + κ)` times the expectation of
`(y - 1/2)` times the difference of the two partners' virtual values at `κ / (1 + κ)`
(`Instance.lagrangian_eq`). The virtual map has an inverse given by a matrix with nonnegative
entries and row sums one that maps nondecreasing vectors to nondecreasing vectors
(`exists_kernel`), and the inverse image of the indicator of the types above a threshold is an
explicit product over the stretch of gaps of one sign (`threshold_of_gap_pos`,
`threshold_of_gap_neg`). For such a threshold with nonzero gap, the potential
`∑ w i |v i - τ|` of the law of `v` (of `1 - v` for a negative gap) is at most a mixture
`∫ E|V_x - τ| dρ(x)` of the potentials of the power laws, for a probability measure `ρ` on
`[0, 1]` whose mean of `x^k` is the probability of the types above (below) the threshold
(`exists_measure_of_gap_pos`, `exists_measure_of_gap_neg`, files under
`Auctions/Partnership/Finite/Contraction/`). For a dual point at which the virtual values of
both partners are nondecreasing, and a constant `c ∈ [0, 1]` with
`c · Dxy x y k ≤ ψ(x^k, y^k)` on the unit square, `c (1 - k)` times the expected distance of the
two values is at most the expected distance of the two virtual values
(`Instance.regular_bound`, files `Auctions/Partnership/Finite/Regular.lean` and `Regular/`).
The same inequality holds at every dual point, without monotonicity of the virtual values, with
the ironed virtual values on the right side (`Instance.ironed_bound`, files
`Auctions/Partnership/Finite/Vertex.lean` and `Vertex/`). The proof considers the set of the
nondecreasing value vectors whose cumulative virtual values dominate those of the ironing, a
convex compact set that contains the values; at its extreme points the inequalities are
equalities at the ends of the runs of equal values, so that merging the types of each run gives
an instance with nondecreasing virtual values to which `Instance.regular_bound` applies, and the
inequality passes to the whole set by convexity and Krein-Milman. The constant enters in the
last step, at the end of this section.

**Ironing.** For a finite weighted sequence the library defines the ironing (weighted isotonic
regression) as the weighted least-squares projection on the nondecreasing sequences and proves
that it is nondecreasing, leaves nondecreasing sequences unchanged, depends only on block
averages, and is characterized by its cumulative sums (files under
`Auctions/Partnership/Finite/Ironing/`, `Auctions/Partnership/Finite/Ironing.lean`).

**The budget surplus of a rule.** For arbitrary laws and every share, a real number is a
feasible gain exactly when it is the gain of a measurable rule with monotone interim slopes and
nonnegative budget surplus (`Auctions.LawTwoPartner.mem_feasibleGains_iff`); the surplus is
concave under mixtures of rules; and for a share in `(0, 1)` and a positive first best, a rule
built from two posted prices with a gap has positive surplus, and there is a constant `C >= 0`
such that every measurable rule with monotone interim slopes and surplus at least `-δ` has gains
at most `SB + C δ` (`Auctions.LawTwoPartner.exists_const_sub_le_secondBest`; files
`Auctions/Partnership/Law/Surplus*.lean`, `GapPrice.lean`).

**From finite supports to all laws.** For a share `r` in `(0, 1)` and `c >= 0`, if
`c * FB_r <= SB_r` holds for all pairs of value laws with finite support, it holds for all pairs
of value laws (probability laws on compact intervals, the interval part of the data); at equal
shares this is stated for `c` in `[0, 1]`
(`Auctions.LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport`). The proof rounds
each value down to a grid of `N + 1` cells, uses a rule for the coarsened laws as a rule for the
original laws, and shows that the first best falls and the second best rises by at most a
constant over `N + 1` (files under `Auctions/Partnership/Sharp/`).

**Series bounds.** The library proves two-sided bounds by truncated binomial sums, with an
explicit remainder of order `z^N`, for the incomplete beta integral
`J z k = ∫_0^z t^(-k) (1 - t)^(-k) dt` on `0 <= z <= 1/2`, `0 <= k < 1`
(`Auctions.Extremal.J_lower`, `Auctions.Extremal.J_upper`, files under
`Auctions/Partnership/Scalar/`).

**The scalar denominator as an expectation.** For the laws of the extremal family, extended to
`x` in `[0, 1]`, and independent `V_x`, `V_y`, the library proves
`(1 - k) E|V_x + V_y - 1| = Dxy x y k` (`Auctions.Extremal.integral_abs_powerMeasure`) and
`(1 - k) E[(V_x - V_y)⁺] <= x^k (1 - y^k)` (`Auctions.Extremal.integral_posPart_same_le`).

**The scalar problem outside a box.** For the constant at equal shares the paper reduces the
question to a two-variable inequality `c * Dxy x y k <= psi (x^k) (y^k)`, whose diagonal is the ratio `UB (1/2) x k / FB (1/2) x k`
(`Auctions.Extremal.UB_div_FB_half_eq`). The library proves this inequality for every
`c <= 31/32` outside the bounded box `1/2 <= x^k`, `1/2 <= y^k`, `1/32 <= k <= 1/2`, `x + y < 1`
(`Auctions.Extremal.mul_Dxy_le_psi_of_not_box`, files under `Auctions/Partnership/Scalar/`);
inside the box it is proved at the constant `c = B(1/2)` from the covers below.

**Reduction to the diagonal.** The library reduces the scalar problem
`psi A B - c * DAB A B k` to its diagonal along antidiagonals: if the segment from `(B, A)` to
`(A, B)` lies in the overlap region and `4 <= c (1 - k) antiS` on it, the value at
`((A + B)/2, (A + B)/2)` is at most the value at `(A, B)`
(`Auctions.Extremal.psi_sub_mul_DAB_antidiag`, files under `Auctions/Partnership/Scalar/`).

**The derivative in k.** The library proves that the integral `JK z k` of
`-log (t (1 - t)) t^(-k) (1 - t)^(-k)` over `[0, z]` is the derivative in `k` of `J z k`
(`Auctions.Extremal.hasDerivAt_J_k`), gives the derivative in `k` of the denominator `DAB A B k`
on the overlap region in closed form (`Auctions.Extremal.hasDerivAt_DAB_k`), and bounds `JK z k`
on `0 <= z <= 1/2` from both sides by truncated sums with an explicit remainder of order `z^N`
(`Auctions.Extremal.JK_lower`, `Auctions.Extremal.JK_upper`, files under
`Auctions/Partnership/Scalar/`).
**Finite instances and laws with finite support.** Two value laws with finite support are the
laws of the two sides of a finite instance at equal shares
(`Auctions.ValueLaw.exists_instance_of_hasFiniteSupport`). For such an instance, its second best
(constraints imposed at the types only) is at most the second best of the two laws at equal
shares (constraints imposed at every value of their intervals), and the two first bests agree
(`Auctions.FinPartnership.Instance.secondBest_le_of_law`). The proof extends a feasible rule of
the instance to all values: between two consecutive types, a mixture of the two neighbouring
rows whose net share is the slope of the utilities between them; below the lowest and above the
highest type, the extreme row or the constant rule `1/2` (files under
`Auctions/Partnership/Sharp/`).

**Reduction to finite instances.** At equal shares, a constant `c` in `[0, 1]` with
`c * I.fb <= I.secondBest` for every finite instance `I` (any number of types on each side) is at
most `rho(1/2)`, the infimum of `SB / FB` over all pairs of value laws with positive first best
(`Auctions.LawTwoPartner.le_rho_half_of_forall_instance`). It combines the two preceding steps
with the characterization of `rho` as the largest lower bound of the ratios. The ratio form,
for every real `c` and over instances with positive first best, is
`Auctions.LawTwoPartner.le_rho_half_of_forall_instance_ratio`
(`Auctions/Partnership/Sharp/Reduction.lean`).

**Interval arithmetic for the kernel.** `Auctions/Analysis/FixedPoint/` is an interval
arithmetic with integer endpoints at a binary scale, evaluated by the Lean kernel with
`decide +kernel` (no `native_decide`): sum, product, quotient, exponential, logarithm and real
power, each with a soundness theorem (`Auctions.FixedPoint.Ivl.exp_sound`,
`Auctions.FixedPoint.Ivl.log_sound`, `Auctions.FixedPoint.Ivl.pow_sound`). It is the tool
used by the covers of the scalar problem below.

**An evaluator of the scalar inequality.** Built on that arithmetic, `checkLeaf P c kind b` is a
test on a box `b` of rational intervals for `(A, B, k)`, run by the kernel with `decide +kernel`.
The library proves that if the test returns `true`, then `c * DAB A B k <= psi A B` at every
point of the box (`Auctions.Scalar.checkLeaf_sound`); likewise `checkUpper` at a rational point
gives `psi a b <= c * DAB a b k` (`Auctions.Scalar.checkUpper_sound`), and `checkAnti` on a box
gives `4 <= c (1 - k) antiS A B k` and `A^(1/k) + B^(1/k) < 1` there
(`Auctions.Scalar.checkAnti_sound`; files under `Auctions/Partnership/Scalar/Eval/`).

**Covers of the scalar problem.** The files under `Auctions/Partnership/Scalar/Cover/` apply
that test to covers of boxes, each box evaluated by the kernel. They prove
`968582/10^6 * DAB A B k <= psi A B` for `A, B` in `[1/2, 1]` and `k` in `[1/32, 1/2]` outside
the open box `(163/200, 7/8)^2 x (3/50, 1/10)` (`Auctions.Scalar.outer_cover`), the convexity
condition along antidiagonals on the closed box (`Auctions.Scalar.anti_cover`),
`968579669716/10^12 * DAB A A k <= psi A A` on the diagonal (`Auctions.Scalar.diag_cover`) and
`psi a a <= 968579669717/10^12 * DAB a a k` at one rational point
(`Auctions.Scalar.upper_point`). The cover files are generated (`scripts/gen_cover.py`); the
generator is not trusted, since Lean checks its output.

**The scalar inequality at `B(1/2)`, its minimum and twelve digits.** From these covers, the
boundary lemmas and the reduction to the diagonal, the library proves
`B(1/2) * Dxy x y k <= psi (x^k) (y^k)` for all `x, y` in `[0, 1]` and `0 < k < 1`
(`Auctions.Extremal.B_half_mul_Dxy_le_psi`); that the infimum `B(1/2)` of
`UB (1/2) x k / FB (1/2) x k` over `0 < x < 1/2`, `0 < k < 1` is attained
(`Auctions.Extremal.B_half_isLeast`); and
`968579669716/10^12 <= B(1/2) <= 968579669717/10^12` (`Auctions.Extremal.B_half_enclosure`;
files `Auctions/Partnership/Scalar/Ratio.lean`, `Scalar/Main.lean`,
`Auctions/Partnership/Extremal/Minimum.lean`, `Extremal/Enclosure.lean`).

**The value at equal shares.** A constant `c` in `[0, 1]` that satisfies the scalar inequality
`c * Dxy x y k <= psi (x^k) (y^k)` for all `x, y` in `[0, 1]` and `0 < k < 1` has
`c * I.fb <= I.secondBest` for every finite instance `I`
(`Auctions.FinPartnership.Instance.mul_fb_le_secondBest`, file
`Auctions/Partnership/Finite/Main.lean`). By the duality step it is enough to find, at each dual
point, a rule with nondecreasing interim net shares whose Lagrangian is at least `c * I.fb`; the
rule that gives the asset to the partner with the larger ironed virtual value, and half to each
at a tie, is such a rule by `Instance.ironed_bound`. With `c = B(1/2)` and the reduction to
finite instances this gives `B(1/2) * FB <= SB` for every pair of value laws
(`Auctions.LawTwoPartner.B_half_mul_firstBest_le_secondBest`). With the upper bound
`Auctions.Extremal.rho_le_B` it gives `rho(1/2) = B(1/2)`
(`Auctions.LawTwoPartner.rho_half_eq`), and with the enclosure of `B(1/2)` it gives
`968579669716/10^12 <= rho(1/2) <= 968579669717/10^12`
(`Auctions.LawTwoPartner.rho_half_enclosure`). The infimum `rho(1/2)` is attained by a pair of
laws of the family (`Auctions.LawTwoPartner.exists_family_ratio_eq_rho_half`; file
`Auctions/Partnership/Sharp/Main.lean`).

## Relation to earlier work

The value at the endpoints is due to Liu, Qin, Ren and Wang (arXiv:2606.03849): `rho(1) =
rho(0) = 1/2`, that is, second-best bilateral trade always realizes at least half of the
first-best gains from trade, and no larger constant is valid. The model of partnership
dissolution is that of Cramton, Gibbons and Klemperer (1987).

On the proof of the value at equal shares, the paper (Section 4.8, "Relation to earlier work")
says the following, and this repository claims nothing beyond it. The plan of bounding the dual
value separately for each value of the multiplier follows Bei, Li, Wu and Zhou
(arXiv:2609.18724), who prove such a per-multiplier bound for bilateral trade; ironing is that of
Myerson (1981); the power laws are the equal-revenue tails that, as the author reads Liu, Qin,
Ren and Wang, are extremal for bilateral trade; and the role of the worst-off types goes back to
Cramton, Gibbons and Klemperer (1987). The method of steps 3 and 4 above is that of Liu, Qin and
Wang (arXiv:2609.37366), who determine the sharp ratio of second-best to first-best total
welfare in bilateral trade and in matching markets, for arbitrary independent priors (their
bound for buyers with monotone hazard rates uses a different reduction). As the author reads
their paper, they fix the multiplier of the budget constraint, iron, reconstruct the values from
the ironed scores by a positive linear operator, and decompose the scores of the two sides at a
common threshold; this reduces their problem to layers, each of which is a pair of power laws
with an atom at an endpoint, described by three parameters. Up to notation these pairs are the
laws of the family here and their reflections, with their parameters `(a, p, r)` in the place
of `(k, B, A)` here. The reconstruction of the values from the scores
by a positive operator, the cut at a common level and the three-parameter family thus appear in
their paper, which precedes this one, and the final step here, a minimization over three
parameters certified by interval arithmetic, has the same form as theirs. In their problem one
side owns the good and the participation constraints bind at the lowest type of the buyer and
at the highest type of the seller. In a partnership the worst-off types are in general interior
and depend on the mechanism, so the dual has to carry an arbitrary distribution over the types
of each partner.

To the author's knowledge the following are new: (i) the dual on finite supports with an
arbitrary, possibly mixed, anchor for each partner (Proposition 4.14); (ii) the reduction to
power-law layers for arbitrary anchors on both sides, which requires thresholds at which the
anchor has put more, less, or exactly as much mass below as the prior, and the splitting of a
type at which the sign changes (Corollary 4.17 and Lemma 4.19); (iii) the treatment of instances
whose virtual values are not monotone, by regularization at the vertices of a polytope
(Lemma 4.22); and (iv) the value of `rho(1/2)`. The theorem of Liu, Qin and Wang concerns total
welfare when one side owns the good, and this one concerns the gains from reallocation under
equal ownership; their theorem does not imply this one and is not used in its proof. The
searches behind the claim that the ratio has not been studied at interior shares are listed
below ("Searches behind the novelty claims"); they cover titles, abstracts and the papers read,
and a result stated inside a paper on another topic can be missed by them.

### What is new and what is not, for the library and the bounds

New, to the author's knowledge (the searches behind each claim are listed below):

- The worst-case ratio of second-best to first-best gains as a function of the ownership shares
  has not been studied before at interior shares. The uniform lower bound
  `2 sqrt(1 - R) / (1 + sqrt(1 - R))`, the explicit family of distributions that gives the upper
  bounds, the value `rho(1/2) = B(1/2)` (machine checked for laws on bounded intervals; in the
  generality of the paper on paper, computer-assisted; see above for what is due to Liu, Qin and
  Wang), and the conjecture that the family is extremal at
  the other interior shares are new.
- The first machine check of the one-half theorem for bilateral trade:
  `Auctions.BilateralTrade.half_firstBest_le_secondBest` proves `FB / 2 <= SB` for every seller
  and buyer distribution with a continuous density that is positive on a compact interval, and
  `Auctions.BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest` shows that no larger
  constant holds for this class. Its discrete core, an induction on the size of the seller's
  support together with an ironing step that refines the grid, differs from the proofs in the
  literature (Liu, Qin, Ren and Wang; Bei, Li, Wu and Zhou; Bergemann, Cai, Wang, Wu and Xu, as
  the author reads them).

Not new:

- The one-half theorem for bilateral trade, and the fact that one half cannot be improved, are
  due to Liu, Qin, Ren and Wang (2026); further proofs of the lower bound are given by Bei, Li,
  Wu and Zhou (2026) and by Bergemann, Cai, Wang, Wu and Xu (2026, for finite supports).
- The two-lot mechanism behind `SB_r >= FB_r / 2` at every share (`TwoPartner.secondBest_ge`)
  is the two-partner case of the reduction of partnership dissolving to bilateral trade of
  Blumrosen and Dobzinski ((Almost) efficient mechanisms for bilateral trading, arXiv:1604.04876,
  Section 5.1; *Games and Economic Behavior* 130, 2021). Their Theorem 5.1: if a dominant-strategy
  incentive compatible, individually rational and budget balanced bilateral mechanism achieves
  an α-approximation to the welfare, there is a partnership mechanism with the same properties
  that achieves an α-approximation to the optimal efficiency, for `n` partners with linear
  values, all distributions and all shares (with their posted price, α = 1 - 1/e). From it they
  conclude that "the extreme-ownership scenario of the partnership dissolving problem is actually
  the hardest to solve" (their Section 1.2). Their benchmark is welfare, the expected highest
  value; ours is the gains from trade, which subtract the value of the status quo
  `E[r v1 + (1 - r) v2]`. For nonnegative values a guarantee for the gains implies the same
  guarantee for welfare, not conversely, so their bounds say nothing about the ratio studied here, and by their Appendix B.1
  no dominant-strategy, ex post budget balanced and individually rational mechanism guarantees
  any constant fraction of the gains in bilateral trade. Their construction and their conclusion
  carry over to gains and the second best (Theorem 3.1 of the paper and the discussion after it).
- The Myerson–Satterthwaite impossibility theorem has been formalized in Lean before (all
  accessed 30 November 2026): for continuous types with atomless laws on compact intervals by
  Arthur F. Ramos
  ([Arthur742Ramos/myerson-satterthwaite-lean](https://github.com/Arthur742Ramos/myerson-satterthwaite-lean),
  described in the Hexagon preprint
  [hexagon:2610.00001v1](https://hexagonmath.org/2610.00001v1), "A Lean Formalization of
  Myerson-Satterthwaite Impossibility for Continuous Bilateral Trade"); for continuous positive
  densities in facebookresearch/atlas-lean
  ([pull request 9802](https://github.com/facebookresearch/atlas-lean/pull/9802)); and for
  dominant-strategy mechanisms in the same repository
  ([pull request 7680](https://github.com/facebookresearch/atlas-lean/pull/7680), deterministic
  mechanisms; [pull request 10677](https://github.com/facebookresearch/atlas-lean/pull/10677),
  trade probabilities and net transfers). This library proves the Myerson–Satterthwaite
  characterization of implementable trade rules (`Auctions.BilateralTrade.implementable_iff`)
  independently, for its class of distributions.
- Concavity in the ownership structure is known in related settings (Loertscher and Wasser 2019),
  and the existence of an ownership structure at which the first best is attainable is known in
  closely related forms (Che 2006; Schweizer 2006; Segal and Whinston 2011; Figueroa and Skreta
  2012; Loertscher and Wasser 2019). The paper includes short proofs in its notation, and the
  library formalizes them, because the new bounds are built on them.

#### Searches behind the novelty claims

All on 30 November 2026; details in the paper, footnote 1 and Section 11.

- Interior shares: the arXiv API (metadata search for "partnership dissolution", and for
  "partnership" with "dissolution", "dissolving" or "dissolve"); two web searches combining
  partnership dissolution with second best, first best, gains from trade, worst-case ratio,
  approximation and ownership shares; a survey of the literature on second-best and first-best
  gains in bilateral trade (arXiv queries, web searches, the papers on the constant 1/2); the
  reading of Section 5 of Blumrosen and Dobzinski. The only guarantees found at interior shares
  are Blumrosen and Dobzinski's, for welfare.
- Machine check: GitHub repository search ("Myerson-Satterthwaite lean", "myerson
  satterthwaite", "bilateral trade lean", "bilateral-trade lean", "gains from trade lean",
  "second-best bilateral trade"); GitHub code search for Lean files with `secondBest` and
  `firstBest`; the issues and pull requests of facebookresearch/atlas-lean ("Myerson",
  "Satterthwaite", "bilateral trade", "gains from trade", "second best"); Hexagon's site search
  ("Myerson-Satterthwaite"); a file-name scan of gametheoryinlean/EconCSLib; four web searches.
  None found a formalization of the one-half theorem or of any second-best bound. Private
  repositories, other proof assistants under other names, and later work are not covered.

## What would strengthen the result

- **An independent specialist's reading.** The proof has not yet been read line by line by an
  independent specialist. The steps that most need it are the new ones: the dual with arbitrary
  anchors, the two-sided reduction to power-law layers, and the regularization of irregular
  instances (Sections 4.9 to 4.12 of the paper).
- **A rerun on a second machine.** All runs of the two programs so far were made on one machine
  with one Python interpreter (CPython 3.14). A rerun on another machine, with another
  interpreter (for example PyPy), or a port to another language or interval library, would
  remove that common dependency.
- **A wider Lean formalization.** The Lean proof described above covers value laws on bounded
  intervals. Lean proofs for laws with finite means and unbounded supports, of the strict upper
  inequality, of the uniqueness of the minimizing instance and of the admissibility of the
  minimizing parameters would make the whole of Theorem 4.12 machine checked.

## Origin and attribution

This repository continues
[AsianJeff2/partnership-dissolution-lean](https://github.com/AsianJeff2/partnership-dissolution-lean)
by the same author, which holds the bounds `7/8 <= rho(1/2) <= 0.968582`, the Lean library and an
earlier draft of the paper. The Lean formalization of the value at equal shares (the files under
`Auctions/Partnership/Finite/`, `Auctions/Partnership/Scalar/` and `Auctions/Partnership/Sharp/`,
with the files that support them) was written in this repository; the rest of the Lean code
comes from that repository, and the Lean library keeps its name `Auctions`. This repository
adds the value at equal shares: the working draft of the paper, the two certificate programs,
the Lean proof for laws on bounded intervals and this presentation.

## How to cite

```bibtex
@misc{park2026equalpartnership,
  author       = {Park, Michael},
  title        = {Ownership and the Worst-Case Efficiency of Partnership Dissolution},
  year         = {2026},
  note         = {Working draft; the value at equal shares is machine checked in Lean for laws on bounded intervals, and proved on paper, with a computer-assisted step, for laws with finite means},
  howpublished = {\url{https://github.com/AsianJeff2/equal-partnership-sharp-constant}}
}

@misc{park2026partnershiplean,
  author       = {Park, Michael},
  title        = {Partnership dissolution in {Lean}},
  year         = {2026},
  howpublished = {\url{https://github.com/AsianJeff2/partnership-dissolution-lean}}
}
```

## References

The results build on the following papers (the full bibliography is in the paper).

- Myerson, R. B. and M. A. Satterthwaite (1983). Efficient mechanisms for bilateral trading.
  *Journal of Economic Theory* 29(2), 265–281.
- Cramton, P., R. Gibbons and P. Klemperer (1987). Dissolving a partnership efficiently.
  *Econometrica* 55(3), 615–632.
- Blumrosen, L. and S. Dobzinski (2021). (Almost) efficient mechanisms for bilateral trading.
  *Games and Economic Behavior* 130, 369–383. Preprint arXiv:1604.04876 (version 3, 2018), whose
  section and theorem numbers are cited here.
- Liu, Z., Y. Qin, Z. Ren and Z. Wang (2026). Second-best bilateral trade is 1/2 efficient.
  arXiv:2606.03849.
- Bei, X., B. Li, W. Wu and S. Zhou (2026). Second-best gains from trade in matching markets.
  arXiv:2609.18724.
- Bergemann, D., Y. Cai, K. Wang, J. Wu and R. Xu (2026). Second-best trade is half efficient in
  multidimensional markets. arXiv:2611.14489.
- Liu, Z., Y. Qin and Z. Wang (2026). From bilateral trade to matching markets: sharp gains from
  trade. arXiv:2609.30702.
- Liu, Z., Y. Qin and Z. Wang (2026). Sharp second-best welfare in bilateral and matching
  markets. arXiv:2609.37366.
- Myerson, R. B. (1981). Optimal auction design. *Mathematics of Operations Research* 6(1),
  58–73.
- Segal, I. and M. D. Whinston (2011). A simple status quo that ensures participation (with
  application to efficient bargaining). *Theoretical Economics* 6(1), 109–125.
- Figueroa, N. and V. Skreta (2012). Asymmetric partnerships. *Economics Letters* 115(2),
  268–271.
- Loertscher, S. and C. Wasser (2019). Optimal structure and dissolution of partnerships.
  *Theoretical Economics* 14(3), 1063–1114.
- Che, Y.-K. (2006). Beyond the Coasian irrelevance: asymmetric information. Unpublished lecture
  notes, Columbia University.
- Schweizer, U. (2006). Universal possibility and impossibility results. *Games and Economic
  Behavior* 57(1), 73–85.
- Chatterjee, K. and W. Samuelson (1983). Bargaining under incomplete information. *Operations
  Research* 31(5), 835–851.
- de Moura, L. and S. Ullrich (2021). The Lean 4 theorem prover and programming language. In
  *Automated Deduction – CADE 28*, LNCS 12699, 625–635.
- The mathlib Community (2020). The Lean mathematical library. In *Proceedings of the 9th ACM
  SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 367–381.

## Author

Michael Park

## License

Apache License 2.0. See `LICENSE`.
