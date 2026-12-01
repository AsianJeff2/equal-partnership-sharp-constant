# Fixed-point interval arithmetic for evaluation by the kernel

Target (`Auctions/Analysis/FixedPoint/`): intervals with integer endpoints at the scale `2 ^ P`,
with computable operations that round outward and a soundness theorem for each, so that a real
inequality can be proved by evaluating a Boolean test with `decide +kernel`.

Notation. `S = 2 ^ P`. An interval `a = [lo, hi]` (integers) contains the real `r` when
`lo ≤ r * S ≤ hi`. `⌊ ⌋`, `⌈ ⌉` are rounding down and up. `W` is a working scale `2 ^ W` with
guard bits.

## 0. Files

| file | content | open statements |
|---|---|---|
| `Round.lean` | `shrUp`, `divUp`, `natMax`, `mulFl`, `mulCl` on `ℕ` (R1 to R6) | 6 |
| `IntOps.lean` | `negOf`, `subNat`, `iadd`, `ineg`, `intLe`, `intNeg`, `natOf` (I1 to I6) | 6 |
| `IntRound.lean` | `shrDownInt`, `shrUpInt`, `divLo`, `divHi` (Q1 to Q4) | 4 |
| `Basic.lean` | `Ivl`, `Contains`, `ofDiv`, `ofRat`, sum, quotient, tests (B1 to B10) | 10 |
| `Mul.lean` | `mul`, `sqr` (M1 to M6) | 6 |
| `ExpSeries.lean` | Horner form of the exponential series, squarings (E1 to E7) | 7 |
| `Exp.lean` | `expI`, `expWith` (E8 to E13, headline `exp_sound`) | 6 |
| `LogSeries.lean` | series of `log ((1 + u) / (1 - u))`, `logRatioLo`, `logRatioHi` (L1 to L7) | 7 |
| `Log.lean` | `logI`, `logWith` (L8 to L14, headline `log_sound`) | 7 |
| `Pow.lean` | `powI`, `powOk` (P1, headline `pow_sound`) | 2 |
| `Series.lean` | truncated power series, recursively computed coefficient (S1 to S6) | 6 |
| `Bench.lean` | nine enclosures checked by the kernel | 0 |

Dependencies between files: `Round → IntOps → IntRound → Basic → Mul → Series`;
`Round → ExpSeries`, `Basic + ExpSeries → Exp`; `Round → LogSeries`, `Basic + LogSeries → Log`;
`Exp + Log + Mul → Pow → Bench`. The statements of a file use only statements of earlier files,
so the files can be proved independently.

## 1. Design for the kernel

The kernel evaluates `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.shiftLeft`,
`Nat.shiftRight`, `Nat.ble`, `Nat.log2` on binary numerals in one step each, and spends about one
microsecond on every other reduction step (unfolding a definition, a case analysis). Hence:

* the natural-number primitives are called directly, not through `+`, `*`, `/`;
* integers are analysed with `Int.casesOn` once, and the work is done on the magnitudes;
* loops are written with `Nat.rec` (three to four times fewer steps per iteration than the
  compiled form of a recursive definition); their unfolding equations are `rfl` lemmas;
* `exp` and `log` are increasing, so their intervals are computed from one evaluation at each
  endpoint with rounding in one direction, in natural numbers, not with interval operations;
* every fast function has a statement that compares it with the plain mathematical expression,
  and the soundness proofs use only these statements.

## 2. Rounding primitives (`Round.lean`, `IntOps.lean`, `IntRound.lean`)

**R1 `shr_mul_le`.** `(n >>> s) * 2 ^ s ≤ n`. *Proof.* `n >>> s = n / 2 ^ s` and
`(n / d) * d ≤ n`.

**R2 `le_shrUp_mul`, R3 `le_divUp_mul`.** `n ≤ shrUp n s * 2 ^ s`, and `n ≤ divUp n d * d` for
`0 < d`. *Proof.* `divUp n d = (n + (d - 1)) / d`; from `m = (m / d) * d + m % d` with
`m = n + d - 1` and `m % d ≤ d - 1`: `(m / d) * d ≥ n`. `shrUp` is the case `d = 2 ^ s`.

**R4 `natMax_eq`, R5 `mulFl_le`, R6 `le_mulCl`.** `natMax m n = max m n`;
`mulFl m n P * S ≤ m * n ≤ mulCl m n P * S` over the reals. *Proof.* R1 and R2 at `m * n`, cast.

**I1 to I6.** `negOf n = -n`, `subNat m n = m - n`, `iadd x y = x + y`, `ineg x = -x`,
`intLe x y = true ↔ x ≤ y`, `intNeg x = true ↔ x < 0`. *Proof.* Case analysis on the constructors
`Int.ofNat`, `Int.negSucc` (and on the Boolean `Nat.ble`); each case is linear integer arithmetic.

**Q1 `shrDownInt_mul_le`, Q2 `le_shrUpInt_mul`.**
`shrDownInt x s * 2 ^ s ≤ x ≤ shrUpInt x s * 2 ^ s`.
*Proof.* For `x ≥ 0`: R1, R2. For `x = -(n + 1)`: `shrDownInt x s = -(n / 2 ^ s + 1)` and
`n + 1 ≤ (n / 2 ^ s + 1) * 2 ^ s`; `shrUpInt x s = -((n + 1) / 2 ^ s)` and R1.

**Q3 `divLo_le`, Q4 `le_divHi`.** For `0 < dl ≤ σ ≤ dh` (σ real) and an integer `x`:
if `x ≤ t` then `divLo x P dl dh ≤ t * S / σ`; if `t ≤ x` then `t * S / σ ≤ divHi x P dl dh`.
*Proof.* For `x ≥ 0` the quotient `x * S / σ` decreases in `σ`, so the lower bound divides by `dh`
(rounded down) and the upper bound by `dl` (rounded up); for `x < 0` the roles are exchanged and
the roundings are those of the magnitude, exchanged. Each case is R1 or R3 and one division
inequality.

## 3. Basic operations (`Basic.lean`)

**B1 `ofDiv_sound`, B2 `ofRat_sound`.** `ofDiv P n d` contains `n / d` for `0 < d`;
`ofRat P q` contains `q`. *Proof.* Q3, Q4 with `x = t = n`, `σ = dl = dh = d`; `q = num / den`.

**B3 `add_sound`, B4 `neg_sound`, B5 `sub_sound`.** *Proof.* I3, I4 and addition of the bounds.

**B6 `divPos_sound`.** If `a` contains `r`, `b` contains `s` and `0 < b.lo`, then `a.divPos P b`
contains `r / s`. *Proof.* `σ = s * S ∈ [b.lo, b.hi]`, `σ > 0`, and
`(r / s) * S = (r * S) * S / σ`; Q3 at `x = a.lo ≤ r * S`, Q4 at `x = a.hi ≥ r * S`.

**B7 `lt_of_ltB`, B8 `le_of_leB`, B9 `le_of_ratLeB`, B10 `le_of_leRatB`.** The tests
`a.hi + 1 ≤ b.lo`, `a.hi ≤ b.lo`, `n * S ≤ a.lo * d`, `a.hi * d ≤ n * S` imply `r < s`, `r ≤ s`,
`n / d ≤ r`, `r ≤ n / d`. *Proof.* I5, the two containments, division by `S > 0` (and `d > 0`).

## 4. Product and square (`Mul.lean`)

**M1 `contains_of_mul_bounds`.** If `lo * S ≤ (r * S) * (s * S) ≤ hi * S` then `[lo, hi]`
contains `r * s`. *Proof.* Divide by `S`.

**M2 `mulPos_sound`, M3 `mulMix_sound`, M4 `mulNeg_sound`.** Soundness of the product when the
first factor is `[al, ah]`, `[-(al + 1), ah]`, `[-(al + 1), -(ah + 1)]` (`al`, `ah` natural).
*Proof.* Let `x = r * S`, `y = s * S`. For each sign pattern of `b` (`b.lo ≥ 0`; `b.lo < 0 ≤ b.hi`;
`b.hi < 0`; the fourth pattern contradicts `b.lo ≤ b.hi`) the product `x * y` lies between two
corner products, for instance `al * bl ≤ x * y ≤ ah * bh` when both are nonnegative; when both
intervals contain zero the bounds are `-max ((al + 1) * bh, ah * (bl + 1))` and
`max ((al + 1) * (bl + 1), ah * bh)`, by the signs of `x` and `y`. R5, R6, I1 and M1 finish.

**M5 `mul_sound`.** *Proof.* Case analysis on the signs of `a.lo`, `a.hi`; M2, M3, M4.

**M6 `sqr_sound`.** `a.sqr P` contains `r ^ 2`. *Proof.* As M2 to M4 with `y = x`; when `a`
contains zero, `0 ≤ x ^ 2 ≤ max ((al + 1) ^ 2, ah ^ 2)`.

## 5. Exponential (`ExpSeries.lean`, `Exp.lean`)

`expH t n y` applies `y ↦ 1 + t * y / j` for `j = n, …, 1`.

**E1 `expH_eq`.** `expH t n y = ∑ m < n, t ^ m / m! + y * t ^ n / n!`. *Proof.* Induction on `n`
for all `y`: `expH t (n + 1) y = expH t n (1 + t * y / (n + 1))`, and
`(1 + t * y / (n + 1)) * t ^ n / n! = t ^ n / n! + y * t ^ (n + 1) / (n + 1)!`.

**E2 `expH_le_exp`.** For `0 ≤ t`: `expH t n 1 ≤ exp t`. *Proof.* By E1 it is the partial sum
with `n + 1` terms; partial sums of the exponential series are below `exp t` for `t ≥ 0`
(`Real.sum_le_exp_of_nonneg`).

**E3 `exp_le_expH`.** For `0 ≤ t ≤ 1`: `exp t ≤ expH t (n + 1) 2`. *Proof.* `Real.exp_bound'`:
`exp t ≤ ∑ m < n + 1, t ^ m / m! + t ^ (n + 1) * (n + 2) / ((n + 1)! * (n + 1))`, and
`(n + 2) / (n + 1) ≤ 2`; E1.

**E4 `expHornerLo_le`, E5 `le_expHornerHi`.** With `T ≤ t * 2 ^ W`, `h ≤ y * 2 ^ W`, `t, y ≥ 0`:
`expHornerLo W T n h ≤ expH t n y * 2 ^ W`; with the reversed hypotheses
`expH t n y * 2 ^ W ≤ expHornerHi W T n h`. *Proof.* Induction on `n` for all `h`, `y`: one step
maps `h` to `2 ^ W + ⌊⌊T * h / 2 ^ W⌋ / (n + 1)⌋ ≤ (1 + t * y / (n + 1)) * 2 ^ W` (rounding up
for E5, by R2, R3), and the new `y` is nonnegative.

**E6 `sqDown_le`, E7 `le_sqUp`.** With `0 ≤ x`: `y ≤ x * 2 ^ W` implies
`sqDown W n y ≤ x ^ (2 ^ n) * 2 ^ W`, and the reverse for `sqUp`. *Proof.* Induction on `n` for
all `y`, `x`: `⌊y ^ 2 / 2 ^ W⌋ ≤ x ^ 2 * 2 ^ W` (R1; R2 for `sqUp`), then the hypothesis at `x ^ 2`.

**E8 `expCoreLo_le`, E9 `le_expCoreHi`.** With `0 ≤ t` and `T ≤ t * 2 ^ W`:
`expCoreLo W k N T ≤ exp (t * 2 ^ k) * 2 ^ W`; with `0 ≤ t ≤ 1` and `t * 2 ^ W ≤ T`:
`exp (t * 2 ^ k) * 2 ^ W ≤ expCoreHi W k N T`. *Proof.* E4 from the start value `1` with E2 (E5
from the start value `2` with E3), then E6 (E7) with `x = exp t`, and `exp t ^ (2 ^ k) =
exp (2 ^ k * t)`.

**E10 `pow_le_expCoreLo`.** `2 ^ W ≤ expCoreLo W k N T`. *Proof.* Every Horner step returns
`2 ^ W + _`; a squaring of `y ≥ 2 ^ W` returns `⌊y ^ 2 / 2 ^ W⌋ ≥ 2 ^ W`.

**E11 `le_expK`.** `v ≤ 2 ^ (P + expK P k0 v)`. *Proof.* `v < 2 ^ (log2 v + 1)` and
`log2 v + 1 ≤ P + k0 + (log2 v + 1 - P)`.

**E12 `expDown_le`, E13 `le_expUp`.** If `x ≤ r * S` then `expDown P k0 N g x ≤ exp r * S`; if
`r * S ≤ x` then `exp r * S ≤ expUp P k0 N g x`. *Proof.* For `x = v ≥ 0`: `k = expK P k0 v`,
`W = P + k + g`, `t = v / 2 ^ (P + k) ≤ 1` (E11), `T = v * 2 ^ g = t * 2 ^ W` exactly and
`t * 2 ^ k = v / S`; E8 (E9), the final shift by `k + g` (R1, R2) and monotonicity of `exp`. For
`x = -(v + 1)`: `exp (x / S) = 1 / exp ((v + 1) / S)`; the lower bound is
`⌊2 ^ (P + W) / D⌋` with `D` the upper bound of `exp ((v + 1) / S) * 2 ^ W` (E9), the upper bound
is `⌈2 ^ (P + W) / D'⌉` with `D'` the lower bound (E8), positive by E10.

**Headline `exp_sound`** (and `expWith_sound` for all parameters). If `a` contains `r`, then
`a.expI P` contains `exp r`. *Proof.* E12 at `a.lo`, E13 at `a.hi`. The two range hypotheses of
the statement are not needed, because the number of squarings adapts to the endpoints (E11).

## 6. Logarithm (`LogSeries.lean`, `Log.lean`)

`atanhH w n y` applies `y ↦ 1 / (2 * j + 1) + w * y` for `j = n - 1, …, 0`.

**L1 `atanhH_eq`.** `atanhH w n y = ∑ j < n, w ^ j / (2 * j + 1) + y * w ^ n`. *Proof.* Induction.

**L2 `two_mul_atanhH_le_log`.** For `0 ≤ u < 1`:
`2 * u * atanhH (u ^ 2) n 0 ≤ log ((1 + u) / (1 - u))`. *Proof.* The series
`log (1 + u) - log (1 - u) = ∑ k, 2 * u ^ (2 * k + 1) / (2 * k + 1)`
(`Real.hasSum_log_sub_log_of_abs_lt_one`) has nonnegative terms, so its partial sums are below
its sum; L1.

**L3 `log_le_two_mul_atanhH`.** For `0 ≤ u`, `u ^ 2 ≤ 1 / 2`:
`log ((1 + u) / (1 - u)) ≤ 2 * u * atanhH (u ^ 2) n (2 / (2 * n + 1))`. *Proof.* The tail from
the index `n` is at most `2 * u * (u ^ 2) ^ n / (2 * n + 1) * ∑ k, (u ^ 2) ^ k` and
`1 / (1 - u ^ 2) ≤ 2`; L1.

**L4 `atanhHornerLo_le`, L5 `le_atanhHornerHi`.** As E4, E5 for the steps
`h ↦ ⌊2 ^ W / (2 * j + 1)⌋ + ⌊w * h / 2 ^ W⌋` and their rounding up.

**L6 `logRatioLo_le`, L7 `le_logRatioHi`.** For natural `0 < q ≤ p`:
`logRatioLo W J p q ≤ log (p / q) * 2 ^ W`; if moreover `p ≤ 2 * q`:
`log (p / q) * 2 ^ W ≤ logRatioHi W J p q`. *Proof.* `u = (p - q) / (p + q) ∈ [0, 1)` and
`(1 + u) / (1 - u) = p / q`. The quotient `U` rounded down (up) bounds `u * 2 ^ W`, its square
rounded the same way bounds `u ^ 2 * 2 ^ W`; L4 with L2 (L5 with L3, where `p ≤ 2 * q` gives
`u ≤ 1 / 3`, so `u ^ 2 ≤ 1 / 2`), and the final product `2 * U * H / 2 ^ W` rounded the same way.

**L8 `ln2Lo_le`, L9 `le_ln2Hi`.** `ln2Lo W J ≤ log 2 * 2 ^ W ≤ ln2Hi W J`. *Proof.* L6, L7 at
`p = 2`, `q = 1`.

**L10 `logLoW_le`, L11 `le_logHiW`.** For `0 < v`:
`logLoW P W J J2 v ≤ log (v / S) * 2 ^ W ≤ logHiW P W J J2 v`. *Proof.* With `b = log2 v`,
`2 ^ b ≤ v < 2 ^ (b + 1)`. Either `log (v / S) = log (v / 2 ^ b) + (b - P) * log 2`, bounded by L6,
L7 (`q = 2 ^ b ≤ p = v ≤ 2 * q`), or `log (v / S) = (b + 1 - P) * log 2 - log (2 ^ (b + 1) / v)`,
bounded by L6, L7 (`q = v ≤ p = 2 ^ (b + 1) ≤ 2 * q`); both hold for every `v`, so the Boolean
that selects the form plays no role. The integer `b - P` is the difference of the truncated
differences `b ∸ P` and `P ∸ b`; the positive one multiplies the bound of `log 2` in the
direction of the estimate, the negative one the opposite bound (L8, L9); I2.

**L12 `logDown_le`, L13 `le_logUp`.** If `0 < x ≤ r * S` then `logDown P g J J2 x ≤ log r * S`;
if `0 < r`, `0 < x` and `r * S ≤ x` then `log r * S ≤ logUp P g J J2 x`. *Proof.* L10 (L11) at
`W = P + g`, the rounding Q1 (Q2) by `g` places, and monotonicity of `log` on positive numbers.

**L14 `logWith_sound`, headline `log_sound`.** If `a` contains `r` and `0 < a.lo`, then
`a.logI P` contains `log r`. *Proof.* `r > 0` and `a.hi ≥ a.lo > 0`; L12, L13.

## 7. Powers (`Pow.lean`)

**P1 `powOk_iff`.** `a.powOk P b = true` if and only if the interval `b * log a` lies in
`[-128 * S, 128 * S]`. *Proof.* I5, I1.

**Headline `pow_sound`.** If `a` contains `r`, `b` contains `s`, `0 < a.lo` and
`a.powOk P b = true`, then `a.powI P b` contains `r ^ s`. *Proof.* `r > 0`, so
`r ^ s = exp (log r * s)`; `log_sound`, M5 and `exp_sound` with the bounds of P1.

## 8. Truncated power series (`Series.lean`)

`powerSeries P next z N c0` runs the state (index, coefficient, power, sum) through
`(n, c, zn, acc) ↦ (n + 1, next n c, zn * z, acc + c * zn)` from `(0, c0, 1, 0)`.

**S1 `one_sound`, S2 `zero_sound`.** `[S, S]` contains `1`, `[0, 0]` contains `0`.

**S3 `powerSeriesFrom_sound`.** If the state encloses `c n`, `x ^ n` and `A`, and `next` is sound
for the recursion of the coefficients, the result after `N` steps encloses
`A + ∑ i < N, c (n + i) * x ^ (n + i)`. *Proof.* Induction on `N` for all states; one step uses
B3 and M5 twice.

**S4 `powerSeries_sound`.** The result encloses `∑ n < N, c n * x ^ n`. *Proof.* S3 at `n = 0`.

**S5 `powerSeries_lo_le`.** If `c n ≥ 0`, `x ≥ 0` and the series has the sum `L`, the lower end
is at most `L * S`. *Proof.* Partial sums of a series with nonnegative terms are below its sum.

**S6 `powerSeries_contains_of_tail`.** If moreover `(L - ∑ n < N, c n * x ^ n) * S ≤ τ`, the
interval with the upper end raised by `τ` contains `L`. *Proof.* S4, S5, I3.

## 9. Measurements (`Bench.lean`)

Enclosures between consecutive decimal fractions, checked by `decide +kernel`, of `exp 1`,
`log 2` and `(11 / 13) ^ (1 / 13)`: 12 digits at `P = 48`, 17 digits at `P = 64`, 30 digits at
`P = 110`. Default parameters: exponential with 8 base squarings, `P / 9 + 2` Horner steps and 10
guard bits; logarithm with 12 guard bits, `2 * (P + 12) / 9 + 1` terms and `(P + 12) / 3 + 1`
terms for `log 2`. The intervals of `exp 1` and `log 2` have width one unit of `2 ^ (-P)`, that
of the power two units.
