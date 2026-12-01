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
| `Round.lean` | `shrUp`, `divUp`, `natMax`, `mulFl`, `mulCl` on `ℕ` (R0 to R6) | 6 |
| `IntOps.lean` | `negOf`, `subNat`, `iadd`, `ineg`, `intLe`, `intNeg`, `natOf` (I1 to I6) | 6 |
| `IntRound.lean` | `shrDownInt`, `shrUpInt`, `divLo`, `divHi` (Q1 to Q4) | 4 |
| `Basic.lean` | `Ivl`, `Contains`, `ofDiv`, `ofRat`, sum, quotient, tests (B1 to B10) | 10 |
| `Mul.lean` | `mul`, `sqr` (M0 to M6) | 12 |
| `ExpSeries.lean` | Horner form of the exponential series, squarings (E1 to E7) | 7 |
| `Exp.lean` | `expI`, `expWith` (E8 to E13, headline `exp_sound`) | 14 |
| `LogSeries.lean` | series of `log ((1 + u) / (1 - u))`, `logRatioLo`, `logRatioHi` (L1 to L7) | 14 |
| `Log.lean` | `logI`, `logWith` (L8 to L14, headline `log_sound`) | 13 |
| `Pow.lean` | `powI`, `powOk`, `rangeOk` (P1, P2, headline `pow_sound`) | 2 |
| `Series.lean` | truncated power series, recursively computed coefficient (S1 to S6) | 6 |
| `Bench.lean` | nine enclosures checked by the kernel | 0 |

Dependencies between files: `Round → IntOps → IntRound → Basic → Mul → Series`;
`Round → ExpSeries`, `Basic + ExpSeries → Exp`; `Round → LogSeries`, `Basic + LogSeries → Log`;
`Exp + Log + Mul → Pow → Bench`. The statements of a file use only statements of earlier files,
so the files can be proved independently. The product and the square are in `Mul.lean`, which
imports `Basic.lean`: a file that needs `mul_sound` imports `Mul.lean` (or `Pow.lean`,
`Series.lean`). A statement that is at most one step from earlier statements carries its proof
already (`shl_one`, `shl_two`, the two real bounds M0, `pow_le_expNatLo`, `cast_sub_sub_cast`,
`powOk_iff`, `expWith_sound` and the three headlines), so the counts are those of the open ones.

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

**R0 `shl_one`, `shl_two`.** `1 <<< s = 2 ^ s` and `2 <<< s = 2 ^ (s + 1)` (proved).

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

**M0 `neg_max_le_mul_of_mem`, `mul_le_max_of_mem`** (proved). For real `x ∈ [-A, B]`,
`y ∈ [-C, D]` with `A, B, C, D ≥ 0`: `-max (A * D, B * C) ≤ x * y ≤ max (A * C, B * D)`.
*Proof.* By the signs of `x` and `y`: in each of the four cases one corner product bounds
`x * y`; the upper bound is the lower bound at `-y`.

**M1a endpoint statements.** For natural `m`, `n` and real `z`:
`ofNat_mulFl_le`: `m * n ≤ z` implies `⌊m * n / S⌋ * S ≤ z`;
`negOf_mulCl_le`: `-(m * n) ≤ z` implies `-⌈m * n / S⌉ * S ≤ z`;
`le_ofNat_mulCl`: `z ≤ m * n` implies `z ≤ ⌈m * n / S⌉ * S`;
`le_negOf_mulFl`: `z ≤ -(m * n)` implies `z ≤ -⌊m * n / S⌋ * S`;
`negOf_shrUp_natMax_le`, `le_ofNat_shrUp_natMax`: the same for `-⌈max (m * n, m' * n') / S⌉`
and `⌈max (m * n, m' * n') / S⌉`. *Proof.* R5, R6 (R2 and R4 for the maxima) and I1; each is a
few lines.

**M2 `mulPos_sound`, M3 `mulMix_sound`, M4 `mulNeg_sound`.** Soundness of the product when the
first factor is `[al, ah]`, `[-(al + 1), ah]`, `[-(al + 1), -(ah + 1)]` (`al`, `ah` natural).
*Proof.* Let `x = r * S`, `y = s * S`. For each sign pattern of `b` (`b.lo ≥ 0`; `b.lo < 0 ≤ b.hi`;
`b.hi < 0`; the fourth pattern contradicts `b.lo ≤ b.hi`) the product `x * y` lies between two
corner products, for instance `al * bl ≤ x * y ≤ ah * bh` when both are nonnegative, and the
case is M1 applied to two statements of M1a at these corner bounds; when both intervals contain
zero the bounds are those of M0 with `A = al + 1`, `B = ah`, `C = bl + 1`, `D = bh`.

**M5 `mul_sound`.** *Proof.* Case analysis on the signs of `a.lo`, `a.hi`; M2, M3, M4.

**M6 `sqr_sound`.** `a.sqr P` contains `r ^ 2`. *Proof.* As M2 to M4 with `y = x`; when `a`
contains zero, `0 ≤ x ^ 2 ≤ max ((al + 1) ^ 2, ah ^ 2)` (M0 with `A = C`, `B = D`).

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

**E11a `expNatLo_le`, `le_expNatHi`, `pow_le_expNatLo`.** With `W = P + k + g`:
`expNatLo P N g k v ≤ exp (v / S) * 2 ^ W`; if `v ≤ 2 ^ (P + k)` then
`exp (v / S) * 2 ^ W ≤ expNatHi P N g k v`; and `2 ^ W ≤ expNatLo P N g k v`. *Proof.* The reduced
argument `t = v / 2 ^ (P + k)` is exact at the scale `2 ^ W`: `T = v * 2 ^ g = t * 2 ^ W`, and
`t * 2 ^ k = v / S`; E8 (E9, with `t ≤ 1` from the hypothesis); E10.

**E11b `div_le_exp_neg`, `exp_neg_le_divUp`.** For a natural `D` and a real `y`: if
`exp y * 2 ^ W ≤ D` then `⌊2 ^ (P + W) / D⌋ ≤ exp (-y) * S`; if `0 < D ≤ exp y * 2 ^ W` then
`exp (-y) * S ≤ ⌈2 ^ (P + W) / D⌉`. *Proof.* `exp (-y) = 1 / exp y`, rounding of the quotient (R3
for the second), and one division inequality.

**E12a the four endpoint statements.** `expDown_ofNat_le`: `expDown P k0 N g v ≤ exp (v / S) * S`
for a natural `v`; `expDown_negSucc_le`: `expDown P k0 N g (-(v + 1)) ≤ exp (-(v + 1) / S) * S`;
`le_expUp_ofNat`, `le_expUp_negSucc`: the reverse inequalities for `expUp`. *Proof.* For `v ≥ 0`:
`k = expK P k0 v`, E11a (with E11 for the hypothesis of the upper bound) and the final shift by
`k + g` (R1, R2). For `-(v + 1)`: E11a at `v + 1` and E11b at `y = (v + 1) / S`; the divisor of
the upper bound is positive by `pow_le_expNatLo`.

**E12 `expDown_le`, E13 `le_expUp`.** If `x ≤ r * S` then `expDown P k0 N g x ≤ exp r * S`; if
`r * S ≤ x` then `exp r * S ≤ expUp P k0 N g x`. *Proof.* Case analysis on the sign of `x`, E12a
and monotonicity of `exp`.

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

**L2a `hasSum_atanh_series`.** For `0 ≤ u < 1` the series with the terms
`2 * u * ((u ^ 2) ^ j / (2 * j + 1))` has the sum `log ((1 + u) / (1 - u))`. *Proof.* The series
of mathlib with its terms rewritten; L2 is its consequence for partial sums.

**L2b `sub_sum_le_two_mul_of_geometric`.** If `f` has the sum `L`, `c ≥ 0`, `0 ≤ ρ ≤ 1 / 2` and
`f (j + n) ≤ c * ρ ^ j` for all `j`, then `L - ∑ i < n, f i ≤ 2 * c`. *Proof.* The tail
`j ↦ f (j + n)` has the sum `L - ∑ i < n, f i` (`hasSum_nat_add_iff'`); it is dominated termwise
by the geometric series with the sum `c / (1 - ρ) ≤ 2 * c` (`hasSum_le`).

**L2c `log_sub_sum_le`.** For `0 ≤ u`, `u ^ 2 ≤ 1 / 2`:
`log ((1 + u) / (1 - u)) - ∑ j < n, 2 * u * ((u ^ 2) ^ j / (2 * j + 1)) ≤
2 * (2 * u * ((u ^ 2) ^ n / (2 * n + 1)))`. *Proof.* L2a and L2b with `ρ = u ^ 2`,
`c = 2 * u * (u ^ 2) ^ n / (2 * n + 1)`, since `2 * (j + n) + 1 ≥ 2 * n + 1`.

**L3 `log_le_two_mul_atanhH`.** For `0 ≤ u`, `u ^ 2 ≤ 1 / 2`:
`log ((1 + u) / (1 - u)) ≤ 2 * u * atanhH (u ^ 2) n (2 / (2 * n + 1))`. *Proof.* L1 and L2c.

**L4 `atanhHornerLo_le`, L5 `le_atanhHornerHi`.** As E4, E5 for the steps
`h ↦ ⌊2 ^ W / (2 * j + 1)⌋ + ⌊w * h / 2 ^ W⌋` and their rounding up.

**L5a `logULo_le`, `le_logUHi`.** For a natural `U` and real `0 ≤ u`: if `u < 1` and
`U ≤ u * 2 ^ W` then `logULo W J U ≤ log ((1 + u) / (1 - u)) * 2 ^ W`; if `u ^ 2 ≤ 1 / 2` and
`u * 2 ^ W ≤ U` then `log ((1 + u) / (1 - u)) * 2 ^ W ≤ logUHi W J U`. *Proof.* The square of `U`
rounded down (up) bounds `u ^ 2 * 2 ^ W`; L4 with L2 (L5 with L3, from the start value
`⌈2 * 2 ^ W / (2 * J + 1)⌉`), and the final product `2 * U * H / 2 ^ W` rounded the same way.

**L5b `one_add_div_one_sub_eq`, `sub_div_add_le_third`.** For real `0 < y ≤ x` and
`u = (x - y) / (x + y)`: `(1 + u) / (1 - u) = x / y`; if moreover `x ≤ 2 * y` then `u ≤ 1 / 3`.

**L6 `logRatioLo_le`, L7 `le_logRatioHi`.** For natural `0 < q ≤ p`:
`logRatioLo W J p q ≤ log (p / q) * 2 ^ W`; if moreover `p ≤ 2 * q`:
`log (p / q) * 2 ^ W ≤ logRatioHi W J p q`. *Proof.* `u = (p - q) / (p + q) ∈ [0, 1)` and
`(1 + u) / (1 - u) = p / q` (L5b). The quotient `U` rounded down (up) bounds `u * 2 ^ W`; L5a,
where `p ≤ 2 * q` gives `u ≤ 1 / 3`, so `u ^ 2 ≤ 1 / 2`.

**L8 `ln2Lo_le`, L9 `le_ln2Hi`.** `ln2Lo W J ≤ log 2 * 2 ^ W ≤ ln2Hi W J`. *Proof.* L6, L7 at
`p = 2`, `q = 1`.

**L9a `log_div_two_pow`, `log_div_two_pow'`, `cast_sub_sub_cast`.** For real `x > 0` and natural
`P`, `b`: `log (x / 2 ^ P) = log (x / 2 ^ b) + (b - P) * log 2` and
`log (x / 2 ^ P) = (b - P) * log 2 - log (2 ^ b / x)`; for natural `m`, `n` the real number
`m - n` is the difference of the casts of the truncated differences `m ∸ n` and `n ∸ m`.

**L9b the four forms.** `logLoW_form1`: if `2 ^ b ≤ v` then
`logRatioLo W J v (2 ^ b) + (b ∸ P) * ln2Lo - (P ∸ b) * ln2Hi ≤ log (v / S) * 2 ^ W`;
`logLoW_form2`: if `0 < v ≤ 2 ^ c ≤ 2 * v` then
`(c ∸ P) * ln2Lo - (logRatioHi W J (2 ^ c) v + (P ∸ c) * ln2Hi) ≤ log (v / S) * 2 ^ W`;
`le_logHiW_form1` (for `2 ^ b ≤ v ≤ 2 * 2 ^ b`) and `le_logHiW_form2` (for `0 < v ≤ 2 ^ c`): the
reverse inequalities with the bounds exchanged. *Proof.* L9a, L6, L7, L8, L9 and I2.

**L10 `logLoW_le`, L11 `le_logHiW`.** For `0 < v`:
`logLoW P W J J2 v ≤ log (v / S) * 2 ^ W ≤ logHiW P W J J2 v`. *Proof.* With `b = log2 v`,
`2 ^ b ≤ v < 2 ^ (b + 1)`. Either `log (v / S) = log (v / 2 ^ b) + (b - P) * log 2`, bounded by L6,
L7 (`q = 2 ^ b ≤ p = v ≤ 2 * q`), or `log (v / S) = (b + 1 - P) * log 2 - log (2 ^ (b + 1) / v)`,
bounded by L6, L7 (`q = v ≤ p = 2 ^ (b + 1) ≤ 2 * q`); both hold for every `v`, so the Boolean
that selects the form plays no role. The integer `b - P` is the difference of the truncated
differences `b ∸ P` and `P ∸ b`; the positive one multiplies the bound of `log 2` in the
direction of the estimate, the negative one the opposite bound (L8, L9); I2. In Lean: R0 for
the shifts, then L9b at `b = log2 v` or at `c = log2 v + 1`.

**L12 `logDown_le`, L13 `le_logUp`.** If `0 < x ≤ r * S` then `logDown P g J J2 x ≤ log r * S`;
if `0 < r`, `0 < x` and `r * S ≤ x` then `log r * S ≤ logUp P g J J2 x`. *Proof.* L10 (L11) at
`W = P + g`, the rounding Q1 (Q2) by `g` places, and monotonicity of `log` on positive numbers.

**L14 `logWith_sound`, headline `log_sound`.** If `a` contains `r` and `0 < a.lo`, then
`a.logI P` contains `log r`. *Proof.* `r > 0` and `a.hi ≥ a.lo > 0`; L12, L13.

## 7. Powers (`Pow.lean`)

**P1 `rangeOk_iff`, `powOk_iff`.** `c.rangeOk P = true` if and only if `c` lies in
`[-128 * S, 128 * S]`; `a.powOk P b` is this test for the interval `a.powArg P b` of `b * log a`.
*Proof.* I5, I1.

**P2 `powI_sound`.** If `a` contains `r`, `b` contains `s` and `0 < a.lo`, then `a.powI P b`
contains `r ^ s`. *Proof.* `r > 0`, so `r ^ s = exp (log r * s)`; `log_sound`, M5 and
`expWith_sound`. No range test is needed, so a checker that uses P2 evaluates the logarithm and
the product once.

**Headline `pow_sound`.** If `a` contains `r`, `b` contains `s`, `0 < a.lo` and
`a.powOk P b = true`, then `a.powI P b` contains `r ^ s`. *Proof.* P2; the test is not used.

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
`P = 110`. The statements are written with plain real numerals, for instance
`2718281828459 / 10 ^ 12 ≤ Real.exp 1`; every interval computation and comparison of integers is
an evaluation by the kernel, and the casts of the numerals are rewritten by cast lemmas. Default
parameters: exponential with 8 base squarings, `P / 9 + 2` Horner steps and 10 guard bits;
logarithm with 12 guard bits, `2 * (P + 12) / 9 + 1` terms and `(P + 12) / 3 + 1` terms for
`log 2`. The intervals of `exp 1` and `log 2` have width one unit of `2 ^ (-P)`, that of the
power two units.
