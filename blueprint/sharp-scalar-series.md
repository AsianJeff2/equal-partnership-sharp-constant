# The sharp constant at equal shares, scalar part: series bounds for the incomplete beta integral

Target (`Auctions/Partnership/Scalar/JSeries.lean` and the three files it imports): two-sided
bounds, by truncated sums with an explicit remainder, for

    J(z, k) = ∫_0^z t^(-k) (1 - t)^(-k) dt,      0 ≤ z ≤ 1/2,  0 ≤ k < 1,

and the rules that express the integral `Hint x y k = ∫_x^(1-y) t^(-k) (1 - t)^(-k) dt` of the
scalar denominator (`Auctions/Partnership/Scalar/Defs.lean`) by values of `J` at arguments in
`[0, 1/2]`.  These are the statements a fixed-point evaluator of the scalar denominator needs.

Result.  With `c_n = k (k + 1) ⋯ (k + n - 1) / n!` (`Extremal.binomCoeff k n`), for
`0 ≤ z ≤ 1/2`, `0 ≤ k < 1` and every `N`:

    z^(1-k) Σ_{n<N} c_n z^n / (n + 1 - k)  ≤  J(z, k)
        ≤  z^(1-k) ( Σ_{n<N} c_n z^n / (n + 1 - k) + 2 z^N / (N + 1 - k) ),

and for `k < 1`:

    Hint x y k = 2 J(1/2, k) - J(x, k) - J(y, k)        (0 ≤ x, y ≤ 1/2),
    Hint x y k = J(1 - x, k) - J(y, k)                  (1/2 ≤ x ≤ 1, 0 ≤ y, x + y ≤ 1),
    Hint x y k = J(1 - y, k) - J(x, k)                  (1/2 ≤ y ≤ 1, 0 ≤ x, x + y ≤ 1).

Written source: the expansion `J(z, k) = z^(1-k) Σ_{n≥0} c_n z^n / (n + 1 - k)` and the
reflection about `1/2` in the paper's appendix on the scalar problem.  The written proof sums
the infinite series and bounds its tail by a geometric series.  The route below reaches the same
bounds without an infinite series: the binomial series of `(1 - t)^(-k)` is bounded from both
sides pointwise by a polynomial, and polynomials are integrated termwise against `t^(-k)`.

Notation.  Lean names are relative to the namespace `Auctions`; `Ex.` stands for `Extremal.`.
`S_N(u) = Σ_{n<N} c_n u^n`.  Status: every statement below is in the Lean files; the lemmas
marked (open) do not have a Lean proof yet, the others are proved from them.  The lemmas marked
"not used below" (1.8, 2.6, 5.2) are not needed for the Result or for 5.4.  The open lemmas on
which the Result depends are 1.4 to 1.7, 2.2 to 2.4, 3.1 and 4.1; 5.4 is open as well.

Files, in dependency order: `Scalar/BinomBounds.lean` (Section 1; uses
`Extremal/Series.lean`), `Scalar/PowerIntegral.lean` (Section 2; mathlib only),
`Scalar/JBasic.lean` (Sections 3 and 4; uses `Scalar/Defs.lean`), `Scalar/JSeries.lean`
(Section 5; uses the three others).  The first three are independent of one another.

## 1. Pointwise bounds for the binomial series (`Scalar/BinomBounds.lean`)

Already in the library (`Extremal/Series.lean`): `Ex.binomCoeff`, `Ex.binomCoeff_succ`,
`Ex.binomCoeff_nonneg` (for `0 ≤ k`), `Ex.hasDerivAt_rpow_mul_sum` (the derivative of
`w ↦ (1 - w)^k S_{M+1}(w)` at `v < 1` is `-(1 - v)^(k-1) (M + k) c_M v^M`) and
`Ex.sum_binomCoeff_le` (`S_{M+1}(u) ≤ (1 - u)^(-k)` for `0 ≤ k`, `0 ≤ u < 1`).

**Lemma 1.1** (`Ex.binomCoeff_succ'`, `Ex.binomCoeff_succ_mul_pow`).
`c_{n+1} = c_n (k + n)/(n + 1)` and `c_{n+1} z^(n+1) = (c_n z^n) · z (k + n)/(n + 1)`.
Proof: the definition of `c_n` as a product.

**Lemma 1.2** (`Ex.binomCoeff_le_one`).  For `0 ≤ k ≤ 1`, `c_n ≤ 1`.
Proof: every factor `(k + i)/(i + 1)` lies in `[0, 1]`.

**Lemma 1.3** (`Ex.sum_range_binomCoeff_le`).  For `0 ≤ k`, `0 ≤ u < 1` and every `N`
(including `N = 0`), `S_N(u) ≤ (1 - u)^(-k)`.
Proof: for `N = 0` the sum is empty; for `N = M + 1` this is `Ex.sum_binomCoeff_le`.

**Lemma 1.4** (`Ex.hasDerivAt_rpow_mul_sum_add`, open).  Let
`G_M(w) = (1 - w)^k S_{M+1}(w) + (1 - w)^(k-1) c_{M+1} w^(M+1)`.  For `v < 1`,
`G_M'(v) = c_{M+1} (1 - k) (1 - v)^(k-2) v^(M+1)`.
Proof: the first summand has the derivative `-(1 - v)^(k-1) (M + k) c_M v^M`
(`Ex.hasDerivAt_rpow_mul_sum`).  The second has the derivative
`c_{M+1} [(1 - k)(1 - v)^(k-2) v^(M+1) + (1 - v)^(k-1) (M + 1) v^M]`.  Since
`c_{M+1} (M + 1) = c_M (k + M)`, the two terms with `(1 - v)^(k-1) v^M` cancel.

**Lemma 1.5** (`Ex.one_le_rpow_mul_sum_add`, open).  For `0 ≤ k ≤ 1` and `0 ≤ u < 1`,
`1 ≤ G_M(u)`.
Proof: by 1.4 the derivative of `G_M` is nonnegative on `[0, 1)` (`c_{M+1} ≥ 0`, `1 - k ≥ 0`),
so `G_M` is nondecreasing there, and `G_M(0) = c_0 = 1`.

**Lemma 1.6** (`Ex.rpow_neg_le_sum_add`, open).  For `0 ≤ k ≤ 1`, `0 ≤ u < 1` and every `N`,
`(1 - u)^(-k) ≤ S_N(u) + c_N u^N / (1 - u)`.
Proof: for `N = 0` the claim is `(1 - u)^(-k) ≤ (1 - u)^(-1)`, true because `0 < 1 - u ≤ 1` and
`k ≤ 1`.  For `N = M + 1` multiply 1.5 by `(1 - u)^(-k) > 0`:
`(1 - u)^(-k) ≤ S_{M+1}(u) + (1 - u)^(-1) c_{M+1} u^(M+1)`.

**Lemma 1.7** (`Ex.rpow_neg_le_sum_add_two_mul`, open).  For `0 ≤ k ≤ 1`, `0 ≤ u ≤ 1/2` and
every `N`, `(1 - u)^(-k) ≤ S_N(u) + 2 u^N`.
Proof: 1.6, `c_N ≤ 1` (1.2) and `1/(1 - u) ≤ 2`.  (Used for the upper bound of 5.3.)

**Lemma 1.8** (`Ex.hasSum_binomCoeff_mul_pow`, open; not used below).  For `0 ≤ k ≤ 1` and
`0 ≤ u < 1`, `Σ_{n≥0} c_n u^n = (1 - u)^(-k)`.
Proof: the terms are nonnegative, and by 1.3, 1.6 and 1.2 the partial sums satisfy
`(1 - u)^(-k) - u^N/(1 - u) ≤ S_N(u) ≤ (1 - u)^(-k)`; `u^N → 0`.  (mathlib also has the binomial
series as a formal power series, `Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero`, with
coefficients `Ring.choose (k + n - 1) n`; the squeeze avoids identifying these with `c_n`.)

## 2. Termwise integration against `t^(-k)` (`Scalar/PowerIntegral.lean`)

Throughout `k < 1`, `0 ≤ z`, and `a : ℕ → ℝ` is an arbitrary coefficient sequence.

**Lemma 2.1** (`Ex.intervalIntegrable_rpow_neg_mul`).  If `g` is continuous on the interval
between `a` and `b`, then `t ↦ t^(-k) g(t)` is interval integrable from `a` to `b`.
Proof: `t^(-k)` is interval integrable because `-k > -1`, and `g` is bounded and continuous.

**Lemma 2.2** (`Ex.integral_rpow_neg_mul_pow`, open).
`∫_0^z t^(-k) t^n dt = z^(1-k) z^n / (n + 1 - k)`.
Proof: for `t > 0`, `t^(-k) t^n = t^(n-k)` with `n - k > -1`; the power rule gives
`z^(n-k+1)/(n - k + 1)`, the value at `0` being `0` because `n - k + 1 > 0`; and
`z^(n-k+1) = z^(1-k) z^n` (also at `z = 0`, where both sides vanish).

**Lemma 2.3** (`Ex.integral_rpow_neg_mul_sum`, open).
`∫_0^z t^(-k) Σ_{n<N} a_n t^n dt = z^(1-k) Σ_{n<N} a_n z^n / (n + 1 - k)`.
Proof: linearity of the integral (each term is integrable by 2.1) and 2.2.

**Lemma 2.4** (`Ex.sum_le_integral_rpow_neg_mul`, open).  If `t ↦ t^(-k) g(t)` is interval
integrable on `[0, z]` and `Σ_{n<N} a_n t^n ≤ g(t)` for `t ∈ [0, z]`, then
`z^(1-k) Σ_{n<N} a_n z^n / (n + 1 - k) ≤ ∫_0^z t^(-k) g(t) dt`.
Proof: multiply the hypothesis by `t^(-k) ≥ 0`, integrate (monotonicity of the integral), and
use 2.3 for the left side.

**Lemma 2.5** (`Ex.integral_rpow_neg_mul_le_sum_add`).  If `t ↦ t^(-k) g(t)` is interval
integrable on `[0, z]` and `g(t) ≤ Σ_{n<N} a_n t^n + C t^N` for `t ∈ [0, z]`, then
`∫_0^z t^(-k) g(t) dt ≤ z^(1-k) (Σ_{n<N} a_n z^n / (n + 1 - k) + C z^N / (N + 1 - k))`.
Proof: by 2.3, 2.2 and linearity the right side is
`∫_0^z (t^(-k) Σ_{n<N} a_n t^n + C t^(-k) t^N) dt`; multiply the hypothesis by `t^(-k) ≥ 0` and
integrate (monotonicity of the integral; both integrands are integrable, by hypothesis and by
2.1).

**Lemma 2.6** (`Ex.sum_Ico_mul_pow_le`, `Ex.sum_Ico_mul_pow_div_le`, open; not used below).
If `a_n ≤ 1` for all `n`, then for `0 ≤ u < 1`, `Σ_{N≤n<M} a_n u^n ≤ u^N / (1 - u)`, and for
`0 ≤ z ≤ 1/2`, `Σ_{N≤n<M} a_n z^n / (n + 1 - k) ≤ 2 z^N / (N + 1 - k)`.
Proof: `a_n u^n ≤ u^n`, and a block of the geometric series is at most `u^N/(1 - u)`; for the
second, `1/(n + 1 - k) ≤ 1/(N + 1 - k)` for `n ≥ N` and `1/(1 - z) ≤ 2`.  (This is the tail
estimate of the written proof, for a general coefficient sequence.)

## 3. The integral `J` (`Scalar/JBasic.lean`)

**Definition.**  `Ex.J z k = ∫_0^z t^(-k) (1 - t)^(-k) dt` (an interval integral; `Ex.J_zero`).
Write `f(t) = t^(-k) (1 - t)^(-k)`; `f ≥ 0` on `[0, 1]` (`Ex.betaIntegrand_nonneg`).

**Lemma 3.1** (`Ex.intervalIntegrable_betaIntegrand_zero_one`, open;
`Ex.intervalIntegrable_betaIntegrand_of_mem`).  For `k < 1`, `f` is interval integrable between
any two points of `[0, 1]`.
Proof: on `[0, 1/2]`, `t^(-k)` is integrable (`-k > -1`) and `(1 - t)^(-k)` is continuous; on
`[1/2, 1]` use `f(1 - t) = f(t)`; join the two pieces, and restrict to a subinterval.
The hypothesis `k < 1` cannot be dropped: for `k ≥ 1` the integral from `0` diverges.

**Lemma 3.2** (`Ex.J_sub_J`).  For `k < 1` and `a, b ∈ [0, 1]`, `J(b) - J(a) = ∫_a^b f`.
Proof: additivity of the interval integral, by 3.1.

**Lemma 3.3** (`Ex.J_nonneg`, `Ex.J_mono_z`).  `J(z, k) ≥ 0` for `z ∈ [0, 1]`, and for `k < 1`,
`0 ≤ z₁ ≤ z₂ ≤ 1` implies `J(z₁, k) ≤ J(z₂, k)`.
Proof: `f ≥ 0` on `[0, 1]`, and 3.2.

**Lemma 3.4** (`Ex.J_mono_k`).  For `z ∈ [0, 1]` and `k₁ ≤ k₂ < 1`, `J(z, k₁) ≤ J(z, k₂)`.
Proof: for `0 < t < 1` the bases `t` and `1 - t` lie in `(0, 1)`, so `t^(-k)` and
`(1 - t)^(-k)` are nondecreasing in `k`; integrate over the open interval (at `t = 0` the
pointwise inequality can fail in Lean, where `0^0 = 1` and `0^(-k) = 0` for `k ≠ 0`).

## 4. Reflection about `1/2` (`Scalar/JBasic.lean`)

**Lemma 4.1** (`Ex.J_one_sub`, open; `Ex.J_one`).  For `k < 1` and `z ∈ [0, 1]`,
`J(1 - z) = J(1) - J(z)`; in particular `J(1) = 2 J(1/2)`.
Proof: the substitution `t ↦ 1 - t` and `f(1 - t) = f(t)` give `∫_0^(1-z) f = ∫_z^1 f`, which
is `J(1) - J(z)` by 3.2.  Take `z = 1/2`.

**Lemma 4.2** (`Ex.Hint_eq_J_sub_J`, `Ex.Hint_eq_two_mul_J_half_sub`).  For `k < 1` and
`x, y ∈ [0, 1]`, `Hint x y k = J(1 - y) - J(x) = 2 J(1/2) - J(x) - J(y)`.
Proof: 3.2 with `a = x`, `b = 1 - y`, then 4.1.

**Theorem 4.3** (`Ex.Hint_eq_of_le_half`, `Ex.Hint_eq_of_half_le`, `Ex.Hint_eq_of_half_le'`,
`Ex.betaInt_eq_two_mul`).  The three rules of the Result, and
`betaInt x k = 2 (J(1/2, k) - J(x, k))` for `0 ≤ x ≤ 1/2`, `k < 1`.
Proof: the first is 4.2.  For the second, `J(1 - y) = J(1) - J(y)` and
`J(x) = J(1) - J(1 - x)` by 4.1, so `Hint = J(1 - x) - J(y)`; here `0 ≤ y ≤ 1 - x ≤ 1/2`.  The
third is 4.2 as it stands, with `x ≤ 1 - y ≤ 1/2`.  `betaInt x k = Hint x x k`.
In each rule all arguments of `J` on the right lie in `[0, 1/2]`, where Section 5 applies.

## 5. The series bounds (`Scalar/JSeries.lean`)

**Lemma 5.1** (`Ex.sum_le_J`).  For `0 ≤ z < 1`, `0 ≤ k < 1`,
`z^(1-k) Σ_{n<N} c_n z^n / (n + 1 - k) ≤ J(z, k)`.
Proof: 2.4 with `g(t) = (1 - t)^(-k)` and `a_n = c_n`; integrability by 3.1, the pointwise
bound by 1.3.

**Lemma 5.2** (`Ex.J_le_sum_add`, open; not used below).  For `0 ≤ z < 1`, `0 ≤ k < 1`,
`J(z, k) ≤ z^(1-k) (Σ_{n<N} c_n z^n / (n + 1 - k) + c_N/(1 - z) · z^N / (N + 1 - k))`.
Proof: 2.5 with `C = c_N/(1 - z)`: by 1.6, for `t ∈ [0, z]`,
`(1 - t)^(-k) ≤ S_N(t) + c_N t^N/(1 - t) ≤ S_N(t) + C t^N`.

**Theorem 5.3** (`Ex.J_lower`, `Ex.J_upper`).  The two bounds of the Result, for
`0 ≤ z ≤ 1/2`.
Proof: the lower bound is 5.1.  The upper bound is 2.5 with `g(t) = (1 - t)^(-k)`, `a_n = c_n`
and `C = 2`: integrability by 3.1, and the pointwise bound `(1 - t)^(-k) ≤ S_N(t) + 2 t^N` for
`t ∈ [0, z] ⊆ [0, 1/2]` is 1.7.  (5.2 with `c_N ≤ 1` and `1/(1 - z) ≤ 2` gives the same bound.)

**Lemma 5.4** (`Ex.J_half_le_two`, open).  `J(1/2, k) ≤ 2` for `k ≤ 1/2`.
Proof: by 3.4, `J(1/2, k) ≤ J(1/2, 1/2)`; by 5.3 with `N = 1`,
`J(1/2, 1/2) ≤ (1/2)^(1/2) (2 + 2/3)`, and `(1/2)^(1/2) ≤ 3/4`.  (The exact value of
`J(1/2, 1/2)` is `π/2`.)

## Checks of the statements

* `k < 1` is assumed wherever an integral from `0` (or up to `1`) occurs; without it Lean's
  integral of a non-integrable function is `0` and the rules of 4.2 and 4.3 fail.  Example:
  `x = 1/4`, `k = 1`.  Then `betaInt x k = ∫_{1/4}^{3/4} dt / (t (1 - t)) = 2 log 3 > 0`, while
  `J(1/2, 1) = J(1/4, 1) = 0` because `1 / (t (1 - t))` is not integrable at `0`; so the rule
  `betaInt x k = 2 (J(1/2, k) - J(x, k))` needs `k < 1` also for `0 ≤ x ≤ 1/2`.  (The Lean file
  has this instance as an `example`.)  `Ex.J_nonneg` needs no hypothesis on `k`, and
  `Ex.J_mono_z`, `Ex.J_one_sub`, `Ex.J_one` hold for `k ≥ 1` as well, with all values `0`; they
  are stated for `k < 1`.
* The denominators `n + 1 - k` are positive for `k < 1`.
* At `z = 0` both bounds of 5.3 read `0 ≤ 0 ≤ 0` (`0^(1-k) = 0`); at `k = 0` they read
  `z ≤ J(z, 0) = z ≤ z (1 + 2 z^N/(N + 1))` for `N ≥ 1`.
* The Lean files contain these and a few more instances as `example`s.
