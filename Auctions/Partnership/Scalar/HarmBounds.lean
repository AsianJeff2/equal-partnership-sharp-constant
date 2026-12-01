/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.BinomBounds

/-!
# Pointwise bounds for the derivative in `k` of the binomial series

For `0 < k` the coefficient `c n = Extremal.binomCoeff k n` of the binomial series of
`(1 - u) ^ (-k)` has the derivative `c n * h n` in `k`, where
`h n = Extremal.harm k n = ∑ i < n, 1 / (k + i)`.  Accordingly the function
`L u = -log (1 - u) * (1 - u) ^ (-k)`, the derivative in `k` of `(1 - u) ^ (-k)`, has the
expansion `∑ n, c n * h n * u ^ n`.  This file proves two-sided bounds for `L` by the partial
sums, without an infinite series:

* `Extremal.sum_harmCoeff_le`: for `0 < k` and `0 ≤ u < 1`,
  `∑ n < N, c n * h n * u ^ n ≤ L u`;
* `Extremal.le_sum_harmCoeff_add`: for `0 < k ≤ 1` and `0 ≤ u < 1`,
  `L u ≤ ∑ n < N, c n * h n * u ^ n + u ^ N * ((1 / k + N) / (1 - u) + u / (1 - u) ^ 2)`;
* `Extremal.le_sum_harmCoeff_add_two_mul`: for `u ≤ 1 / 2` the remainder is at most
  `2 * (1 / k + N + 1) * u ^ N`.

Method.  `L` solves `(1 - u) * L' - k * L = (1 - u) ^ (-k)` with `L 0 = 0`.  The partial sum
`P` satisfies `(1 - u) * P' - k * P = ∑ n < N, c n * u ^ n - N * (c N * h N) * u ^ (N - 1)`
(`Extremal.one_sub_mul_sum_harmCoeff_deriv`, from the recursion
`Extremal.harmCoeff_succ_mul`).  Hence `-log (1 - u) - (1 - u) ^ k * P u` is nondecreasing on
`[0, 1)` and vanishes at `0`, which gives the lower bound; and with the remainder `R` of the
second statement, `(1 - u) ^ k * (P u + R u) + log (1 - u)` is nondecreasing and nonnegative at
`0`, which gives the upper bound.  The remainder is the closed form of
`∑ n ≥ N, (1 / k + n) * u ^ n`, and `c n * h n ≤ 1 / k + n` (`Extremal.harmCoeff_le`).
-/

open Set Filter Topology

namespace Auctions

namespace Extremal

variable {k u : ℝ}

/-- The sums `∑ i < n, 1 / (k + i)`; for `0 < k` the coefficient `binomCoeff k n` has the
derivative `binomCoeff k n * harm k n` in `k`. -/
noncomputable def harm (k : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / (k + i)

@[simp] theorem harm_zero (k : ℝ) : harm k 0 = 0 := by
  simp [harm]

theorem harm_succ (k : ℝ) (n : ℕ) : harm k (n + 1) = harm k n + 1 / (k + n) := by
  simp [harm, Finset.sum_range_succ]

theorem harm_nonneg (hk : 0 < k) (n : ℕ) : 0 ≤ harm k n :=
  Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (add_nonneg hk.le (Nat.cast_nonneg i))

/-- For `0 < k`, `harm k (n + 1) ≤ 1 / k + n`: the first term is `1 / k` and the others are at
most `1`. -/
theorem harm_succ_le (hk : 0 < k) (n : ℕ) : harm k (n + 1) ≤ 1 / k + n := by
  induction n with
  | zero => simp [harm_succ]
  | succ n ih =>
    rw [harm_succ]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 / (k + ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by push_cast; linarith)]
      push_cast
      linarith
    push_cast at h1 ⊢
    linarith

/-- For `0 < k`, `harm k n ≤ 1 / k + n`. -/
theorem harm_le (hk : 0 < k) (n : ℕ) : harm k n ≤ 1 / k + n := by
  cases n with
  | zero =>
    have : 0 ≤ 1 / k := by positivity
    simpa using this
  | succ n =>
    have h := harm_succ_le hk n
    push_cast
    linarith

/-- The coefficient of `u ^ n` in the expansion of `-log (1 - u) * (1 - u) ^ (-k)`:
`binomCoeff k n * harm k n`. -/
noncomputable def harmCoeff (k : ℝ) (n : ℕ) : ℝ := binomCoeff k n * harm k n

@[simp] theorem harmCoeff_zero (k : ℝ) : harmCoeff k 0 = 0 := by
  simp [harmCoeff]

theorem harmCoeff_nonneg (hk : 0 < k) (n : ℕ) : 0 ≤ harmCoeff k n :=
  mul_nonneg (binomCoeff_nonneg hk.le n) (harm_nonneg hk n)

/-- For `0 < k ≤ 1`, `harmCoeff k n ≤ 1 / k + n`, from `binomCoeff k n ≤ 1` and `harm_le`. -/
theorem harmCoeff_le (hk0 : 0 < k) (hk1 : k ≤ 1) (n : ℕ) : harmCoeff k n ≤ 1 / k + n :=
  (mul_le_of_le_one_left (harm_nonneg hk0 n) (binomCoeff_le_one hk0.le hk1 n)).trans
    (harm_le hk0 n)

/-- The recursion of the coefficients: for `0 < k`,
`harmCoeff k (n + 1) * (n + 1) = (k + n) * harmCoeff k n + binomCoeff k n`.

Proof sketch.  Unfold `harmCoeff`; `binomCoeff_succ` and `harm_succ`; then `field_simp` (the
denominators `k + n` and `n + 1` are positive) and `ring`. -/
theorem harmCoeff_succ_mul (hk : 0 < k) (n : ℕ) :
    harmCoeff k (n + 1) * (n + 1) = (k + n) * harmCoeff k n + binomCoeff k n := by
  sorry

/-- The partial sums `P` of the expansion satisfy
`(1 - u) * P' - k * P = ∑ n < N, c n * u ^ n - N * harmCoeff k N * u ^ (N - 1)`, where `P'` is
the termwise derivative (`N - 1` is a subtraction of natural numbers; for `N = 0` the last term
is `0`).

Proof sketch.  Induction on `N` with `Finset.sum_range_succ`, as for `one_sub_mul_sum_deriv`.
For `N = 0` both sides are `0` (`simp`).  In the step the new terms contribute
`(1 - u) * (a N * (N * u ^ (N - 1))) - k * (a N * u ^ N)` on the left and
`c N * u ^ N - (N + 1) * a (N + 1) * u ^ N + N * a N * u ^ (N - 1)` on the right, with
`a = harmCoeff k`.  Use `harmCoeff_succ_mul hk N` and `N * u ^ (N - 1) * u = N * u ^ N` (cases
on `N`; `pow_succ`), `push_cast`, and close with `linear_combination`. -/
theorem one_sub_mul_sum_harmCoeff_deriv (hk : 0 < k) (u : ℝ) (N : ℕ) :
    (1 - u) * ∑ n ∈ Finset.range N, harmCoeff k n * (n * u ^ (n - 1))
        - k * ∑ n ∈ Finset.range N, harmCoeff k n * u ^ n =
      ∑ n ∈ Finset.range N, binomCoeff k n * u ^ n - N * harmCoeff k N * u ^ (N - 1) := by
  sorry

/-- The derivative of `w ↦ (1 - w) ^ k * P w`, where `P` is a partial sum of the expansion, at a
point `v < 1`: `(1 - v) ^ (k - 1) * (∑ n < N, c n * v ^ n - N * harmCoeff k N * v ^ (N - 1))`.

Proof sketch.  As for `hasDerivAt_rpow_mul_sum`: `HasDerivAt.rpow_const` for `w ↦ 1 - w`
(derivative `-1`, value `1 - v > 0`), the termwise derivative of the sum (`HasDerivAt.fun_sum`
with `(hasDerivAt_pow n v).const_mul _`), `HasDerivAt.mul`, `convert … using 1`,
`(1 - v) ^ k = (1 - v) ^ (k - 1) * (1 - v)` (`Real.rpow_add_one`), and
`linear_combination (1 - v) ^ (k - 1) * one_sub_mul_sum_harmCoeff_deriv hk v N`. -/
theorem hasDerivAt_rpow_mul_sum_harmCoeff (hk : 0 < k) (N : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ => (1 - w) ^ k * ∑ n ∈ Finset.range N, harmCoeff k n * w ^ n)
      ((1 - v) ^ (k - 1) *
        (∑ n ∈ Finset.range N, binomCoeff k n * v ^ n - N * harmCoeff k N * v ^ (N - 1))) v := by
  sorry

/-- The partial sums of the expansion are lower bounds: for `0 < k` and `0 ≤ u < 1`,
`∑ n < N, harmCoeff k n * u ^ n ≤ -log (1 - u) * (1 - u) ^ (-k)`.

Proof sketch.  Let `W w = -log (1 - w) - (1 - w) ^ k * ∑ n < N, harmCoeff k n * w ^ n`.  At
`w < 1` it has the derivative
`(1 - w)⁻¹ - (1 - w) ^ (k - 1) * (∑ n < N, c n * w ^ n - N * harmCoeff k N * w ^ (N - 1))`
(`Real.hasDerivAt_log`, `HasDerivAt.log`, `hasDerivAt_rpow_mul_sum_harmCoeff`), which is
nonnegative on `[0, 1)`: `(1 - w)⁻¹ = (1 - w) ^ (k - 1) * (1 - w) ^ (-k)` (`Real.rpow_add`,
`Real.rpow_neg_one`), `∑ n < N, c n * w ^ n ≤ (1 - w) ^ (-k)` (`sum_range_binomCoeff_le`) and
`0 ≤ harmCoeff k N`.  So `W` is monotone on `Ico 0 1` (`monotoneOn_of_deriv_nonneg
(convex_Ico 0 1)`, `interior_Ico`, as in `rpow_mul_sum_le_one`), and `W 0 = 0` (the sum at `0`
is `harmCoeff k 0 = 0` or empty: `Finset.sum_eq_zero`, `zero_pow`).  From `0 ≤ W u` divide by
`(1 - u) ^ k > 0`: `(1 - u) ^ (-k) * (1 - u) ^ k = 1` (`Real.rpow_neg`, `inv_mul_cancel₀`). -/
theorem sum_harmCoeff_le (hk : 0 < k) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, harmCoeff k n * u ^ n ≤ -Real.log (1 - u) * (1 - u) ^ (-k) := by
  sorry

/-- The derivative of `w ↦ (1 - w) ^ k * R w` at `v < 1`, where
`R w = w ^ N * ((1 / k + N) / (1 - w) + w / (1 - w) ^ 2)` is the remainder of
`le_sum_harmCoeff_add`.

Proof sketch.  For `w < 1` the function equals
`(1 / k + N) * (w ^ N * (1 - w) ^ (k - 1)) + w ^ (N + 1) * (1 - w) ^ (k - 2)`
(`Real.rpow_sub_one`, `Real.rpow_sub` with the natural exponent `2`, `field_simp`), so it is
enough to differentiate this expression and to use `HasDerivAt.congr_of_eventuallyEq` on
`Iio 1`.  `hasDerivAt_pow` and `HasDerivAt.rpow_const` for `w ↦ 1 - w` give
`(1 / k + N) * (N * v ^ (N - 1) * (1 - v) ^ (k - 1) + (1 - k) * v ^ N * (1 - v) ^ (k - 2))
  + (N + 1) * v ^ N * (1 - v) ^ (k - 2) + (2 - k) * v ^ (N + 1) * (1 - v) ^ (k - 3)`;
factor out `(1 - v) ^ (k - 1)` (`Real.rpow_sub_one`, `field_simp`, `ring`). -/
theorem hasDerivAt_rpow_mul_harmRemainder (k : ℝ) (N : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ => (1 - w) ^ k * (w ^ N * ((1 / k + N) / (1 - w) + w / (1 - w) ^ 2)))
      ((1 - v) ^ (k - 1) *
        ((1 / k + N) * (N * v ^ (N - 1)) + ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)
          + (2 - k) * v ^ (N + 1) / (1 - v) ^ 2)) v := by
  sorry

/-- The inequality between the derivative of the remainder and the defect of the partial sum:
for `0 < k ≤ 1` and `0 ≤ v < 1`,
`N * harmCoeff k N * v ^ (N - 1) + c N * v ^ N / (1 - v)` is at most the bracket of
`hasDerivAt_rpow_mul_harmRemainder`.

Proof sketch.  Termwise.  `N * harmCoeff k N * v ^ (N - 1) ≤ (1 / k + N) * (N * v ^ (N - 1))`
by `harmCoeff_le` (`mul_le_mul_of_nonneg_right`, `pow_nonneg`, `Nat.cast_nonneg`).
`c N * v ^ N / (1 - v) ≤ ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)` because
`c N ≤ 1 ≤ (1 / k + N) * (1 - k) + N + 1` (`binomCoeff_le_one`; the product is nonnegative as
`k ≤ 1`) and `0 ≤ v ^ N / (1 - v)`.  The third term of the bracket is nonnegative
(`2 - k > 0`, `div_nonneg`, `pow_nonneg`). -/
theorem harmRemainder_bracket_ge (hk0 : 0 < k) (hk1 : k ≤ 1) (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    N * harmCoeff k N * v ^ (N - 1) + binomCoeff k N * v ^ N / (1 - v) ≤
      (1 / k + N) * (N * v ^ (N - 1)) + ((1 / k + N) * (1 - k) + N + 1) * v ^ N / (1 - v)
        + (2 - k) * v ^ (N + 1) / (1 - v) ^ 2 := by
  sorry

/-- The partial sums of the expansion with a remainder are upper bounds: for `0 < k ≤ 1` and
`0 ≤ u < 1`,
`-log (1 - u) * (1 - u) ^ (-k) ≤
  ∑ n < N, harmCoeff k n * u ^ n + u ^ N * ((1 / k + N) / (1 - u) + u / (1 - u) ^ 2)`.

Proof sketch.  Let `W w = (1 - w) ^ k * (P w + R w) + log (1 - w)` with `P` the partial sum and
`R` the remainder.  By `hasDerivAt_rpow_mul_sum_harmCoeff`, `hasDerivAt_rpow_mul_harmRemainder`
(after `mul_add`) and `HasDerivAt.log`, at `w < 1` its derivative is
`(1 - w) ^ (k - 1) * (∑ n < N, c n * w ^ n - N * harmCoeff k N * w ^ (N - 1) + bracket)
  - (1 - w)⁻¹`.  On `[0, 1)` it is nonnegative: by `harmRemainder_bracket_ge` the factor is at
least `∑ n < N, c n * w ^ n + c N * w ^ N / (1 - w) ≥ (1 - w) ^ (-k)`
(`rpow_neg_le_sum_add hk0.le hk1`), and `(1 - w) ^ (k - 1) * (1 - w) ^ (-k) = (1 - w)⁻¹`.  So
`W` is monotone on `Ico 0 1` (`monotoneOn_of_deriv_nonneg`), and
`W 0 = 0 ^ N * (1 / k + N) ≥ 0`.  From `0 ≤ W u` divide by `(1 - u) ^ k > 0`. -/
theorem le_sum_harmCoeff_add (hk0 : 0 < k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    -Real.log (1 - u) * (1 - u) ^ (-k) ≤
      ∑ n ∈ Finset.range N, harmCoeff k n * u ^ n
        + u ^ N * ((1 / k + N) / (1 - u) + u / (1 - u) ^ 2) := by
  sorry

/-- The upper bound with the remainder `2 * (1 / k + N + 1) * u ^ N`, for `0 ≤ u ≤ 1 / 2`.

Proof sketch.  `le_sum_harmCoeff_add`, then `(1 / k + N) / (1 - u) ≤ 2 * (1 / k + N)` and
`u / (1 - u) ^ 2 ≤ 2` for `u ≤ 1 / 2` (`div_le_iff₀`, `nlinarith`), multiplied by `u ^ N ≥ 0`. -/
theorem le_sum_harmCoeff_add_two_mul (hk0 : 0 < k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u)
    (hu2 : u ≤ 1 / 2) (N : ℕ) :
    -Real.log (1 - u) * (1 - u) ^ (-k) ≤
      ∑ n ∈ Finset.range N, harmCoeff k n * u ^ n + 2 * (1 / k + N + 1) * u ^ N := by
  sorry

/-- Sanity check: the first values of `harm`. -/
example (k : ℝ) : harm k 2 = 1 / k + 1 / (k + 1) := by
  simp [harm, Finset.sum_range_succ]

/-- Sanity check: `harmCoeff k 1 = 1` for `k ≠ 0`, the coefficient of `u` in
`-log (1 - u) * (1 - u) ^ (-k) = u + ⋯`. -/
example {k : ℝ} (hk : k ≠ 0) : harmCoeff k 1 = 1 := by
  simp [harmCoeff, harm, binomCoeff, hk]

/-- Sanity check: for `N = 0` the upper bound reads
`-log (1 - u) * (1 - u) ^ (-k) ≤ 1 / k / (1 - u) + u / (1 - u) ^ 2`. -/
example (hk0 : 0 < k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -Real.log (1 - u) * (1 - u) ^ (-k) ≤ 1 / k / (1 - u) + u / (1 - u) ^ 2 := by
  simpa using le_sum_harmCoeff_add hk0 hk1 hu0 hu1 0

end Extremal

end Auctions
