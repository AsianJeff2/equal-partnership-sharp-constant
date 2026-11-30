/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Closed

/-!
# A lower bound for the incomplete beta integral

For `0 ≤ k` and `0 ≤ u < 1`, the partial sums of the binomial series of `(1 - u) ^ (-k)` are
lower bounds: `∑ j ≤ N, c j * u ^ j ≤ (1 - u) ^ (-k)` with
`c j = ∏ i < j, (k + i) / (i + 1)` (`Extremal.sum_binomCoeff_le`).  Since
`τ * (1 - τ) = (1 - (1 - 2 * τ) ^ 2) / 4`, this gives a polynomial lower bound for the integrand
of `betaInt x k`, and after integration

`4 ^ k * ∑ j ≤ N, c j * (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1) ≤ betaInt x k`
(`Extremal.betaInt_ge`).
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The coefficient of `u ^ j` in the binomial series of `(1 - u) ^ (-k)`:
`k * (k + 1) * ⋯ * (k + j - 1) / j!`. -/
noncomputable def binomCoeff (k : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (k + i) / (i + 1)

@[simp] theorem binomCoeff_zero (k : ℝ) : binomCoeff k 0 = 1 := by
  simp [binomCoeff]

theorem binomCoeff_succ (k : ℝ) (j : ℕ) :
    binomCoeff k (j + 1) = binomCoeff k j * ((k + j) / (j + 1)) := by
  unfold binomCoeff
  rw [Finset.prod_range_succ]

theorem binomCoeff_nonneg {k : ℝ} (hk : 0 ≤ k) (j : ℕ) : 0 ≤ binomCoeff k j :=
  Finset.prod_nonneg fun i _ => div_nonneg (add_nonneg hk (Nat.cast_nonneg i)) (by positivity)

/-- The partial sums `S` of the binomial series satisfy `(1 - u) * S' - k * S =
-(N + k) * c N * u ^ N`, where `S'` is the termwise derivative.

Proof sketch.  Induction on `N` with `Finset.sum_range_succ`.  For `N = 0` both sides are `-k`
(`simp`).  In the step, the new term contributes
`(1 - u) * (c (N + 1) * (N + 1) * u ^ N) - k * (c (N + 1) * u ^ (N + 1))`; rewrite
`c (N + 1) * (N + 1) = c N * (k + N)` (`binomCoeff_succ`, `field_simp`), `pow_succ`, and close
with `ring`/`linear_combination`. -/
theorem one_sub_mul_sum_deriv (k u : ℝ) (N : ℕ) :
    (1 - u) * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * (j * u ^ (j - 1)) -
        k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * u ^ j =
      -((N + k) * binomCoeff k N * u ^ N) := by
  sorry

/-- The partial sums of the binomial series of `(1 - u) ^ (-k)` are lower bounds on `[0, 1)`.

Proof sketch.  Let `S v = ∑ j ∈ Finset.range (N + 1), binomCoeff k j * v ^ j` and
`F v = (1 - v) ^ k * S v`.  On `Ico 0 1`, `F` is differentiable with derivative
`(1 - v) ^ (k - 1) * ((1 - v) * S' v - k * S v)` (`HasDerivAt.rpow_const` for `1 - v > 0`,
`HasDerivAt.sum`/`HasDerivAt.fun_sum` with `hasDerivAt_pow`, `HasDerivAt.mul`), which is
nonpositive by `one_sub_mul_sum_deriv`, `binomCoeff_nonneg` and `Real.rpow_nonneg`.  Hence `F`
is antitone on `Ico 0 1` (`antitoneOn_of_deriv_nonpos (convex_Ico 0 1)`), and
`F u ≤ F 0 = 1` (`Finset.sum_range_succ'`, `binomCoeff_zero`).  Divide by `(1 - u) ^ k > 0`:
`Real.rpow_neg`, `le_inv_mul_iff₀`/`le_div_iff₀`. -/
theorem sum_binomCoeff_le {k u : ℝ} (hk : 0 ≤ k) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), binomCoeff k j * u ^ j ≤ (1 - u) ^ (-k) := by
  sorry

/-- A polynomial lower bound for the integrand of the incomplete beta integral: for
`0 < τ < 1`,
`4 ^ k * ∑ j ≤ N, c j * (1 - 2 * τ) ^ (2 * j) ≤ τ ^ (-k) * (1 - τ) ^ (-k)`.

Proof sketch.  `τ ^ (-k) * (1 - τ) ^ (-k) = (τ * (1 - τ)) ^ (-k)` (`Real.mul_rpow`), and
`τ * (1 - τ) = (1 - (1 - 2 * τ) ^ 2) / 4` (`ring`), so the right side is
`4 ^ k * (1 - (1 - 2 * τ) ^ 2) ^ (-k)` (`Real.div_rpow`, `Real.rpow_neg`, `inv_inv`).  Apply
`sum_binomCoeff_le` with `u = (1 - 2 * τ) ^ 2 ∈ [0, 1)` (`nlinarith`), rewriting
`((1 - 2 * τ) ^ 2) ^ j = (1 - 2 * τ) ^ (2 * j)` with `pow_mul`, and multiply by
`4 ^ k ≥ 0`. -/
theorem sum_le_betaIntegrand {k τ : ℝ} (hk : 0 ≤ k) (hτ0 : 0 < τ) (hτ1 : τ < 1) (N : ℕ) :
    4 ^ k * ∑ j ∈ Finset.range (N + 1), binomCoeff k j * (1 - 2 * τ) ^ (2 * j) ≤
      τ ^ (-k) * (1 - τ) ^ (-k) := by
  sorry

/-- A lower bound for the incomplete beta integral by a truncated series: for `0 < x < 1 / 2`
and `0 ≤ k`,
`4 ^ k * ∑ j ≤ N, c j * (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1) ≤ betaInt x k`.

Proof sketch.  `intervalIntegral.integral_mono_on` on `[x, 1 - x]` with `sum_le_betaIntegrand`
(the polynomial is continuous; the integrand of `betaInt` is continuous on `[x, 1 - x]`, where
`τ` and `1 - τ` are positive: `ContinuousOn.rpow_const`).  The integral of the polynomial:
`intervalIntegral.integral_const_mul`, `intervalIntegral.integral_finsetSum`, and for each `j`
`∫ τ in x..(1 - x), (1 - 2 * τ) ^ (2 * j) = (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1)`, by
`intervalIntegral.integral_comp_sub_mul` (or `integral_comp_mul_sub`-type substitution) and
`integral_pow`, using `(-(1 - 2 * x)) ^ (2 * j + 1) = -(1 - 2 * x) ^ (2 * j + 1)`
(`Odd.neg_pow`). -/
theorem betaInt_ge {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 ≤ k) (N : ℕ) :
    4 ^ k * ∑ j ∈ Finset.range (N + 1),
        binomCoeff k j * (1 - 2 * x) ^ (2 * j + 1) / (2 * j + 1) ≤ betaInt x k := by
  sorry

/-- Sanity check: the first coefficients are `1`, `k` and `k * (k + 1) / 2`. -/
example (k : ℝ) :
    binomCoeff k 0 = 1 ∧ binomCoeff k 1 = k ∧ binomCoeff k 2 = k * (k + 1) / 2 := by
  refine ⟨by simp, by simp [binomCoeff], ?_⟩
  simp [binomCoeff, Finset.prod_range_succ]
  ring

end Extremal

end Auctions
