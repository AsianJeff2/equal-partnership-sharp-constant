/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.BinomBounds
import Auctions.Partnership.Scalar.JBasic
import Auctions.Partnership.Scalar.PowerIntegral

/-!
# Series bounds for the incomplete beta integral

For `0 ≤ k < 1` and `0 ≤ z < 1` the integral
`Extremal.J z k = ∫ t in 0..z, t ^ (-k) * (1 - t) ^ (-k)` has the expansion
`z ^ (1 - k) * ∑ n, c n * z ^ n / (n + 1 - k)` with `c n = Extremal.binomCoeff k n`, obtained by
expanding `(1 - t) ^ (-k)` in its binomial series and integrating termwise.  This file proves
the two-sided bounds by truncated sums that a fixed-point evaluator can use:

* `Extremal.J_lower`: for `z ∈ [0, 1 / 2]`,
  `z ^ (1 - k) * ∑ n < N, c n * z ^ n / (n + 1 - k) ≤ J z k`;
* `Extremal.J_upper`: for `z ∈ [0, 1 / 2]`,
  `J z k ≤ z ^ (1 - k) * (∑ n < N, c n * z ^ n / (n + 1 - k) + 2 * z ^ N / (N + 1 - k))`;
* `Extremal.sum_le_J` and `Extremal.J_le_sum_add`: the same bounds for `z ∈ [0, 1)`, with the
  remainder `c N / (1 - z) * z ^ N / (N + 1 - k)`;
* `Extremal.J_half_le_two`: `J (1 / 2) k ≤ 2` for `k ≤ 1 / 2`.

The bounds are obtained from the pointwise bounds of
`Auctions.Partnership.Scalar.BinomBounds` by the termwise integration lemmas of
`Auctions.Partnership.Scalar.PowerIntegral`; no infinite series is used.  The coefficients
satisfy the recursion `Extremal.binomCoeff_succ'`.  The rules that express
`Extremal.Hint` and `Extremal.betaInt` by `J` at arguments in `[0, 1 / 2]` are in
`Auctions.Partnership.Scalar.JBasic`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {z k : ℝ}

/-- The truncated series is a lower bound for `J z k`: for `0 ≤ z < 1` and `0 ≤ k < 1`,
`z ^ (1 - k) * ∑ n < N, c n * z ^ n / (n + 1 - k) ≤ J z k`. -/
theorem sum_le_J (hz : z ∈ Ico (0:ℝ) 1) (hk : k ∈ Ico (0:ℝ) 1) (N : ℕ) :
    z ^ (1 - k) * ∑ n ∈ Finset.range N, binomCoeff k n * z ^ n / (n + 1 - k) ≤ J z k :=
  sum_le_integral_rpow_neg_mul (g := fun t => (1 - t) ^ (-k)) hk.2 hz.1 N
    (intervalIntegrable_betaIntegrand_of_mem hk.2 ⟨le_rfl, zero_le_one⟩ ⟨hz.1, hz.2.le⟩)
    fun _ ht => sum_range_binomCoeff_le hk.1 ht.1 (ht.2.trans_lt hz.2) N

/-- The truncated series with a remainder term is an upper bound for `J z k`: for `0 ≤ z < 1`
and `0 ≤ k < 1`,
`J z k ≤ z ^ (1 - k) * (∑ n < N, c n * z ^ n / (n + 1 - k) + c N / (1 - z) * z ^ N / (N + 1 - k))`.

Proof sketch.  Apply `integral_rpow_neg_mul_le_sum_add` with `g t = (1 - t) ^ (-k)`,
`a = binomCoeff k` and `C = binomCoeff k N / (1 - z)`; the integrability hypothesis is
`intervalIntegrable_betaIntegrand_of_mem`, as in `sum_le_J`.  Pointwise, for `t ∈ [0, z]`,
`rpow_neg_le_sum_add hk.1 hk.2.le ht.1 _ N` gives the remainder `c N * t ^ N / (1 - t)`, and
`c N * t ^ N / (1 - t) ≤ c N / (1 - z) * t ^ N` because `0 < 1 - z ≤ 1 - t` and
`0 ≤ c N * t ^ N` (`div_mul_eq_mul_div`, `div_le_div_of_nonneg_left`, `binomCoeff_nonneg`,
`pow_nonneg`). -/
theorem J_le_sum_add (hz : z ∈ Ico (0:ℝ) 1) (hk : k ∈ Ico (0:ℝ) 1) (N : ℕ) :
    J z k ≤ z ^ (1 - k) * (∑ n ∈ Finset.range N, binomCoeff k n * z ^ n / (n + 1 - k)
      + binomCoeff k N / (1 - z) * z ^ N / (N + 1 - k)) := by
  have hz1 : 0 < 1 - z := by linarith [hz.2]
  have h := integral_rpow_neg_mul_le_sum_add (g := fun t => (1 - t) ^ (-k)) (a := binomCoeff k)
    hk.2 hz.1 N (binomCoeff k N / (1 - z))
    (intervalIntegrable_betaIntegrand_of_mem hk.2 ⟨le_rfl, zero_le_one⟩ ⟨hz.1, hz.2.le⟩)
    fun t ht => by
      have ht1 : t < 1 := ht.2.trans_lt hz.2
      have hc : 0 ≤ binomCoeff k N * t ^ N :=
        mul_nonneg (binomCoeff_nonneg hk.1 N) (pow_nonneg ht.1 N)
      have hr : binomCoeff k N * t ^ N / (1 - t) ≤ binomCoeff k N / (1 - z) * t ^ N := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left hc hz1 (by linarith [ht.2])
      linarith [rpow_neg_le_sum_add hk.1 hk.2.le ht.1 ht1 N]
  exact h

/-- **Headline.** The lower series bound for the incomplete beta integral: for
`z ∈ [0, 1 / 2]`, `0 ≤ k < 1` and every `N`,
`z ^ (1 - k) * ∑ n < N, c n * z ^ n / (n + 1 - k) ≤ J z k`, where `c n = binomCoeff k n`. -/
theorem J_lower {z k : ℝ} (hz : z ∈ Icc (0:ℝ) (1 / 2)) (hk : k ∈ Ico (0:ℝ) 1) (N : ℕ) :
    z ^ (1 - k) * ∑ n ∈ Finset.range N, binomCoeff k n * z ^ n / (n + 1 - k) ≤ J z k :=
  sum_le_J ⟨hz.1, by linarith [hz.2]⟩ hk N

/-- **Headline.** The upper series bound for the incomplete beta integral: for
`z ∈ [0, 1 / 2]`, `0 ≤ k < 1` and every `N`,
`J z k ≤ z ^ (1 - k) * (∑ n < N, c n * z ^ n / (n + 1 - k) + 2 * z ^ N / (N + 1 - k))`, where
`c n = binomCoeff k n`.

Proof.  `integral_rpow_neg_mul_le_sum_add` with `g t = (1 - t) ^ (-k)`, `a = binomCoeff k` and
`C = 2`; the pointwise bound on `[0, z] ⊆ [0, 1 / 2]` is `rpow_neg_le_sum_add_two_mul`. -/
theorem J_upper {z k : ℝ} (hz : z ∈ Icc (0:ℝ) (1 / 2)) (hk : k ∈ Ico (0:ℝ) 1) (N : ℕ) :
    J z k ≤ z ^ (1 - k) * (∑ n ∈ Finset.range N, binomCoeff k n * z ^ n / (n + 1 - k)
      + 2 * z ^ N / (N + 1 - k)) :=
  integral_rpow_neg_mul_le_sum_add (g := fun t => (1 - t) ^ (-k)) hk.2 hz.1 N 2
    (intervalIntegrable_betaIntegrand_of_mem hk.2 ⟨le_rfl, zero_le_one⟩
      ⟨hz.1, by linarith [hz.2]⟩)
    fun _ ht => rpow_neg_le_sum_add_two_mul hk.1 hk.2.le ht.1 (ht.2.trans hz.2) N

/-- A crude bound: `J (1 / 2) k ≤ 2` for `k ≤ 1 / 2`.

Proof sketch.  `J_mono_k` gives `J (1 / 2) k ≤ J (1 / 2) (1 / 2)`.  `J_upper` with
`z = k = 1 / 2` and `N = 1` (`Finset.sum_range_one`, `binomCoeff_zero`, `norm_num`) gives
`J (1 / 2) (1 / 2) ≤ (1 / 2) ^ (1 / 2 : ℝ) * (2 + 2 / 3)`.  Finally
`(1 / 2) ^ (1 / 2 : ℝ) = √(1 / 2) ≤ 3 / 4` (`Real.sqrt_eq_rpow`, `Real.sqrt_le_left`,
`norm_num`), and `3 / 4 * (2 + 2 / 3) = 2`. -/
theorem J_half_le_two (hk : k ≤ 1 / 2) : J (1 / 2) k ≤ 2 := by
  have hz : (1 / 2 : ℝ) ∈ Icc (0:ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1 : J (1 / 2) k ≤ J (1 / 2) (1 / 2) :=
    J_mono_k ⟨by norm_num, by norm_num⟩ hk (by norm_num)
  have h2 := J_upper (k := 1 / 2) hz ⟨by norm_num, by norm_num⟩ 1
  rw [Finset.sum_range_one, binomCoeff_zero] at h2
  have hs : (1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ 3 / 4 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h3 : (1 * (1 / 2 : ℝ) ^ 0 / ((0 : ℕ) + 1 - 1 / 2) + 2 * (1 / 2) ^ 1 / ((1 : ℕ) + 1 - 1 / 2))
      = 8 / 3 := by norm_num
  rw [h3] at h2
  have hs0 : 0 ≤ (1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- Sanity check: the lower bound with `M` terms is below the upper bound with `N` terms, for
all `M` and `N`. -/
example (hz : z ∈ Icc (0:ℝ) (1 / 2)) (hk : k ∈ Ico (0:ℝ) 1) (M N : ℕ) :
    z ^ (1 - k) * ∑ n ∈ Finset.range M, binomCoeff k n * z ^ n / (n + 1 - k) ≤
      z ^ (1 - k) * (∑ n ∈ Finset.range N, binomCoeff k n * z ^ n / (n + 1 - k)
        + 2 * z ^ N / (N + 1 - k)) :=
  (J_lower hz hk M).trans (J_upper hz hk N)

/-- Sanity check: with no term of the series the bounds read
`0 ≤ J z k ≤ z ^ (1 - k) * (2 / (1 - k))`. -/
example (hz : z ∈ Icc (0:ℝ) (1 / 2)) (hk : k ∈ Ico (0:ℝ) 1) :
    0 ≤ J z k ∧ J z k ≤ z ^ (1 - k) * (2 / (1 - k)) := by
  have h1 := J_lower hz hk 0
  have h2 := J_upper hz hk 0
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- Sanity check: for `k = 0` the first term of the series is `z = J z 0`, and the bounds with
one term read `z ≤ J z 0 ≤ z * (1 + 2 * z / 2)`. -/
example (hz : z ∈ Icc (0:ℝ) (1 / 2)) : z ≤ J z 0 ∧ J z 0 ≤ z * (1 + 2 * z / 2) := by
  have h1 := J_lower hz ⟨le_rfl, zero_lt_one⟩ 1
  have h2 := J_upper hz ⟨le_rfl, zero_lt_one⟩ 1
  norm_num at h1 h2
  exact ⟨h1, by linarith⟩

end Extremal

end Auctions
