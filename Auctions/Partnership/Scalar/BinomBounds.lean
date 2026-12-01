/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Series

/-!
# Two-sided bounds for the binomial series of `(1 - u) ^ (-k)`

With `c n = Extremal.binomCoeff k n = k * (k + 1) * ⋯ * (k + n - 1) / n!`, the partial sums of
the binomial series of `(1 - u) ^ (-k)` are lower bounds for `0 ≤ k` and `0 ≤ u < 1`
(`Extremal.sum_binomCoeff_le` in `Auctions.Partnership.Extremal.Series`).  This file adds the
matching upper bound for `0 ≤ k ≤ 1`:

`(1 - u) ^ (-k) ≤ ∑ n < N, c n * u ^ n + c N * u ^ N / (1 - u)`
(`Extremal.rpow_neg_le_sum_add`),

and its consequence `(1 - u) ^ (-k) ≤ ∑ n < N, c n * u ^ n + 2 * u ^ N` for `u ≤ 1 / 2`
(`Extremal.rpow_neg_le_sum_add_two_mul`).  The proof is by monotonicity: the function
`w ↦ (1 - w) ^ k * ∑ j ≤ M, c j * w ^ j + (1 - w) ^ (k - 1) * c (M + 1) * w ^ (M + 1)` has the
nonnegative derivative `c (M + 1) * (1 - k) * (1 - w) ^ (k - 2) * w ^ (M + 1)` on `[0, 1)` and
the value `1` at `0`.  No infinite series is used for the two bounds.

Also here:

* the recursion `c (n + 1) = c n * (k + n) / (n + 1)` (`Extremal.binomCoeff_succ'`) and the
  recursion of the terms `c n * z ^ n` (`Extremal.binomCoeff_succ_mul_pow`);
* `c n ≤ 1` for `0 ≤ k ≤ 1` (`Extremal.binomCoeff_le_one`);
* the two bounds together give the sum of the series
  (`Extremal.hasSum_binomCoeff_mul_pow`).
-/

open Set Filter Topology

namespace Auctions

namespace Extremal

variable {k u : ℝ}

/-- The recursion of the coefficients of the binomial series, in the form
`c (n + 1) = c n * (k + n) / (n + 1)`. -/
theorem binomCoeff_succ' (k : ℝ) (n : ℕ) :
    binomCoeff k (n + 1) = binomCoeff k n * (k + n) / (n + 1) := by
  rw [binomCoeff_succ, mul_div_assoc]

/-- The recursion of the terms of the binomial series:
`c (n + 1) * z ^ (n + 1) = (c n * z ^ n) * (z * (k + n) / (n + 1))`. -/
theorem binomCoeff_succ_mul_pow (k z : ℝ) (n : ℕ) :
    binomCoeff k (n + 1) * z ^ (n + 1) = binomCoeff k n * z ^ n * (z * (k + n) / (n + 1)) := by
  rw [binomCoeff_succ, pow_succ]
  ring

/-- For `0 ≤ k ≤ 1` the coefficients of the binomial series of `(1 - u) ^ (-k)` are at most `1`.

Proof sketch.  Unfold `binomCoeff`; every factor `(k + i) / (i + 1)` lies in `[0, 1]`
(`div_nonneg`, and `div_le_one` with `0 < i + 1` and `k + i ≤ i + 1`), so
`Finset.prod_le_one₀` applies. -/
theorem binomCoeff_le_one (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (n : ℕ) : binomCoeff k n ≤ 1 := by
  unfold binomCoeff
  refine Finset.prod_le_one₀
    (fun i _ => div_nonneg (add_nonneg hk0 (Nat.cast_nonneg i)) (by positivity)) fun i _ => ?_
  rw [div_le_one (by positivity)]
  linarith

/-- The partial sums over `Finset.range N` (any `N`, including `0`) of the binomial series of
`(1 - u) ^ (-k)` are lower bounds on `[0, 1)`, for `0 ≤ k`.

Proof sketch.  Cases on `N`.  For `N = 0` the sum is empty and `0 ≤ (1 - u) ^ (-k)`
(`Finset.range_zero`, `Finset.sum_empty`, `Real.rpow_nonneg`).  For `N = M + 1` this is
`sum_binomCoeff_le hk hu0 hu1 M`. -/
theorem sum_range_binomCoeff_le (hk : 0 ≤ k) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, binomCoeff k n * u ^ n ≤ (1 - u) ^ (-k) := by
  cases N with
  | zero => simpa using Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) (-k)
  | succ M => exact sum_binomCoeff_le hk hu0 hu1 M

/-- The derivative at a point `v < 1` of
`w ↦ (1 - w) ^ k * ∑ j ≤ M, c j * w ^ j + (1 - w) ^ (k - 1) * (c (M + 1) * w ^ (M + 1))`
is `c (M + 1) * (1 - k) * (1 - v) ^ (k - 2) * v ^ (M + 1)`.

Proof sketch.  The first summand has the derivative
`-((1 - v) ^ (k - 1) * ((M + k) * c M * v ^ M))` by `hasDerivAt_rpow_mul_sum k M hv`.  For the
second, `HasDerivAt.rpow_const` for `w ↦ 1 - w` (derivative `-1`, value `1 - v > 0`) with the
exponent `k - 1` gives `-1 * (k - 1) * (1 - v) ^ (k - 1 - 1)`, and
`(hasDerivAt_pow (M + 1) v).const_mul _` gives `c (M + 1) * ((M + 1) * v ^ M)`; combine with
`HasDerivAt.mul` and `HasDerivAt.add`, then `convert ... using 1`.  The algebra: write
`(1 - v) ^ (k - 1) = (1 - v) ^ (k - 2) * (1 - v)` (`Real.rpow_add_one` with `1 - v ≠ 0`, after
`k - 1 - 1 = k - 2` and `k - 1 = (k - 2) + 1`), use
`c (M + 1) * (M + 1) = c M * (k + M)` (`binomCoeff_succ`, `field_simp`), `pow_succ`, and close
with `ring` or `linear_combination`. -/
theorem hasDerivAt_rpow_mul_sum_add (k : ℝ) (M : ℕ) {v : ℝ} (hv : v < 1) :
    HasDerivAt
      (fun w : ℝ => (1 - w) ^ k * ∑ j ∈ Finset.range (M + 1), binomCoeff k j * w ^ j
        + (1 - w) ^ (k - 1) * (binomCoeff k (M + 1) * w ^ (M + 1)))
      (binomCoeff k (M + 1) * (1 - k) * (1 - v) ^ (k - 2) * v ^ (M + 1)) v := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have h2 := h1.rpow_const (p := k - 1) (Or.inl (by linarith))
  have h3 := (hasDerivAt_pow (M + 1) v).const_mul (binomCoeff k (M + 1))
  convert (hasDerivAt_rpow_mul_sum k M hv).add (h2.mul h3) using 1
  have hpos : 0 < 1 - v := by linarith
  have he : (1 - v) ^ (k - 1) = (1 - v) ^ (k - 2) * (1 - v) := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  have he2 : k - 1 - 1 = k - 2 := by ring
  have hc : binomCoeff k (M + 1) * ((M : ℝ) + 1) = binomCoeff k M * (k + M) := by
    rw [binomCoeff_succ]; field_simp
  rw [he2, he]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  linear_combination (-((1 - v) ^ (k - 2) * (1 - v) * v ^ M)) * hc

/-- For `0 ≤ k ≤ 1` and `0 ≤ u < 1`,
`1 ≤ (1 - u) ^ k * ∑ j ≤ M, c j * u ^ j + (1 - u) ^ (k - 1) * (c (M + 1) * u ^ (M + 1))`.

Proof sketch.  Let `G` be the function of `hasDerivAt_rpow_mul_sum_add k M`.  It is
differentiable at every point of `Ico 0 1`, hence continuous on it, and its derivative there is
nonnegative (`HasDerivAt.deriv`; `binomCoeff_nonneg hk0`, `sub_nonneg.2 hk1`,
`Real.rpow_nonneg`, `pow_nonneg`).  So `G` is monotone on `Ico 0 1`
(`monotoneOn_of_deriv_nonneg (convex_Ico 0 1)`, interior `Ioo 0 1` by `interior_Ico`), exactly
as in the proof of `rpow_mul_sum_le_one`, and `1 = G 0 ≤ G u`: at `0` the sum is `c 0 = 1`
(`Finset.sum_range_succ'`, `binomCoeff_zero`, `simp`) and the second summand vanishes
(`zero_pow`). -/
theorem one_le_rpow_mul_sum_add (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (M : ℕ) :
    1 ≤ (1 - u) ^ k * ∑ j ∈ Finset.range (M + 1), binomCoeff k j * u ^ j
      + (1 - u) ^ (k - 1) * (binomCoeff k (M + 1) * u ^ (M + 1)) := by
  set G : ℝ → ℝ := fun w => (1 - w) ^ k * ∑ j ∈ Finset.range (M + 1), binomCoeff k j * w ^ j
      + (1 - w) ^ (k - 1) * (binomCoeff k (M + 1) * w ^ (M + 1)) with hG
  have hd : ∀ w ∈ Ico (0 : ℝ) 1, HasDerivAt G
      (binomCoeff k (M + 1) * (1 - k) * (1 - w) ^ (k - 2) * w ^ (M + 1)) w :=
    fun w hw => hasDerivAt_rpow_mul_sum_add k M hw.2
  have hmono : MonotoneOn G (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun w hw => (hd w hw).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ico]
      exact fun w hw => (hd w (Ioo_subset_Ico_self hw)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro w hw
      rw [(hd w (Ioo_subset_Ico_self hw)).deriv]
      have h1 : 0 ≤ (1 - w) ^ (k - 2) := Real.rpow_nonneg (by linarith [hw.2]) _
      have h2 : 0 ≤ binomCoeff k (M + 1) := binomCoeff_nonneg hk0 _
      have h3 : 0 ≤ 1 - k := sub_nonneg.2 hk1
      have h4 : 0 ≤ w ^ (M + 1) := pow_nonneg hw.1.le _
      positivity
  have h0 : G 0 = 1 := by
    simp only [hG, sub_zero, Real.one_rpow, one_mul]
    rw [Finset.sum_range_succ']
    simp
  have := hmono ⟨le_refl 0, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  rw [h0] at this
  exact this

/-- The upper bound for the binomial series: for `0 ≤ k ≤ 1` and `0 ≤ u < 1`,
`(1 - u) ^ (-k) ≤ ∑ n < N, c n * u ^ n + c N * u ^ N / (1 - u)`.

Proof sketch.  Cases on `N`.  For `N = 0` the claim is `(1 - u) ^ (-k) ≤ 1 / (1 - u)`
(`simp`), which is `Real.rpow_le_rpow_of_exponent_ge` with base `1 - u ∈ (0, 1]` and exponents
`-1 ≤ -k`, and `Real.rpow_neg_one`.  For `N = M + 1` multiply `one_le_rpow_mul_sum_add` by
`(1 - u) ^ (-k) > 0` (`Real.rpow_pos_of_pos`): `(1 - u) ^ (-k) * (1 - u) ^ k = 1` and
`(1 - u) ^ (-k) * (1 - u) ^ (k - 1) = (1 - u) ^ (-1 : ℝ) = (1 - u)⁻¹`
(`← Real.rpow_add` with `0 < 1 - u`, `Real.rpow_zero`, `Real.rpow_neg_one`); finish with
`div_eq_mul_inv` and `nlinarith`/`linarith`. -/
theorem rpow_neg_le_sum_add (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    (1 - u) ^ (-k) ≤
      ∑ n ∈ Finset.range N, binomCoeff k n * u ^ n + binomCoeff k N * u ^ N / (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, binomCoeff_zero, pow_zero, one_mul,
      zero_add]
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) (by linarith)
  | succ M =>
    have h := one_le_rpow_mul_sum_add hk0 hk1 hu0 hu1 M
    have hq : 0 < (1 - u) ^ (-k) := Real.rpow_pos_of_pos hpos _
    have ha : (1 - u) ^ (-k) * (1 - u) ^ k = 1 := by
      rw [← Real.rpow_add hpos]; simp
    have hb : (1 - u) ^ (-k) * (1 - u) ^ (k - 1) = (1 - u)⁻¹ := by
      rw [← Real.rpow_add hpos, ← Real.rpow_neg_one]; ring_nf
    have := mul_le_mul_of_nonneg_left h hq.le
    rw [mul_one, mul_add, ← mul_assoc, ← mul_assoc, ha, hb, one_mul] at this
    rw [div_eq_mul_inv]
    linarith

/-- The upper bound for the binomial series with an explicit remainder: for `0 ≤ k ≤ 1` and
`0 ≤ u ≤ 1 / 2`, `(1 - u) ^ (-k) ≤ ∑ n < N, c n * u ^ n + 2 * u ^ N`.

Proof sketch.  `rpow_neg_le_sum_add` (with `u < 1`), then
`c N * u ^ N / (1 - u) ≤ 2 * u ^ N`: `binomCoeff_le_one` gives `c N * u ^ N ≤ u ^ N`
(`mul_le_of_le_one_left`, `pow_nonneg`), and `1 / 2 ≤ 1 - u` gives `x / (1 - u) ≤ 2 * x` for
`x ≥ 0` (`div_le_iff₀`, `nlinarith`). -/
theorem rpow_neg_le_sum_add_two_mul (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) (N : ℕ) :
    (1 - u) ^ (-k) ≤ ∑ n ∈ Finset.range N, binomCoeff k n * u ^ n + 2 * u ^ N := by
  have h := rpow_neg_le_sum_add hk0 hk1 hu0 (by linarith) N
  have hpos : 0 < 1 - u := by linarith
  have hc : binomCoeff k N * u ^ N ≤ u ^ N :=
    mul_le_of_le_one_left (pow_nonneg hu0 _) (binomCoeff_le_one hk0 hk1 N)
  have hc0 : 0 ≤ binomCoeff k N * u ^ N :=
    mul_nonneg (binomCoeff_nonneg hk0 N) (pow_nonneg hu0 _)
  have ht : binomCoeff k N * u ^ N / (1 - u) ≤ 2 * u ^ N := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

/-- The binomial series: for `0 ≤ k ≤ 1` and `0 ≤ u < 1`,
`∑' n, c n * u ^ n = (1 - u) ^ (-k)`, as a `HasSum`.

Proof sketch.  The terms are nonnegative (`binomCoeff_nonneg`, `pow_nonneg`), so by
`hasSum_iff_tendsto_nat_of_nonneg` it is enough that the partial sums tend to
`(1 - u) ^ (-k)`.  They are squeezed (`tendsto_of_tendsto_of_tendsto_of_le_of_le`) between
`(1 - u) ^ (-k) - u ^ N / (1 - u)` (from `rpow_neg_le_sum_add` and `binomCoeff_le_one`) and the
constant `(1 - u) ^ (-k)` (`sum_range_binomCoeff_le`); the lower bound tends to the limit
because `u ^ N → 0` (`tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1`, `Tendsto.div_const`,
`Tendsto.const_sub`, `sub_zero`). -/
theorem hasSum_binomCoeff_mul_pow (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => binomCoeff k n * u ^ n) ((1 - u) ^ (-k)) := by
  have hpos : 0 < 1 - u := by linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (binomCoeff_nonneg hk0 n) (pow_nonneg hu0 n))]
  have hlim : Tendsto (fun N : ℕ => (1 - u) ^ (-k) - u ^ N / (1 - u)) atTop
      (𝓝 ((1 - u) ^ (-k))) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).div_const (1 - u)).const_sub
      ((1 - u) ^ (-k))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun N => ?_)
    (fun N => sum_range_binomCoeff_le hk0 hu0 hu1 N)
  have h := rpow_neg_le_sum_add hk0 hk1 hu0 hu1 N
  have hc : binomCoeff k N * u ^ N / (1 - u) ≤ u ^ N / (1 - u) :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg hu0 _) (binomCoeff_le_one hk0 hk1 N)) hpos.le
  simp only
  linarith

/-- Sanity check: for `N = 1` the two bounds read `1 ≤ (1 - u) ^ (-k) ≤ 1 + k * u / (1 - u)`. -/
example (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 ≤ (1 - u) ^ (-k) ∧ (1 - u) ^ (-k) ≤ 1 + k * u / (1 - u) := by
  have h1 := sum_range_binomCoeff_le hk0 hu0 hu1 1
  have h2 := rpow_neg_le_sum_add hk0 hk1 hu0 hu1 1
  simp [binomCoeff] at h1 h2
  exact ⟨h1, h2⟩

/-- Sanity check: at `k = 1` the coefficients are all `1` (the geometric series), and at
`k = 0` they vanish from the first on. -/
example (n : ℕ) : binomCoeff 1 n = 1 ∧ binomCoeff 0 (n + 1) = 0 := by
  constructor
  · unfold binomCoeff
    refine Finset.prod_eq_one fun i _ => ?_
    rw [add_comm]
    exact div_self (by positivity)
  · unfold binomCoeff
    exact Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos n)) (by simp)

end Extremal

end Auctions
