/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Overlap

/-!
# The scalar problem: the reverse-gain integral on the overlap region

For `0 < x`, `0 < y`, `x + y ≤ 1` put `A = x ^ k`, `B = y ^ k` and

`revPair x y k = ∫ t in x..(1 - y), (1 - A * t ^ (-k)) * (1 - B * (1 - t) ^ (-k))`.

For independent `V_x`, `V_y` with the laws of the family this is `E (1 - V_x - V_y)⁺`: the
integrand is `P(V_x ≤ t) * P(V_y < 1 - t)`.  Nothing here uses the probabilistic meaning; the
file proves the closed form of `revPair` (`revPair_eq`), the resulting expression of the
overlap formula (`DxyOverlap_eq_revPair`), and three bounds obtained from the integrand:
`0 ≤ revPair`, `revPair ≤ (1 - A) * (1 - B) * (1 - x - y)` and
`revPair + A * B * Hint x y k ≤ 1 - x - y`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- The integral of `(1 - x ^ k * t ^ (-k)) * (1 - y ^ k * (1 - t) ^ (-k))` over `[x, 1 - y]`. -/
noncomputable def revPair (x y k : ℝ) : ℝ :=
  ∫ t in x..(1 - y), (1 - x ^ k * t ^ (-k)) * (1 - y ^ k * (1 - t) ^ (-k))

/-- For `0 < x ≤ t ≤ 1` and `0 ≤ k`: `x ^ k ≤ x ^ k * t ^ (-k) ≤ 1`.

Proof sketch.  `1 ≤ t ^ (-k)` by `Real.one_le_rpow_of_pos_of_le_one_of_nonpos` (`0 < t ≤ 1`,
`-k ≤ 0`), and `0 ≤ x ^ k`, which gives the left inequality (`le_mul_of_one_le_right`).  For
the right one, `t ^ (-k) = (t ^ k)⁻¹` (`Real.rpow_neg`), `x ^ k ≤ t ^ k` (`Real.rpow_le_rpow`)
and `0 < t ^ k` (`Real.rpow_pos_of_pos`); conclude with `mul_inv_le_one_of_le₀` or
`div_le_one`. -/
theorem rpow_mul_rpow_neg_mem (hx : 0 < x) (hk : 0 ≤ k) {t : ℝ} (hxt : x ≤ t) (ht1 : t ≤ 1) :
    x ^ k ≤ x ^ k * t ^ (-k) ∧ x ^ k * t ^ (-k) ≤ 1 := by
  sorry

/-- The integrand of `revPair x y k` is interval integrable from `x` to `1 - y` when `0 < x`,
`0 < y` and `x + y ≤ 1`.

Proof sketch.  `ContinuousOn.intervalIntegrable` on `uIcc x (1 - y) = Icc x (1 - y)`
(`uIcc_of_le`), a subset of `Ioo 0 1`; there `t ↦ t ^ (-k)` and `t ↦ (1 - t) ^ (-k)` are
continuous (`ContinuousOn.rpow_const` with `Or.inl` of `t ≠ 0`, `1 - t ≠ 0`), and the integrand
is built from them with `continuousOn_const.sub`, `ContinuousOn.const_mul` hence
`continuousOn_const.mul`, and `ContinuousOn.mul`. -/
theorem intervalIntegrable_revPairIntegrand (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1)
    (k : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - x ^ k * t ^ (-k)) * (1 - y ^ k * (1 - t) ^ (-k)))
      volume x (1 - y) := by
  sorry

/-- The closed form of the reverse-gain integral: for `0 < x`, `0 < y`, `x + y ≤ 1`, `k < 1`,

`(1 - k) * revPair x y k = 1 - k + k * (x + y) - x ^ k * (1 - y) ^ (1 - k)
  - y ^ k * (1 - x) ^ (1 - k) + (1 - k) * (x ^ k * y ^ k) * Hint x y k`.

Proof sketch.  Expand the integrand as `1 - A * t ^ (-k) - B * (1 - t) ^ (-k)
+ A * B * (t ^ (-k) * (1 - t) ^ (-k))` (`intervalIntegral.integral_congr`, `ring`) and integrate
term by term as in `integral_revGains` (`intervalIntegral.integral_add`, `integral_sub`,
`integral_const_mul`, `integral_const`; integrability from `intervalIntegrable_hintIntegrand` and
continuity on `Icc x (1 - y) ⊆ Ioo 0 1`).  `∫ t in x..(1 - y), t ^ (-k)` is
`((1 - y) ^ (1 - k) - x ^ (1 - k)) / (1 - k)` by `integral_rpow (Or.inl _)`, and
`∫ t in x..(1 - y), (1 - t) ^ (-k) = ∫ t in y..(1 - x), t ^ (-k)` by
`intervalIntegral.integral_comp_sub_left`.  Clear `1 - k ≠ 0` and use
`rpow_mul_rpow_one_sub_self` for `x` and `y`. -/
theorem revPair_eq (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk1 : k < 1) :
    (1 - k) * revPair x y k =
      1 - k + k * (x + y) - x ^ k * (1 - y) ^ (1 - k) - y ^ k * (1 - x) ^ (1 - k)
        + (1 - k) * (x ^ k * y ^ k) * Hint x y k := by
  sorry

/-- The overlap formula in terms of the reverse-gain integral: for `0 < x`, `0 < y`,
`x + y ≤ 1`, `k < 1`,
`DxyOverlap x y k = x ^ k + y ^ k - k * (x + y) - 1 + k + 2 * ((1 - k) * revPair x y k)`.
This is `(1 - k) * (E V_x + E V_y - 1 + 2 * E (1 - V_x - V_y)⁺)`. -/
theorem DxyOverlap_eq_revPair (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk1 : k < 1) :
    DxyOverlap x y k =
      x ^ k + y ^ k - k * (x + y) - 1 + k + 2 * ((1 - k) * revPair x y k) := by
  rw [revPair_eq hx hy hxy hk1]
  unfold DxyOverlap
  ring

/-- `0 ≤ revPair x y k` for `0 < x`, `0 < y`, `x + y ≤ 1`, `0 ≤ k`.

Proof sketch.  `intervalIntegral.integral_nonneg (by linarith : x ≤ 1 - y)`.  For
`t ∈ Icc x (1 - y)`: `x ^ k * t ^ (-k) ≤ 1` by `rpow_mul_rpow_neg_mem hx hk` (`x ≤ t ≤ 1`) and
`y ^ k * (1 - t) ^ (-k) ≤ 1` by `rpow_mul_rpow_neg_mem hy hk` (`y ≤ 1 - t ≤ 1`); the integrand
is a product of two nonnegative factors (`mul_nonneg`, `sub_nonneg`). -/
theorem revPair_nonneg (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 ≤ k) :
    0 ≤ revPair x y k := by
  sorry

/-- `revPair x y k ≤ (1 - x ^ k) * (1 - y ^ k) * (1 - x - y)` for `0 < x`, `0 < y`,
`x + y ≤ 1`, `0 ≤ k`.

Proof sketch.  By `rpow_mul_rpow_neg_mem`, on `Icc x (1 - y)` the two factors of the integrand
lie in `[0, 1 - x ^ k]` and `[0, 1 - y ^ k]`, so the integrand is at most the constant
`(1 - x ^ k) * (1 - y ^ k)` (`mul_le_mul`).  `intervalIntegral.integral_mono_on` with
`intervalIntegrable_revPairIntegrand` and `intervalIntegrable_const`, then
`intervalIntegral.integral_const` and `smul_eq_mul`; the length is `1 - y - x`. -/
theorem revPair_le (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 ≤ k) :
    revPair x y k ≤ (1 - x ^ k) * (1 - y ^ k) * (1 - x - y) := by
  sorry

/-- `revPair x y k + x ^ k * y ^ k * Hint x y k ≤ 1 - x - y` for `0 < x`, `0 < y`,
`x + y ≤ 1`, `0 ≤ k`.

Proof sketch.  With `u = x ^ k * t ^ (-k)` and `w = y ^ k * (1 - t) ^ (-k)`, both in `[0, 1]`
on `Icc x (1 - y)` (`rpow_mul_rpow_neg_mem`), the left side is the integral of
`(1 - u) * (1 - w) + u * w` (`intervalIntegral.integral_const_mul` for the second summand after
writing `x ^ k * y ^ k * (t ^ (-k) * (1 - t) ^ (-k)) = u * w`, then
`intervalIntegral.integral_add` with `intervalIntegrable_revPairIntegrand` and
`(intervalIntegrable_hintIntegrand ..).const_mul _`).  Pointwise
`(1 - u) * (1 - w) + u * w ≤ 1` (`nlinarith`), so the integral is at most the length
`1 - y - x` (`intervalIntegral.integral_mono_on`, `integral_const`). -/
theorem revPair_add_le (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 ≤ k) :
    revPair x y k + x ^ k * y ^ k * Hint x y k ≤ 1 - x - y := by
  sorry

/-- Sanity check: on the seam `x + y = 1` the reverse-gain integral is an integral over a
degenerate interval, hence `0`. -/
example (x k : ℝ) : revPair x (1 - x) k = 0 := by
  unfold revPair
  rw [sub_sub_cancel]
  exact intervalIntegral.integral_same

end Extremal

end Auctions
