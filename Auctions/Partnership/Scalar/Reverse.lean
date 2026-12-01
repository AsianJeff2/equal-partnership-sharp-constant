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

The closed form is obtained in steps: the expansion of the integrand (`revPairIntegrand_eq`),
the integrals of `t ^ (-k)` and `(1 - t) ^ (-k)` between arbitrary endpoints
(`integral_rpow_neg_interval`, `integral_one_sub_rpow_neg_interval`, with the integrability
statements `intervalIntegrable_rpow_neg`, `intervalIntegrable_one_sub_rpow_neg`), the term by
term integration (`revPair_eq_div`), and the multiplication by `1 - k` (`revPair_eq`).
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

/-- The integrand of `revPair`, expanded: for all real `x`, `y`, `k`, `t`,
`(1 - A * t ^ (-k)) * (1 - B * (1 - t) ^ (-k))
  = 1 - A * t ^ (-k) - B * (1 - t) ^ (-k) + A * B * (t ^ (-k) * (1 - t) ^ (-k))`
with `A = x ^ k`, `B = y ^ k`. -/
theorem revPairIntegrand_eq (x y k t : ℝ) :
    (1 - x ^ k * t ^ (-k)) * (1 - y ^ k * (1 - t) ^ (-k)) =
      1 - x ^ k * t ^ (-k) - y ^ k * (1 - t) ^ (-k)
        + x ^ k * y ^ k * (t ^ (-k) * (1 - t) ^ (-k)) := by
  ring

/-- `t ↦ t ^ (-k)` is interval integrable between any two real numbers when `k < 1`. -/
theorem intervalIntegrable_rpow_neg (hk1 : k < 1) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ (-k)) volume a b :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

/-- `t ↦ (1 - t) ^ (-k)` is interval integrable between any two real numbers when `k < 1`.

Proof sketch.  `(intervalIntegrable_rpow_neg hk1 (1 - a) (1 - b)).comp_sub_left 1` is the
statement (`IntervalIntegrable.comp_sub_left`; if the endpoints come out in the other order,
start from `(1 - b) (1 - a)` and use `IntervalIntegrable.symm`). -/
theorem intervalIntegrable_one_sub_rpow_neg (hk1 : k < 1) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-k)) volume a b := by
  simpa using (intervalIntegrable_rpow_neg hk1 (1 - a) (1 - b)).comp_sub_left 1

/-- `∫ t in a..b, t ^ (-k) = (b ^ (1 - k) - a ^ (1 - k)) / (1 - k)` for `k < 1` and all real
`a`, `b`.  (`integral_rpow_neg` is the case `b = 1 - a`.) -/
theorem integral_rpow_neg_interval (hk1 : k < 1) (a b : ℝ) :
    ∫ t in a..b, t ^ (-k) = (b ^ (1 - k) - a ^ (1 - k)) / (1 - k) := by
  rw [integral_rpow (Or.inl (by linarith))]
  rw [show -k + 1 = 1 - k by ring]

/-- `∫ t in a..b, (1 - t) ^ (-k) = ((1 - a) ^ (1 - k) - (1 - b) ^ (1 - k)) / (1 - k)` for
`k < 1` and all real `a`, `b`.  (`integral_one_sub_rpow_neg` is the case `b = 1 - a`.)

Proof sketch.  `intervalIntegral.integral_comp_sub_left (fun t => t ^ (-k)) 1` rewrites the left
side as `∫ t in (1 - b)..(1 - a), t ^ (-k)`; conclude with `integral_rpow_neg_interval`. -/
theorem integral_one_sub_rpow_neg_interval (hk1 : k < 1) (a b : ℝ) :
    ∫ t in a..b, (1 - t) ^ (-k) = ((1 - a) ^ (1 - k) - (1 - b) ^ (1 - k)) / (1 - k) := by
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
    (fun τ : ℝ => τ ^ (-k)) 1
  rw [h]
  exact integral_rpow_neg_interval hk1 (1 - b) (1 - a)

/-- The reverse-gain integral, integrated term by term: for `0 < x`, `0 < y`, `x + y ≤ 1`,
`k < 1`,

`revPair x y k = (1 - y - x) - x ^ k * (((1 - y) ^ (1 - k) - x ^ (1 - k)) / (1 - k))
  - y ^ k * (((1 - x) ^ (1 - k) - y ^ (1 - k)) / (1 - k)) + x ^ k * y ^ k * Hint x y k`.

Proof sketch.  Unfold `revPair` and `Hint`; rewrite the integrand with `revPairIntegrand_eq`
(`intervalIntegral.integral_congr` or `simp only`).  Integrate term by term as in
`integral_revGains`: `intervalIntegral.integral_add`, `integral_sub` (twice),
`integral_const_mul` (three times), `integral_const` with `smul_eq_mul`.  The four integrability
facts are `intervalIntegrable_const`, `(intervalIntegrable_rpow_neg hk1 _ _).const_mul _`,
`(intervalIntegrable_one_sub_rpow_neg hk1 _ _).const_mul _` and
`(intervalIntegrable_hintIntegrand hx hy hxy k).const_mul _`.  The two power integrals are
`integral_rpow_neg_interval hk1 x (1 - y)` and `integral_one_sub_rpow_neg_interval hk1 x (1 - y)`
(with `sub_sub_cancel` for `1 - (1 - y) = y`). -/
theorem revPair_eq_div (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk1 : k < 1) :
    revPair x y k =
      (1 - y - x) - x ^ k * (((1 - y) ^ (1 - k) - x ^ (1 - k)) / (1 - k))
        - y ^ k * (((1 - x) ^ (1 - k) - y ^ (1 - k)) / (1 - k))
        + x ^ k * y ^ k * Hint x y k := by
  sorry

/-- The closed form of the reverse-gain integral: for `0 < x`, `0 < y`, `x + y ≤ 1`, `k < 1`,

`(1 - k) * revPair x y k = 1 - k + k * (x + y) - x ^ k * (1 - y) ^ (1 - k)
  - y ^ k * (1 - x) ^ (1 - k) + (1 - k) * (x ^ k * y ^ k) * Hint x y k`.

Proof sketch.  Rewrite with `revPair_eq_div`, clear the denominator `1 - k ≠ 0`
(`field_simp`, or `mul_div_cancel₀` after distributing), and use
`rpow_mul_rpow_one_sub_self hx.le k : x ^ k * x ^ (1 - k) = x` and the same for `y`
(`linear_combination` with these two facts). -/
theorem revPair_eq (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk1 : k < 1) :
    (1 - k) * revPair x y k =
      1 - k + k * (x + y) - x ^ k * (1 - y) ^ (1 - k) - y ^ k * (1 - x) ^ (1 - k)
        + (1 - k) * (x ^ k * y ^ k) * Hint x y k := by
  have hk' : (1 - k) ≠ 0 := by linarith
  have h1 := rpow_mul_rpow_one_sub_self hx.le k
  have h2 := rpow_mul_rpow_one_sub_self hy.le k
  rw [revPair_eq_div hx hy hxy hk1]
  field_simp
  linear_combination h1 + h2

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
