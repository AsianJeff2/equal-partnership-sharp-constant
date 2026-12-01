/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Slope

/-!
# The scalar problem: an atom mass at most one half, on the overlap region

Fix `0 < x < 1` and `0 < k < 1` with `A = x ^ k ≤ 1 / 2`, and let
`F y = psi A (y ^ k) - DxyOverlap x y k` on `[0, 1 - x]`.  This file proves `0 ≤ F y`
(`psi_sub_DxyOverlap_nonneg`).

The argument.  `F' y = k * y ^ (k - 1) * overlapSlope x k y`, and the derivative of
`overlapSlope x k` has the sign of `2 * A - (1 - y) ^ k`, which is nondecreasing in `y`.  Hence
`overlapSlope x k` is nonincreasing and then nondecreasing, so on `[s, 1 - x]` it is at most the
larger of its two end values (`overlapSlope_le_max`).  Its value at `1 - x` is
`2 * A - 2 + (1 - x) ^ (1 - k) ≤ 2 * A - 1 ≤ 0`.  Therefore, for every `y ∈ (0, 1 - x]`, either
`overlapSlope x k ≥ 0` on `(0, y]`, and then `F y ≥ F 0 = k * (1 - x) ≥ 0`, or
`overlapSlope x k ≤ 0` on `[y, 1 - x]`, and then
`F y ≥ F (1 - x) = 2 * (1 - A) * (1 - (1 - x) ^ k) ≥ 0`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- The slope at the seam is nonpositive when the mass `x ^ k` is at most `1 / 2`: for
`x ∈ [0, 1]` and `k ≤ 1`, `overlapSlope x k (1 - x) ≤ 0`.

Proof sketch.  `Hint x (1 - x) k = 0` (`sub_sub_cancel`, `intervalIntegral.integral_same`), so
`overlapSlope x k (1 - x) = 2 * x ^ k - 2 + (1 - x) ^ (1 - k)`.  `(1 - x) ^ (1 - k) ≤ 1` by
`Real.rpow_le_one` (`0 ≤ 1 - x ≤ 1`, `0 ≤ 1 - k`).  `linarith`. -/
theorem overlapSlope_seam_nonpos (hx : 0 ≤ x) (hx1 : x ≤ 1) (hk1 : k ≤ 1)
    (hA : x ^ k ≤ 1 / 2) : overlapSlope x k (1 - x) ≤ 0 := by
  sorry

/-- `overlapSlope x k` is nonincreasing on `[s, t]` when `0 < s`, `t < 1` and
`2 * x ^ k ≤ (1 - t) ^ k` (with `0 < x < 1`, `0 ≤ k ≤ 1`).

Proof sketch.  `antitoneOn_of_deriv_nonpos (convex_Icc s t)`.  Every point `u` of `Icc s t` lies
in `Ioo 0 1`, so `hasDerivAt_overlapSlope` gives continuity (`HasDerivAt.continuousAt`,
`ContinuousAt.continuousWithinAt`) and differentiability, and `deriv` is
`(1 - k) * u ^ (-k) * (2 * x ^ k * (1 - u) ^ (-k) - 1)` (`HasDerivAt.deriv`).  On
`interior (Icc s t) = Ioo s t` (`interior_Icc`): `0 ≤ 1 - k`, `0 ≤ u ^ (-k)`, and
`2 * x ^ k * (1 - u) ^ (-k) ≤ 1` because `(1 - u) ^ (-k) = ((1 - u) ^ k)⁻¹` (`Real.rpow_neg`),
`0 < (1 - u) ^ k` and `2 * x ^ k ≤ (1 - t) ^ k ≤ (1 - u) ^ k` (`Real.rpow_le_rpow`).  Conclude
with `mul_nonpos_of_nonneg_of_nonpos`. -/
theorem overlapSlope_antitoneOn (hx : 0 < x) (hx1 : x < 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    {s t : ℝ} (hs : 0 < s) (ht : t < 1) (h : 2 * x ^ k ≤ (1 - t) ^ k) :
    AntitoneOn (overlapSlope x k) (Icc s t) := by
  sorry

/-- `overlapSlope x k` is nondecreasing on `[s, t]` when `0 < s`, `t < 1` and
`(1 - s) ^ k ≤ 2 * x ^ k` (with `0 < x < 1`, `0 ≤ k ≤ 1`).

Proof sketch.  `monotoneOn_of_deriv_nonneg (convex_Icc s t)`, as in `overlapSlope_antitoneOn`.
On `Ioo s t`: `(1 - u) ^ k ≤ (1 - s) ^ k ≤ 2 * x ^ k` (`Real.rpow_le_rpow`), so
`1 ≤ 2 * x ^ k * (1 - u) ^ (-k)` (`Real.rpow_neg`, `← div_eq_mul_inv`, `one_le_div`), and the
derivative `(1 - k) * u ^ (-k) * (2 * x ^ k * (1 - u) ^ (-k) - 1)` is a product of nonnegative
factors. -/
theorem overlapSlope_monotoneOn (hx : 0 < x) (hx1 : x < 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    {s t : ℝ} (hs : 0 < s) (ht : t < 1) (h : (1 - s) ^ k ≤ 2 * x ^ k) :
    MonotoneOn (overlapSlope x k) (Icc s t) := by
  sorry

/-- On `[s, 1 - x]` the slope is at most the larger of its values at the two ends: for
`0 < s ≤ t ≤ 1 - x` (with `0 < x < 1`, `0 ≤ k ≤ 1`),
`overlapSlope x k t ≤ max (overlapSlope x k s) (overlapSlope x k (1 - x))`.

Proof sketch.  `by_cases h : 2 * x ^ k ≤ (1 - t) ^ k`.  If so, `overlapSlope_antitoneOn` on
`Icc s t` (`t ≤ 1 - x < 1`) applied to `s ≤ t` gives `overlapSlope x k t ≤ overlapSlope x k s`
(`le_max_of_le_left`).  If not, `(1 - t) ^ k ≤ 2 * x ^ k` and `overlapSlope_monotoneOn` on
`Icc t (1 - x)` (`0 < t`, `1 - x < 1`) applied to `t ≤ 1 - x` gives
`overlapSlope x k t ≤ overlapSlope x k (1 - x)` (`le_max_of_le_right`). -/
theorem overlapSlope_le_max (hx : 0 < x) (hx1 : x < 1) (hk : 0 ≤ k) (hk1 : k ≤ 1) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1 - x) :
    overlapSlope x k t ≤ max (overlapSlope x k s) (overlapSlope x k (1 - x)) := by
  sorry

/-- The sign pattern of the slope when `x ^ k ≤ 1 / 2`: for `0 < y ≤ 1 - x`, either the slope is
nonnegative on `(0, y]` or it is nonpositive on `[y, 1 - x]`.

Proof sketch.  `overlapSlope x k (1 - x) ≤ 0` by `overlapSlope_seam_nonpos`.  If
`overlapSlope x k y ≤ 0`, take the right alternative: for `t ∈ Icc y (1 - x)`,
`overlapSlope_le_max` with `s = y` bounds the slope at `t` by a maximum of two nonpositive
numbers (`max_le`).  Otherwise `0 < overlapSlope x k y`, and for `t ∈ Ioc 0 y`,
`overlapSlope_le_max` with `s = t` and the point `y` gives
`overlapSlope x k y ≤ max (overlapSlope x k t) (overlapSlope x k (1 - x))`; the second entry is
nonpositive, so `0 < overlapSlope x k t` (`le_max_iff`, `linarith`). -/
theorem overlapSlope_nonneg_or_nonpos (hx : 0 < x) (hx1 : x < 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hA : x ^ k ≤ 1 / 2) (hy : 0 < y) (hy1 : y ≤ 1 - x) :
    (∀ t ∈ Ioc 0 y, 0 ≤ overlapSlope x k t) ∨ (∀ t ∈ Icc y (1 - x), overlapSlope x k t ≤ 0) := by
  sorry

/-- If the slope is nonnegative on `(0, y]` then `psi - DxyOverlap` is nonnegative at `y`
(`0 < x < 1`, `0 < k < 1`, `0 < y ≤ 1 - x`).

Proof sketch.  Let `F s = psi (x ^ k) (s ^ k) - DxyOverlap x s k`.
`monotoneOn_of_deriv_nonneg (convex_Icc 0 y)`: `F` is continuous on `Icc 0 y ⊆ Icc 0 (1 - x)`
(`continuousOn_psi_sub_DxyOverlap`, `ContinuousOn.mono`); on `interior (Icc 0 y) = Ioo 0 y`
(`interior_Icc`) it is differentiable with derivative `k * u ^ (k - 1) * overlapSlope x k u`
(`hasDerivAt_psi_sub_DxyOverlap`, `u < 1` since `y ≤ 1 - x < 1`), which is nonnegative
(`Real.rpow_nonneg`, the hypothesis at `u ∈ Ioc 0 y`).  Hence `F 0 ≤ F y`, and
`F 0 = k * (1 - x) ≥ 0` by `psi_sub_DxyOverlap_zero`. -/
theorem psi_sub_DxyOverlap_nonneg_of_slope_nonneg (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k)
    (hk1 : k < 1) (hy : 0 < y) (hy1 : y ≤ 1 - x)
    (h : ∀ t ∈ Ioc 0 y, 0 ≤ overlapSlope x k t) :
    0 ≤ psi (x ^ k) (y ^ k) - DxyOverlap x y k := by
  sorry

/-- If the slope is nonpositive on `[y, 1 - x]` then `psi - DxyOverlap` is nonnegative at `y`
(`0 < x < 1`, `0 < k < 1`, `0 < y ≤ 1 - x`).

Proof sketch.  With `F` as before, `antitoneOn_of_deriv_nonpos (convex_Icc y (1 - x))`:
continuity on `Icc y (1 - x) ⊆ Icc 0 (1 - x)`; on `Ioo y (1 - x)` the derivative
`k * u ^ (k - 1) * overlapSlope x k u` is nonpositive (`mul_nonpos_of_nonneg_of_nonpos`).  Hence
`F (1 - x) ≤ F y`, and `F (1 - x) = 2 * (1 - x ^ k) * (1 - (1 - x) ^ k) ≥ 0` by
`psi_sub_DxyOverlap_seam` and `Real.rpow_le_one` (twice). -/
theorem psi_sub_DxyOverlap_nonneg_of_slope_nonpos (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k)
    (hk1 : k < 1) (hy : 0 < y) (hy1 : y ≤ 1 - x)
    (h : ∀ t ∈ Icc y (1 - x), overlapSlope x k t ≤ 0) :
    0 ≤ psi (x ^ k) (y ^ k) - DxyOverlap x y k := by
  sorry

/-- An atom mass at most one half, on the overlap region: for `0 < x < 1`, `0 < k < 1`,
`x ^ k ≤ 1 / 2` and `0 ≤ y ≤ 1 - x`, `0 ≤ psi (x ^ k) (y ^ k) - DxyOverlap x y k`.

Proof sketch.  If `y = 0`, the value is `k * (1 - x)` (`psi_sub_DxyOverlap_zero`).  If `0 < y`,
apply `overlapSlope_nonneg_or_nonpos` and conclude with
`psi_sub_DxyOverlap_nonneg_of_slope_nonneg` or `psi_sub_DxyOverlap_nonneg_of_slope_nonpos`. -/
theorem psi_sub_DxyOverlap_nonneg (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1)
    (hA : x ^ k ≤ 1 / 2) (hy : 0 ≤ y) (hy1 : y ≤ 1 - x) :
    0 ≤ psi (x ^ k) (y ^ k) - DxyOverlap x y k := by
  sorry

end Extremal

end Auctions
