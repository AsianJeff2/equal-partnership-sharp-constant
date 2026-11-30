/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.MonotonePair

/-!
# A monotone and an antitone function on an interval: the refined end bounds

In the setting of `MonotonePair a b X Y M`, with `V z = ∫ u in a..z, X u * Y u` and `J = V b`:
if `V z ≤ J - M` then `∫ u in z..b, Y u ≥ ((J - V z) ^ 2 + M ^ 2) / (2 * M)`, and if `M ≤ V z`
then `∫ u in a..z, X u ≥ (V z ^ 2 + M ^ 2) / (2 * M)`.  When `3 * M ≤ 2 * J` these bounds
improve the weighted bounds near the two ends by the term `M * (J - M - V) ^ 2 / 2`.

## Main statements

* `MonotonePair.right_ge_of_cum_le`, `MonotonePair.left_ge_of_le_cum`.
* `MonotonePair.lowEnd_refined_weight_le`, `MonotonePair.highEnd_refined_weight_le`.
-/

open MeasureTheory Set

namespace Auctions

namespace MonotonePair

variable {a b M : ℝ} {X Y : ℝ → ℝ} (h : MonotonePair a b X Y M)

include h

/-- On a subinterval `[z, z₀]` of `[a, b]`,
`((J - V z) ^ 2 - (J - V z₀) ^ 2) / 2 ≤ M * ∫ u in z..z₀, Y u`.

Proof sketch.  For `w ∈ Ioo z z₀ ⊆ Ioo a b`: `h.bound` and `0 ≤ Y w * ∫ u in a..w, X u` give
`X w * ∫ u in w..b, Y u ≤ M`; with `h.sub_cum_le_right`, `(J - V w) * X w ≤ M`, hence
`(J - V w) * (X w * Y w) ≤ M * Y w`.  Integrate over `z..z₀`
(`intervalIntegral.integral_mono_ae_restrict`; the end points are null).  The left integral is
`integral_comp_primitive_mul` with `φ v = J - v`, `Φ v = -(J - v) ^ 2 / 2`
(`h.measurable_mul`, `h.intervalIntegrable_mul`, `h.countable_not_continuousAt`); the right one
is `intervalIntegral.integral_const_mul`. -/
theorem integral_right_ge {z z₀ : ℝ} (hz : a ≤ z) (hzz : z ≤ z₀) (hz₀ : z₀ ≤ b) :
    ((cum X Y a b - cum X Y a z) ^ 2 - (cum X Y a b - cum X Y a z₀) ^ 2) / 2 ≤
      M * ∫ u in z..z₀, Y u := by
  sorry

/-- If `V z ≤ J - M` then `∫ u in z..b, Y u ≥ ((J - V z) ^ 2 + M ^ 2) / (2 * M)`.

Proof sketch.  `exists_primitive_eq` gives `z₀ ∈ Icc z b` with `V z₀ = J - M`
(`J - M ≤ J` as `0 < M`).  `integral_right_ge` on `[z, z₀]` gives
`((J - V z) ^ 2 - M ^ 2) / 2 ≤ M * ∫ u in z..z₀, Y u`, and `h.sub_cum_le_right` at `z₀` gives
`M ≤ ∫ u in z₀..b, Y u`.  Add the two integrals
(`intervalIntegral.integral_add_adjacent_intervals`, `h.anti.intervalIntegrable`) and divide by
`2 * M` (`div_le_iff₀`). -/
theorem right_ge_of_cum_le {z : ℝ} (hz : z ∈ Icc a b) (hM : 0 < M)
    (hv : cum X Y a z ≤ cum X Y a b - M) :
    ((cum X Y a b - cum X Y a z) ^ 2 + M ^ 2) / (2 * M) ≤ ∫ u in z..b, Y u := by
  sorry

/-- On a subinterval `[z₀, z]` of `[a, b]`,
`(V z ^ 2 - V z₀ ^ 2) / 2 ≤ M * ∫ u in z₀..z, X u`.

Proof sketch.  As `integral_right_ge`: for `w ∈ Ioo z₀ z`, `h.bound` and `h.cum_le_left` give
`V w * Y w ≤ M`, hence `V w * (X w * Y w) ≤ M * X w`; integrate, with
`integral_comp_primitive_mul` for `φ v = v`, `Φ v = v ^ 2 / 2`. -/
theorem integral_left_ge {z₀ z : ℝ} (hz₀ : a ≤ z₀) (hzz : z₀ ≤ z) (hz : z ≤ b) :
    (cum X Y a z ^ 2 - cum X Y a z₀ ^ 2) / 2 ≤ M * ∫ u in z₀..z, X u := by
  sorry

/-- If `M ≤ V z` then `∫ u in a..z, X u ≥ (V z ^ 2 + M ^ 2) / (2 * M)`.

Proof sketch.  `exists_primitive_eq` on `[a, z]` gives `z₀ ∈ Icc a z` with `V z₀ = M`
(`V a = 0 ≤ M`).  `integral_left_ge` on `[z₀, z]` and `h.cum_le_left` at `z₀`
(`M ≤ ∫ u in a..z₀, X u`); add the two integrals and divide by `2 * M`. -/
theorem left_ge_of_le_cum {z : ℝ} (hz : z ∈ Icc a b) (hM : 0 < M) (hv : M ≤ cum X Y a z) :
    (cum X Y a z ^ 2 + M ^ 2) / (2 * M) ≤ ∫ u in a..z, X u := by
  sorry

/-- The refined weighted bound near the lower end, for `3 * M ≤ 2 * J`: if `V z ≤ M / 2` then
`(M ^ 3 + (J - M) * (M ^ 2 + M * V + V ^ 2) + M * (J - M - V) ^ 2 / 2) * (X * Y) ≤ M ^ 3`.

Proof sketch.  Write `v = V z`, `x = X z`, `y = Y z`, `B = ∫ u in z..b, Y u`.  As
`v ≤ M / 2 ≤ J - M`, `right_ge_of_cum_le` gives
`B ≥ ((J - v) ^ 2 + M ^ 2) / (2 * M) = (J - v) + (J - M - v) ^ 2 / (2 * M)`.  From `h.bound` and
`h.cum_le_left`, `v * y + x * B ≤ M`, so `B * (x * y) ≤ M * y - v * y ^ 2 ≤ M - v`.  The weight
`W` satisfies `W * (M - v) ≤ M ^ 3 * (J - v) + M ^ 2 * (J - M - v) ^ 2 / 2 ≤ M ^ 3 * B` (first
step as in `lowEnd_weight_le`, with `M - v ≤ M`).  Hence
`W * (M - v) * (x * y) ≤ M ^ 3 * (M - v)` and `M - v > 0`. -/
theorem lowEnd_refined_weight_le {z : ℝ} (hz : z ∈ Ioo a b) (hM : 0 < M)
    (h32 : 3 * M ≤ 2 * cum X Y a b) (hv : cum X Y a z ≤ M / 2) :
    (M ^ 3 + (cum X Y a b - M) * (M ^ 2 + M * cum X Y a z + cum X Y a z ^ 2) +
        M * (cum X Y a b - M - cum X Y a z) ^ 2 / 2) * (X z * Y z) ≤ M ^ 3 := by
  sorry

/-- The refined weighted bound near the upper end, for `3 * M ≤ 2 * J`: if `J - M / 2 ≤ V z`
then `(M ^ 3 + (J - M) * (M ^ 2 + M * (J - V) + (J - V) ^ 2) + M * (V - M) ^ 2 / 2) * (X * Y)
≤ M ^ 3`.

Proof sketch.  As `lowEnd_refined_weight_le` with `w = J - V z ≤ M / 2`, the roles of `X` and
`Y` exchanged and `left_ge_of_le_cum` (`M ≤ J - M / 2 ≤ V z`):
`A := ∫ u in a..z, X u ≥ (J - w) + (J - M - w) ^ 2 / (2 * M)` and `J - M - w = V z - M`. -/
theorem highEnd_refined_weight_le {z : ℝ} (hz : z ∈ Ioo a b) (hM : 0 < M)
    (h32 : 3 * M ≤ 2 * cum X Y a b) (hv : cum X Y a b - M / 2 ≤ cum X Y a z) :
    (M ^ 3 + (cum X Y a b - M) *
        (M ^ 2 + M * (cum X Y a b - cum X Y a z) + (cum X Y a b - cum X Y a z) ^ 2) +
        M * (cum X Y a z - M) ^ 2 / 2) * (X z * Y z) ≤ M ^ 3 := by
  sorry

end MonotonePair

/-- Sanity check: the two forms of the refined lower bound agree. -/
example {J v M : ℝ} (hM : M ≠ 0) :
    ((J - v) ^ 2 + M ^ 2) / (2 * M) = (J - v) + (J - M - v) ^ 2 / (2 * M) := by
  field_simp
  ring

end Auctions
