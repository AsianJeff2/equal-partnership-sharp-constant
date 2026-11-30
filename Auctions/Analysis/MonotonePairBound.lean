/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.MonotonePairRefined
import Auctions.Analysis.SevenEighthsCubic

/-!
# A monotone and an antitone function on an interval: the scalar inequality

In the setting of `MonotonePair a b X Y M` (so `a < b`, `X` is nondecreasing and `Y` nonincreasing
on `ℝ`, both with values in `[0, 1]` on `(a, b)`), with `J = ∫ u in a..b, X u * Y u`:
`7 * J - 8 * M ≤ b - a`.

The pointwise bounds of `Auctions.Analysis.MonotonePair` and
`Auctions.Analysis.MonotonePairRefined` are integrated with the substitution
`Auctions.integral_comp_primitive_mul` over the three pieces of `[a, b]` on which the cumulative
product `V` is at most `M / 2`, between `M / 2` and `J - M / 2`, and at least `J - M / 2`.  The
resulting lower bound for `M ^ 2 * (b - a)` is compared with `M ^ 2 * (7 * J - 8 * M)` through
two cubic inequalities.

## Main statements

* `MonotonePair.two_thirds_cube_le`: `2/3 * J ^ 3 ≤ M ^ 2 * (b - a)`.
* `MonotonePair.lowEnd_le`, `MonotonePair.middle_le`, `MonotonePair.highEnd_le`.
* `MonotonePair.seven_mul_sub_eight_mul_le`.
-/

open MeasureTheory Set

namespace Auctions

namespace MonotonePair

variable {a b M : ℝ} {X Y : ℝ → ℝ} (h : MonotonePair a b X Y M)

include h

/-- `2/3 * J ^ 3 ≤ M ^ 2 * (b - a)`.

Proof sketch.  Integrate `h.four_mul_cum_mul_le` over `a..b`
(`intervalIntegral.integral_mono_ae_restrict`; the end points are null;
`intervalIntegral.integral_const`).  The left integral is `integral_comp_primitive_mul` with
`φ v = 4 * v * (J - v)`, `Φ v = 2 * J * v ^ 2 - 4 / 3 * v ^ 3`, equal to `Φ J - Φ 0 = 2/3 * J ^ 3`
(`cum X Y a a = 0`). -/
theorem two_thirds_cube_le : 2 / 3 * cum X Y a b ^ 3 ≤ M ^ 2 * (b - a) := by
  sorry

/-- The lower piece: if `V z₁ = M / 2` and the weighted bound with the factor `κ` on the refined
term holds on `(a, z₁)`, then
`M ^ 4 / 2 + 2/3 * (J - M) * M ^ 3 + κ * (M * ((J - M) ^ 3 - (J - 3/2 * M) ^ 3) / 6)
  ≤ M ^ 3 * (z₁ - a)`.

Proof sketch.  Integrate `hw` over `a..z₁` (`intervalIntegral.integral_mono_ae_restrict`,
`intervalIntegral.integral_const`).  The left integral is `integral_comp_primitive_mul` with
`φ v = M ^ 3 + (J - M) * (M ^ 2 + M * v + v ^ 2) + κ * (M * (J - M - v) ^ 2 / 2)` and
`Φ v = M ^ 3 * v + (J - M) * (M ^ 2 * v + M * v ^ 2 / 2 + v ^ 3 / 3) - κ * (M * (J - M - v) ^ 3 / 6)`;
evaluate at `V z₁ = M / 2` and `V a = 0` and `ring`. -/
theorem lowEnd_le {κ z₁ : ℝ} (hz₁ : z₁ ∈ Icc a b) (hv : cum X Y a z₁ = M / 2)
    (hw : ∀ z ∈ Ioo a z₁,
      (M ^ 3 + (cum X Y a b - M) * (M ^ 2 + M * cum X Y a z + cum X Y a z ^ 2) +
        κ * (M * (cum X Y a b - M - cum X Y a z) ^ 2 / 2)) * (X z * Y z) ≤ M ^ 3) :
    M ^ 4 / 2 + 2 / 3 * (cum X Y a b - M) * M ^ 3 +
        κ * (M * ((cum X Y a b - M) ^ 3 - (cum X Y a b - 3 / 2 * M) ^ 3) / 6) ≤
      M ^ 3 * (z₁ - a) := by
  sorry

/-- The upper piece: if `V z₂ = J - M / 2` and the weighted bound with the factor `κ` on the
refined term holds on `(z₂, b)`, the bound of `lowEnd_le` holds for `M ^ 3 * (b - z₂)`.

Proof sketch.  As `lowEnd_le` on `z₂..b`, with
`φ v = M ^ 3 + (J - M) * (M ^ 2 + M * (J - v) + (J - v) ^ 2) + κ * (M * (v - M) ^ 2 / 2)` and
`Φ v = -(M ^ 3 * (J - v) + (J - M) * (M ^ 2 * (J - v) + M * (J - v) ^ 2 / 2 + (J - v) ^ 3 / 3))
  + κ * (M * (v - M) ^ 3 / 6)`; evaluate at `V b = J` and `V z₂ = J - M / 2`. -/
theorem highEnd_le {κ z₂ : ℝ} (hz₂ : z₂ ∈ Icc a b) (hv : cum X Y a z₂ = cum X Y a b - M / 2)
    (hw : ∀ z ∈ Ioo z₂ b,
      (M ^ 3 + (cum X Y a b - M) *
          (M ^ 2 + M * (cum X Y a b - cum X Y a z) + (cum X Y a b - cum X Y a z) ^ 2) +
        κ * (M * (cum X Y a z - M) ^ 2 / 2)) * (X z * Y z) ≤ M ^ 3) :
    M ^ 4 / 2 + 2 / 3 * (cum X Y a b - M) * M ^ 3 +
        κ * (M * ((cum X Y a b - M) ^ 3 - (cum X Y a b - 3 / 2 * M) ^ 3) / 6) ≤
      M ^ 3 * (b - z₂) := by
  sorry

/-- The middle piece: if `V z₁ = M / 2` and `V z₂ = J - M / 2` with `a ≤ z₁ ≤ z₂ ≤ b`, then
`2/3 * J ^ 3 - J * M ^ 2 + M ^ 3 / 3 ≤ M ^ 2 * (z₂ - z₁)`.

Proof sketch.  Integrate `h.four_mul_cum_mul_le` over `z₁..z₂` as in `two_thirds_cube_le`;
`Φ (J - M / 2) - Φ (M / 2) = 2/3 * J ^ 3 - J * M ^ 2 + M ^ 3 / 3` (`ring`). -/
theorem middle_le {z₁ z₂ : ℝ} (hz₁ : a ≤ z₁) (h12 : z₁ ≤ z₂) (hz₂ : z₂ ≤ b)
    (hv₁ : cum X Y a z₁ = M / 2) (hv₂ : cum X Y a z₂ = cum X Y a b - M / 2) :
    2 / 3 * cum X Y a b ^ 3 - cum X Y a b * M ^ 2 + M ^ 3 / 3 ≤ M ^ 2 * (z₂ - z₁) := by
  sorry

/-- The scalar inequality when `0 < M ≤ J`.

Proof sketch.  `exists_primitive_eq` gives `z₁ ∈ Icc a b` with `V z₁ = M / 2` and then
`z₂ ∈ Icc z₁ b` with `V z₂ = J - M / 2` (`M / 2 ≤ J - M / 2`).  On `Ioo a z₁` and `Ioo z₂ b`
the cumulative product is `≤ M / 2`, resp. `≥ J - M / 2`, by `monotoneOn_primitive`.  If
`3 * M ≤ 2 * J` use `lowEnd_le`, `highEnd_le` with `κ = 1` and `lowEnd_refined_weight_le`,
`highEnd_refined_weight_le`; otherwise `κ = 0` (`zero_mul`, `add_zero`) with `lowEnd_weight_le`,
`highEnd_weight_le`.  Add the three pieces (the two end pieces after dividing by `M`, or
multiply `middle_le` by `M`): `3 * M ^ 2 * (b - a) ≥ 2 * J ^ 3 + J * M ^ 2
+ κ * ((J - M) ^ 3 - (J - 3/2 * M) ^ 3)`.  Conclude with `hom_cubic_nonneg` (case `κ = 1`:
eight times the difference is the homogeneous cubic) or `hom_cubic_nonneg_of_le` (case `κ = 0`),
dividing by `3 * M ^ 2 > 0` (`nlinarith`). -/
theorem seven_mul_sub_eight_mul_le_of_pos (hM : 0 < M) (hMJ : M ≤ cum X Y a b) :
    7 * cum X Y a b - 8 * M ≤ b - a := by
  sorry

/-- **Headline.**  Let `a < b`, let `X` be nondecreasing and `Y` nonincreasing on `ℝ`, both with
values in `[0, 1]` on `(a, b)`, and let `M` bound `Y z * ∫ u in a..z, X u + X z * ∫ u in z..b, Y u` for all
`z ∈ (a, b)`.  Then `7 * ∫ u in a..b, X u * Y u - 8 * M ≤ b - a`.

Proof sketch.  `J ≥ 0` (`h.cum_mem`) and `M ≥ 0` (`h.M_nonneg`).  If `J ≤ M` the left side is
`≤ 0 < b - a`.  Otherwise `0 < J`, and `M = 0` is excluded by `h.two_thirds_cube_le`
(`2/3 * J ^ 3 ≤ 0`), so `0 < M` and `seven_mul_sub_eight_mul_le_of_pos` applies. -/
theorem seven_mul_sub_eight_mul_le : 7 * cum X Y a b - 8 * M ≤ b - a := by
  sorry

end MonotonePair

end Auctions
