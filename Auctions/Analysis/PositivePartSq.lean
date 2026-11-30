/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The square of the positive part is differentiable

The function `x ↦ (max x 0) ^ 2` is differentiable on the whole line, with derivative
`2 * max x 0`: the kink of the positive part at `0` is smoothed by the square.  It is the
primitive used for triangular densities.

## Main statements

* `Auctions.hasDerivAt_sq_max_zero`: `HasDerivAt (fun y => (max y 0) ^ 2) (2 * max x 0) x`.
* `Auctions.hasDerivAt_sq_max_sub_zero`: the reflected and translated version, for
  `s ↦ (max (d - s) 0) ^ 2`.
-/

open Filter Topology

namespace Auctions

/-- The square of the positive part has derivative `2 * max x 0` at every point.

Proof sketch.  Three cases.  If `0 < x`, the function agrees with `y ↦ y ^ 2` on the neighbourhood
`Ioi 0` of `x` (`Ioi_mem_nhds`, `max_eq_left`), so `(hasDerivAt_pow 2 x).congr_of_eventuallyEq`
applies and `max x 0 = x`.  If `x < 0`, it vanishes on the neighbourhood `Iio 0` (`Iio_mem_nhds`,
`max_eq_right`), so `(hasDerivAt_const x 0).congr_of_eventuallyEq` applies and `max x 0 = 0`.
If `x = 0`, use `hasDerivAt_iff_isLittleO_nhds_zero`: the increment is `(max h 0) ^ 2`, and
`|(max h 0) ^ 2| ≤ |h| * |h|` (`abs_max_le_max_abs_abs` or a case split), which is `o(h)`
(`Asymptotics.isLittleO_iff`: for `c > 0`, `|h| < c` eventually by `Metric.ball_mem_nhds`). -/
theorem hasDerivAt_sq_max_zero (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [max_eq_right (le_of_lt (Set.mem_Iio.mp hy))]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_id (n := 2) one_lt_two)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rcases le_total h 0 with h0 | h0
    · simp [max_eq_right h0]
    · simp [max_eq_left h0]
  · rw [max_eq_left hx.le]
    refine (hasDerivAt_pow 2 x).congr_of_eventuallyEq ?_ |>.congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [max_eq_left (le_of_lt (Set.mem_Ioi.mp hy))]

/-- The derivative of `s ↦ (max (d - s) 0) ^ 2`.

Proof sketch.  Compose `hasDerivAt_sq_max_zero (d - s)` with `(hasDerivAt_id s).const_sub d`
(`HasDerivAt.comp`), whose derivative is `-1`; `mul_neg_one` rearranges. -/
theorem hasDerivAt_sq_max_sub_zero (d s : ℝ) :
    HasDerivAt (fun s : ℝ => (max (d - s) 0) ^ 2) (-(2 * max (d - s) 0)) s := by
  have h := (hasDerivAt_sq_max_zero (d - s)).comp s ((hasDerivAt_id s).const_sub d)
  simpa [Function.comp_def] using h

end Auctions
